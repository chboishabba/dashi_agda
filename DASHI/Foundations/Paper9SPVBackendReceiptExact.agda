module DASHI.Foundations.Paper9SPVBackendReceiptExact where

-- Compose actual readback obligations into one finite receipt. No
-- physical execution is inferred from a source hash or a status bit.
open import DASHI.Core.Prelude
open import Data.Nat.DivMod using (_%_)
import Data.Integer as I
import Data.Integer.Properties as IP
import DASHI.Foundations.Paper9SPVNTTConvolutionCarryExact as N
import DASHI.Foundations.Paper9SPVNTTConcreteCRTExact as CRT
import DASHI.Foundations.Paper9SPVNTTCRTExact as P
import DASHI.Foundations.Paper9SPVNTTPrimeLanesExact as Lanes
import DASHI.Foundations.Paper9SPVNTTGroupedCarryExact as G
import DASHI.Foundations.Paper9SPVCarryPrefixExact as C
import DASHI.Foundations.Paper9SPVHierarchicalReadoutExact as H
import DASHI.Foundations.Paper9SPVFixedWidthExact as W
import DASHI.Foundations.HypergeometricBSplitIntegerMergeExact as S
import DASHI.Foundations.Paper9StablePrefixGaugeLiftExact as L
import DASHI.Foundations.Paper9IndependentReplayReuseExact as R

d : Nat
d = 4294967295

record Input : Set where
  field words : List Nat
        digits : Nat → Nat
        size : Nat
        canonical : W.Digits d words
        digitBound : ∀ i → i < size → digits i ≤ 65535
        packed : N.weighted 65536 size digits ≡ C.value d words
open Input public

-- Two transform readback obligations: use the existing concrete
-- lane/flat-stage theorem to supply the modular values; this record
-- deliberately does not treat range checks as transform correctness.
record Readback (x y : Input) (n : Nat) : Set where
  field lane0 lane1 : Nat → Nat
        padded : ∀ i j → i < size x → j < size y → i + j < n
        overlapBound : (size x * (65535 * 65535) < P.p0 * P.p1) ⊎
          (size y * (65535 * 65535) < P.p0 * P.p1)
        canonical0 : ∀ t → t < n → lane0 t < P.p0
        canonical1 : ∀ t → t < n → lane1 t < P.p1
        residue0 : ∀ t → t < n →
          N.coefficient (size x) (size y) (digits x) (digits y) t % P.p0 ≡ lane0 t
        residue1 : ∀ t → t < n →
          N.coefficient (size x) (size y) (digits x) (digits y) t % P.p1 ≡ lane1 t
open Readback public

-- Concrete spectral readback constructor. The flat-stage/Montgomery
-- correspondence supplies actual inverse-product coordinates.
module R0 = Lanes.Lane0.R
module R1 = Lanes.Lane1.R
module N0 = N.Lane 998244351 Lanes.Lane0.prime
module N1 = N.Lane 1004535807 Lanes.Lane1.prime

spectralReadback : ∀ (x y : Input) b
  (s0 : R0.Stage b) (s1 : R1.Stage b)
  (v0 : Nat → R0.Residue) (v1 : Nat → R1.Residue) →
  size x + size y ≤ suc (R0.NTT.D b) →
  ((size x * (65535 * 65535) < P.p0 * P.p1) ⊎
   (size y * (65535 * 65535) < P.p0 * P.p1)) →
  (∀ t → t < R0.NTT.D b → v0 t ≡
    R0.NTT.inverseProduct (R0.NTT.D b) (size x) (size y)
      (R0.normalizer s0) (R0.root s0) (R0.inverse s0)
      (λ i → R0.decode (digits x i)) (λ j → R0.decode (digits y j)) t) →
  (∀ t → t < R1.NTT.D b → v1 t ≡
    R1.NTT.inverseProduct (R1.NTT.D b) (size x) (size y)
      (R1.normalizer s1) (R1.root s1) (R1.inverse s1)
      (λ i → R1.decode (digits x i)) (λ j → R1.decode (digits y j)) t) →
  Readback x y (R0.NTT.D b)
spectralReadback x y b s0 s1 v0 v1 shape overlap e0 e1 = record
  { lane0 = λ t → R0.raw (v0 t)
  ; lane1 = λ t → R1.raw (v1 t)
  ; padded = λ i j ib jb → R0.NTT.paddedSupport (size x) (size y) (R0.NTT.D b) i j shape ib jb
  ; overlapBound = overlap
  ; canonical0 = λ t _ → R0.bounded (v0 t)
  ; canonical1 = λ t _ → R1.bounded (v1 t)
  ; residue0 = λ t tb → sym (cong R0.raw
      (trans (e0 t tb) (N0.coefficientReadout b s0 (size x) (size y) (digits x) (digits y) t tb shape)))
  ; residue1 = λ t tb → sym (cong R1.raw
      (trans (e1 t tb) (N1.coefficientReadout b s1 (size x) (size y) (digits x) (digits y) t tb shape)))
  }

coefficientExact : ∀ {x y n} (r : Readback x y n) t → t < n →
  CRT.lift (lane0 r t) (lane1 r t) ≡ N.coefficient (size x) (size y) (digits x) (digits y) t
coefficientExact {x} {y} r t tb =
  CRT.exact (lane0 r t) (lane1 r t) _
    (canonical0 r t tb) (canonical1 r t tb)
    bound (residue0 r t tb) (residue1 r t tb)
  where
  bound : N.coefficient (size x) (size y) (digits x) (digits y) t < P.p0 * P.p1
  bound with overlapBound r
  ... | inj₁ lt = ≤-<-trans (N.coefficientBound (size x) (size y) (digits x) (digits y) t 65535
      (digitBound x) (digitBound y)) lt
  ... | inj₂ lt = ≤-<-trans (N.coefficientBoundRight (size x) (size y) (digits x) (digits y) t 65535
      (digitBound x) (digitBound y)) lt

tabulateCong : ∀ n f g → (∀ t → t < n → f t ≡ g t) → N.tabulate n f ≡ N.tabulate n g
tabulateCong zero f g eq = refl
tabulateCong (suc n) f g eq =
  cong₂ _∷_ (eq zero (s≤s z≤n))
    (tabulateCong n (λ t → f (suc t)) (λ t → g (suc t)) (λ t tb → eq (suc t) (s≤s tb)))

coefficients : ∀ {x y n} → Readback x y n → List Nat
coefficients {n = n} r = N.tabulate n (λ t → CRT.lift (lane0 r t) (lane1 r t))

-- Grouped word readback and complete emitted words, before truncation.
-- Native shader lowering must provide these two representation
-- equalities. Neither field mentions the product result.
record Backend (x y : Input) (n : Nat) : Set where
  field residues : Readback x y n
        triplets : List (H.Triple d)
        emitted : List Nat
        -- recordCRT scans only words = lhs.size + rhs.size; the
        -- status reduction still examines every padded NTT group.
        activeWidth : W.length (H.groups triplets) ≡ W.length (words x) + W.length (words y)
        padding : List Nat
        discardedZero : W.AllZero padding
        grouped : C.append (H.groups triplets) padding ≡ G.group 65536 (coefficients residues)
        scanReadback : emitted ≡ H.emit (H.columns triplets) H.zeroCarry
open Backend public

valueAppendZeros : ∀ xs ys → W.AllZero ys →
  C.value d (C.append xs ys) ≡ C.value d xs
valueAppendZeros [] ys zs = sym (W.truncateExact d zero ys zs)
valueAppendZeros (x ∷ xs) ys zs =
  cong (λ v → x + suc d * v) (valueAppendZeros xs ys zs)

activeGroupedValue : ∀ {x y n} (r : Backend x y n) →
  C.value d (H.groups (triplets r)) ≡ C.value d (G.group 65536 (coefficients (residues r)))
activeGroupedValue r =
  trans (sym (valueAppendZeros (H.groups (triplets r)) (padding r) (discardedZero r)))
    (cong (C.value d) (grouped r))

productExact : ∀ {x y n} (r : Backend x y n) →
  C.value d (emitted r) ≡ C.value d (words x) * C.value d (words y)
productExact {x} {y} {n} r =
  trans (cong (C.value d) (scanReadback r))
    (trans (H.completeValue (triplets r))
      (trans (activeGroupedValue r)
        (trans (cong (λ v → C.value d (G.group 65536 v))
          (tabulateCong n _ _ (coefficientExact (residues r))))
          (trans (sym (G.grouped32 (N.tabulate n (N.coefficient (size x) (size y) (digits x) (digits y)))))
            (trans (N.tabulateValue 65536 n (N.coefficient (size x) (size y) (digits x) (digits y)))
              (trans (N.weightedConvolution 65536 n (size x) (size y) (digits x) (digits y) (padded (residues r)))
                (cong₂ _*_ (packed x) (packed y))))))))

fixedReadout : ∀ {x y n} (r : Backend x y n) →
  W.AllZero (W.drop (W.length (words x) + W.length (words y)) (emitted r)) ×
  (C.value d (W.take (W.length (words x) + W.length (words y)) (emitted r)) ≡
    C.value d (words x) * C.value d (words y))
fixedReadout {x} {y} r = W.fixedProduct (emitted r) (canonical x) (canonical y) (productExact r)

signed : Bool → Nat → I.ℤ
signed false x = I.+ x
signed true x = I.- (I.+ x)

xor : Bool → Bool → Bool
xor false b = b
xor true false = true
xor true true = false

signedExact : ∀ s t a b → signed (xor s t) (a * b) ≡ I._*_ (signed s a) (signed t b)
signedExact false false a b = IP.pos-* a b
signedExact true false a b = trans (cong I.-_ (IP.pos-* a b)) (IP.neg-distribˡ-* (I.+ a) (I.+ b))
signedExact false true a b = trans (cong I.-_ (IP.pos-* a b)) (IP.neg-distribʳ-* (I.+ a) (I.+ b))
signedExact true true a b =
  trans (IP.pos-* a b)
    (trans (sym (IP.neg-involutive (I._*_ (I.+ a) (I.+ b))))
      (trans (cong I.-_ (IP.neg-distribʳ-* (I.+ a) (I.+ b)))
        (IP.neg-distribˡ-* (I.+ a) (I.- (I.+ b)))))

signedProduct : ∀ {x y n} (r : Backend x y n) s t →
  signed (xor s t) (C.value d (W.take (W.length (words x) + W.length (words y)) (emitted r))) ≡
  I._*_ (signed s (C.value d (words x))) (signed t (C.value d (words y)))
signedProduct {x} {y} r s t =
  trans (cong (signed (xor s t)) (proj₂ (fixedReadout r)))
    (signedExact s t (C.value d (words x)) (C.value d (words y)))

-- The actual four signed products at a B=1 source join. The four
-- equations come from signedProduct after operand/readout binding;
-- the addition and the original ordered merge are not redefined.
mergeFour : ∀ (l r out : S.SplitNode) u v →
  S.B l ≡ I.1ℤ → S.B r ≡ I.1ℤ →
  S.P out ≡ I._*_ (S.P l) (S.P r) →
  S.Q out ≡ I._*_ (S.Q l) (S.Q r) →
  u ≡ I._*_ (S.T l) (S.Q r) →
  v ≡ I._*_ (S.P l) (S.T r) →
  S.B out ≡ I.1ℤ → S.T out ≡ I._+_ u v →
  out ≡ S.merge l r
mergeFour (S.node lp lq lb lt) (S.node rp rq rb rt) (S.node p q b t) u v refl refl pe qe ue ve be te =
  S.nodeExt pe qe be
    (trans te (trans (cong₂ I._+_ ue ve)
      (cong₂ I._+_ (sym (IP.*-identityʳ (I._*_ lt rq)))
        (cong (λ k → I._*_ k rt) (sym (IP.*-identityʳ lp))))))

checkedJoin : ∀ {g l r x y} (lc : R.Checked l x) (rc : R.Checked r y)
  (cut : L.Cut (suc g) x y) (out : S.SplitNode) →
  out ≡ S.merge (L.left cut) (L.right cut) → R.Checked (R.fork g l r) out
checkedJoin lc rc cut out eq =
  subst (R.Checked _) (sym eq) (R.join lc rc cut)

-- The checked signed source plan then feeds the existing compact
-- prefix/endpoint owner; hardware is not its own independent referee.
