module DASHI.Foundations.Paper9SPVNTTFusedWordExact where

-- Concrete source-level word semantics of limb_ntt_butterfly_u32.
-- Original Montgomery and field owners are retained, not axiomatized.
open import DASHI.Core.Prelude
open import Data.Nat.DivMod using (_%_; m<n⇒m%n≡m; [m+kn]%n≡m%n; m%n<n)
open import Data.Nat.Primality using (Prime)
open import Relation.Nullary using (yes; no)
open import Relation.Nullary.Decidable using (from-yes)
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; con; _:=_)
import DASHI.Foundations.BishopPiDecimalSourceCarryExact as E
import DASHI.Foundations.Paper9SPVNTTLiteralMontgomeryExact as L
import DASHI.Foundations.Paper9SPVNTTPrimeFieldExact as F
import DASHI.Foundations.Paper9SPVNTTPrimeLanesExact as P

-- Every physical slot has the unique relative chart (block, side, j).
-- h is the predecessor of the positive half-stage, side is 0..3.
slot : Nat → Nat → Nat → Nat → Nat
slot h q side j = j + (q * 4 + side) * suc h

blockOf sideOf twiddleOf : Nat → Nat → Nat
blockOf h k = E.quot (E.quot k h) 3
sideOf h k = E.rem (E.quot k h) 3
twiddleOf h k = E.rem k h

readBlock : ∀ h q s j → j < suc h → s < 4 → blockOf h (slot h q s j) ≡ q
readBlock h q s j jb sb =
  trans (cong (λ x → E.quot x 3) (E.readQuot (q * 4 + s) j h jb))
    (trans (cong (λ x → E.quot x 3) (+-comm (q * 4) s)) (E.readQuot q s 3 sb))

readSide : ∀ h q s j → j < suc h → s < 4 → sideOf h (slot h q s j) ≡ s
readSide h q s j jb sb =
  trans (cong (λ x → E.rem x 3) (E.readQuot (q * 4 + s) j h jb))
    (trans (cong (λ x → E.rem x 3) (+-comm (q * 4) s)) (E.readRem q s 3 sb))

readTwiddle : ∀ h q s j → j < suc h → twiddleOf h (slot h q s j) ≡ j
readTwiddle h q s j jb = E.readRem (q * 4 + s) j h jb

reopen : ∀ h k → k ≡ slot h (blockOf h k) (sideOf h k) (twiddleOf h k)
reopen h k =
  trans (E.decompose k h)
    (trans (cong (λ x → E.rem k h + x * suc h) (E.decompose (E.quot k h) 3))
      (cong (λ x → E.rem k h + x * suc h)
        (+-comm (sideOf h k) (blockOf h k * 4))))

exclusive : ∀ h q q′ s s′ j j′ → j < suc h → j′ < suc h → s < 4 → s′ < 4 →
  slot h q s j ≡ slot h q′ s′ j′ → (q ≡ q′) × (s ≡ s′) × (j ≡ j′)
exclusive h q q′ s s′ j j′ jb j′b sb s′b eq =
  trans (sym (readBlock h q s j jb sb)) (trans (cong (blockOf h) eq) (readBlock h q′ s′ j′ j′b s′b)) ,
  trans (sym (readSide h q s j jb sb)) (trans (cong (sideOf h) eq) (readSide h q′ s′ j′ j′b s′b)) ,
  trans (sym (readTwiddle h q s j jb)) (trans (cong (twiddleOf h) eq) (readTwiddle h q′ s′ j′ j′b))

-- Atlas base is laneOffset + (halfStage-1), with h the predecessor.
-- The next slice begins exactly one positive halfStage later.
atlasNext : ∀ laneOffset h → (laneOffset + h) + suc h ≡ laneOffset + (h + suc h)
atlasNext laneOffset h = +-assoc laneOffset h (suc h)

module Lane (pPred ni k ri : Nat) (prime : Prime (suc (suc pPred)))
  (inverseWord : ni * suc (suc pPred) + 1 ≡ k * L.R)
  (range : 2 * suc (suc pPred) ≤ L.R) where
  open F.Field pPred prime
  module M = L.Lane (suc pPred) ni k inverseWord range

  addWord : Nat → Nat → Nat
  addWord a b = L.reduce p (a + b)

  subWord : Nat → Nat → Nat
  subWord a b with b ≤? a
  ... | yes _ = a ∸ b
  ... | no _ = (a + p) ∸ b

  twoP : p + p ≡ 2 * p
  twoP = solve 1 (λ p → p :+ p := con 2 :* p) refl p

  sumBound : ∀ a b → a < p → b < p → a + b < 2 * p
  sumBound a b ab bb = subst (a + b <_) twoP (+-mono-< ab bb)

  addBound : ∀ a b → a < p → b < p → addWord a b < p
  addBound a b ab bb = L.reduceBound p (a + b) (sumBound a b ab bb)

  addFits : ∀ a b → a < p → b < p → a + b < L.R
  addFits a b ab bb = <-≤-trans (sumBound a b ab bb) range

  subtractFits : ∀ a → a < p → a + p < L.R
  subtractFits a ab = <-≤-trans
    (subst (a + p <_) twoP (+-mono-<-≤ ab ≤-refl)) range

  addResidue : ∀ a b → (a + b) % p ≡ addWord a b % p
  addResidue a b with L.reductionCut p (a + b)
  ... | c , cut = trans (cong (_% p) cut) ([m+kn]%n≡m%n (addWord a b) c p)

  subBound : ∀ a b → a < p → b < p → subWord a b < p
  subBound a b ab bb with b ≤? a
  ... | yes _ = ≤-<-trans (m∸n≤m a b) ab
  ... | no bad =
    +-cancelˡ-< b ((a + p) ∸ b) p
      (subst (_< b + p) (sym (m+[n∸m]≡n (≤-trans (<⇒≤ bb) (m≤n+m p a))))
        (+-mono-<-≤ (≰⇒> bad) ≤-refl))

  subResidue : ∀ a b → b < p → (subWord a b + b) % p ≡ a % p
  subResidue a b bb with b ≤? a
  ... | yes le = cong (_% p) (trans (+-comm (a ∸ b) b) (m+[n∸m]≡n le))
  ... | no _ =
    trans (cong (_% p) (trans (+-comm ((a + p) ∸ b) b)
      (m+[n∸m]≡n (≤-trans (<⇒≤ bb) (m≤n+m p a)))))
      (trans (cong (_% p) (cong (a +_) (sym (*-identityˡ p)))) ([m+kn]%n≡m%n a 1 p))

  subR : Residue → Residue → Residue
  subR a b = addR a (neg b)

  undoSub : ∀ a b → addR (subR a b) b ≡ a
  undoSub a b = trans (addAssoc a (neg b) b)
    (trans (cong (addR a) (trans (addComm (neg b) b) (addInverse b)))
      (trans (addComm a zeroR) (addZero a)))

  -- A word carries its exact canonical field coordinate at Montgomery scale.
  record Encoded (x : Residue) : Set where
    constructor encoded
    field
      word : Nat
      bound : word < p
      scale : decode word ≡ mulR (decode L.R) x
  open Encoded public

  plus : ∀ {x y} → Encoded x → Encoded y → Encoded (addR x y)
  plus a b = encoded (addWord (word a) (word b)) (addBound _ _ (bound a) (bound b))
    (trans (ext (sym (addResidue (word a) (word b))))
      (trans (sym (addHom (word a) (word b))) (montAdd (decode L.R) _ _ _ _ (scale a) (scale b))))

  minus : ∀ {x y} → Encoded x → Encoded y → Encoded (subR x y)
  minus {x} {y} a b = encoded (subWord (word a) (word b)) (subBound _ _ (bound a) (bound b))
    (cancelAdd {c = decode (word b)}
      (trans (addHom (subWord (word a) (word b)) (word b))
        (trans (ext (subResidue (word a) (word b) (bound b)))
          (trans (scale a)
            (sym (trans (cong (addR (mulR (decode L.R) (subR x y))) (scale b))
              (trans (sym (distribute (decode L.R) (subR x y) y))
                (cong (mulR (decode L.R)) (undoSub x y)))))))))

  module Unit (unit : mulR (decode ri) (decode L.R) ≡ oneR) where
    times : ∀ {x y} → Encoded x → Encoded y → Encoded (mulR x y)
    times a b = encoded (M.mont (word a) (word b)) (M.canonical _ _ (bound a) (bound b))
      (montProduct L.R ri _ _ _ _ _ unit (scale a) (scale b) (M.residue (word a) (word b)))

    -- Atlas index zero is encoded one. Skipping it is exact word equality,
    -- not merely a tolerance or a second representation.
    skipUnity : ∀ {x} (a : Encoded x) (one : Encoded oneR) → word (times a one) ≡ word a
    skipUnity {x} a one =
      trans (sym (m<n⇒m%n≡m (bound (times a one))))
        (trans (cong raw (trans (scale (times a one))
          (trans (cong (mulR (decode L.R)) (trans (mulComm x oneR) (mulOne x))) (sym (scale a)))))
          (m<n⇒m%n≡m (bound a)))

    -- Dependent output types are the two original radix-two stages.
    -- All four actual stores are built out of the literal word operators.
    four : ∀ {x y z v t u w} → Encoded x → Encoded y → Encoded z → Encoded v →
      Encoded t → Encoded u → Encoded w →
      let s = addR x (mulR y t)
          d = subR x (mulR y t)
          c = mulR (addR z (mulR v t)) u
          e = mulR (subR z (mulR v t)) w
      in Encoded (addR s c) × Encoded (addR d e) × Encoded (subR s c) × Encoded (subR d e)
    four x y z v t u w =
      let yt = times y t
          vt = times v t
          s = plus x yt
          d = minus x yt
          c = times (plus z vt) u
          e = times (minus z vt) w
      in plus s c , plus d e , minus s c , minus d e

module Lane0 = Lane 998244351 998244351 232013824 232013824 P.Lane0.prime refl (from-yes (2 * 998244353 ≤? L.R))
module Lane1 = Lane 1004535807 1004535807 234947584 234947584 P.Lane1.prime refl (from-yes (2 * 1004535809 ≤? L.R))

module Words0 = Lane0.Unit refl
module Words1 = Lane1.Unit refl
