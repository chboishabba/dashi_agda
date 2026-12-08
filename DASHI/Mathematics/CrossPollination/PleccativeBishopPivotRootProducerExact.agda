module DASHI.Mathematics.CrossPollination.PleccativeBishopPivotRootProducerExact where

-- JMD/DASHI. Actual rational approximation sequence for a nonnegative
-- Bishop pivot, using the original Nat floor-square-root producer.
-- Actual finite regularity proof written against pinned vendor Real.mkℝ.
-- Semantic square and atlas record construction written below; no root axiom.

open import Agda.Builtin.Nat using (Nat; zero; suc) renaming (_*_ to _*N_; _+_ to _+N_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Integer.Base as Z using (ℤ; +_; -[1+_]; +≤+; -≤+)
open import Data.Nat.Base as N using (NonZero; s≤s; z≤n)
import Data.Nat.Properties as NP
open import Relation.Binary.PropositionalEquality using (subst; sym)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Nullary.Decidable.Core using (yes; no; toWitness)
import NonReflectiveQ as QS
import DASHI.Foundations.BishopRegularRationalApproximationExact as Approx
import DASHI.Foundations.BishopNatSquareRootSemanticSquareExact as Sq
import DASHI.Mathematics.CrossPollination.PleccativeBishopHopfProjectorAtlasExact as Atlas
import DASHI.Foundations.RationalDirectedDifferenceAbsoluteBoundExact as Abs
import DASHI.Mathematics.NumberTheory.FinitePositiveScaledReciprocalExact as Recip
open import Data.Product using (_×_; _,_; proj₁; proj₂)
import Data.Rational.Unnormalised.Properties as QP
import DASHI.Mathematics.NumberTheory.FiniteNatSuccessorFractionExact as Successor
import Data.Nat.DivMod as Div
import Data.Rational.Unnormalised as Q
import Real as R
import RealProperties as RP
import DASHI.Mathematics.NumberTheory.FiniteNatFloorSquareRootExact as Floor

nonnegativeNumerator : ℤ → Nat
nonnegativeNumerator (+ n) = n
nonnegativeNumerator (-[1+ n ]) = zero

-- floor(sqrt(max(0,q))*mesh), calculated by an integer floor
-- quotient before the already-owned floorSquareRoot.
scaledFloor : Q.ℚᵘ → Nat → Nat
scaledFloor (Q.mkℚᵘ n d) mesh = Floor.floorSquareRoot
  (Div._/_ (nonnegativeNumerator n *N mesh *N mesh) (suc d))

-- At positive precision n, use actual Real.seq at 64*n*n.
-- Sample index is mesh squared, with mesh=8*n. Cross-precision
-- proof below uses the actual vendor fast-reg rather than a semantic root.
rootApprox : R.ℝ → Nat → Q.ℚᵘ
rootApprox d zero = Q.0ℚᵘ
rootApprox d (suc n) =
  let m = 8 *N suc n
      p = m *N m
  in Q._/_ (+ scaledFloor (R.seq d p) m) (8 *N suc n)

-- Do not assert regularity by definition. The original
-- BishopRegularRationalApproximationExact.realizeRegularApproximation
-- is the required constructor once the finite cross-bound is lowered.


-- Strict next-square leaf recovered from the original maximal search,
-- rather than assuming its weaker non-strict upper certificate is strict.
strictNext : ∀ t → t N.< suc (Floor.floorSquareRoot t) *N suc (Floor.floorSquareRoot t)
strictNext t = NP.≰⇒> (λ nextFits → NP.1+n≰n
  (Floor.floorSquareRootUpToMaximal
    {target = t} {bound = suc t}
    {candidate = suc (Floor.floorSquareRoot t)}
    (s≤s (Floor.floorSquareRootLeTarget t)) nextFits))

divUpper : ∀ t d → t N.< suc (Div._/_ t (suc d)) *N suc d
divUpper t d =
  subst (λ x → x N.< suc (Div._/_ t (suc d)) *N suc d)
    (sym (Div.m≡m%n+[m/n]*n t (suc d)))
    (NP.+-monoˡ-< (Div._/_ t (suc d) *N suc d) (Div.m%n<n t (suc d)))

-- Literal quotient target k²*den <= numerator*mesh² <
-- (k+1)²*den. Both directions are integer certificates.
floorNatBounds : ∀ p d m →
  let t = p *N m *N m
      q = Div._/_ t (suc d)
      k = Floor.floorSquareRoot q
  in (k *N k *N suc d N.≤ t) × (t N.< suc k *N suc k *N suc d)
floorNatBounds p d m =
  let t = p *N m *N m
      q = Div._/_ t (suc d)
      k = Floor.floorSquareRoot q
  in NP.≤-trans (NP.*-mono-≤ (Floor.floorSquareRootSquareBelow q) NP.≤-refl)
       (Div.m/n*n≤m t (suc d))
     ,
     NP.<-≤-trans (divUpper t d) (NP.*-mono-≤ (strictNext q) NP.≤-refl)

clip : Q.ℚᵘ → Q.ℚᵘ
clip (Q.mkℚᵘ n d) = Q.mkℚᵘ (+ nonnegativeNumerator n) d

floorQ : (q : Q.ℚᵘ) (m : Nat) → .{{_ : NonZero m}} → Q.ℚᵘ
floorQ q m = Q._/_ (+ scaledFloor q m) m

floorNN : ∀ q m → .{{_ : NonZero m}} → Q._≤_ Q.0ℚᵘ (floorQ q m)
floorNN q m = Q.*≤* (+≤+ z≤n)

floorLower : ∀ q m → .{{_ : NonZero m}} → Q._≤_ (Q._*_ (floorQ q m) (floorQ q m)) (clip q)
floorLower (Q.mkℚᵘ n d) m = Q.*≤* (+≤+
  (subst (λ t → scaledFloor (Q.mkℚᵘ n d) m *N scaledFloor (Q.mkℚᵘ n d) m *N suc d N.≤ t)
    (NP.*-assoc (nonnegativeNumerator n) m m)
    (proj₁ (floorNatBounds (nonnegativeNumerator n) d m))))

floorUpper : ∀ q m → .{{_ : NonZero m}} →
  Q._≤_ (clip q) (Q._*_ (Q._+_ (floorQ q m) (+ 1 Q./ m)) (Q._+_ (floorQ q m) (+ 1 Q./ m)))
floorUpper (Q.mkℚᵘ n d) m =
  let e = Successor.successorFractionEquivalent (scaledFloor (Q.mkℚᵘ n d) m) m
  in QP.≤-respʳ-≃ (QP.*-cong e e)
    (Q.*≤* (+≤+ (subst
      (λ t → t N.≤ suc (scaledFloor (Q.mkℚᵘ n d) m) *N suc (scaledFloor (Q.mkℚᵘ n d) m) *N suc d)
      (NP.*-assoc (nonnegativeNumerator n) m m)
      (NP.<⇒≤ (proj₂ (floorNatBounds (nonnegativeNumerator n) d m))))))

-- This is the actual rational floor bracket for arbitrary input
-- samples, including negative samples clipped to zero.


open Q using (ℚᵘ; 0ℚᵘ; _+_; _*_; _-_; _≤_; _≃_; ∣_∣)

addNN : ∀ a b → 0ℚᵘ ≤ a → 0ℚᵘ ≤ b → 0ℚᵘ ≤ a + b
addNN a b p q = QP.nonNegative⁻¹ (a + b)
  {{QP.nonNeg+nonNeg⇒nonNeg a {{Q.nonNegative p}} b {{Q.nonNegative q}}}}

mulNN : ∀ a b → 0ℚᵘ ≤ a → 0ℚᵘ ≤ b → 0ℚᵘ ≤ a * b
mulNN a b p q = QP.nonNegative⁻¹ (a * b)
  {{QP.nonNeg*nonNeg⇒nonNeg a {{Q.nonNegative p}} b {{Q.nonNegative q}}}}

clipNN : ∀ q → 0ℚᵘ ≤ clip q
clipNN (Q.mkℚᵘ n d) = Q.*≤* (+≤+ z≤n)

clipMax : ∀ q → clip q ≃ Q._⊔_ 0ℚᵘ q
clipMax (Q.mkℚᵘ (+ n) d) = QP.≃-sym (QP.p≤q⇒p⊔q≃q (Q.*≤* (+≤+ z≤n)))
clipMax (Q.mkℚᵘ (-[1+ n ]) d) =
  QP.≃-trans (Q.*≡* refl) (QP.≃-sym (QP.p≥q⇒p⊔q≃p (Q.*≤* -≤+)))

belowClip : ∀ q → q ≤ clip q
belowClip q = QP.≤-respʳ-≃ (QP.≃-sym (clipMax q)) (QP.p≤q⊔p q 0ℚᵘ)

fromAbsolute : ∀ a b e → 0ℚᵘ ≤ e → ∣ a - b ∣ ≤ e → a ≤ b + e
fromAbsolute a b e en bound with QP.≤-total a b
... | inj₁ ab = QP.≤-trans ab (QP.p≤p+q b e {{Q.nonNegative en}})
... | inj₂ ba =
  QP.≤-respʳ-≃ (QP.+-comm e b)
    (QP.≤-respˡ-≃
      (let open QS in solve 2 (λ a b → (a ⊖ b) ⊕ b ⊜ a) QP.≃-refl a b)
      (QP.+-monoˡ-≤ b (QP.≤-respˡ-≃ (QP.0≤p⇒∣p∣≃p (QP.p≤q⇒0≤q-p ba)) bound)))

clippedUpper : ∀ a b e → 0ℚᵘ ≤ e → ∣ a - b ∣ ≤ e → clip a ≤ clip b + e
clippedUpper a b e en bound =
  QP.≤-respˡ-≃ (QP.≃-sym (clipMax a))
    (QP.⊔-lub (addNN (clip b) e (clipNN b) en)
      (QP.≤-trans (fromAbsolute a b e en bound) (QP.+-monoˡ-≤ e (belowClip b))))

squareReflect : ∀ a b → 0ℚᵘ ≤ b → a * a ≤ b * b → a ≤ b
squareReflect a b bn bound with QP._≤?_ a b
... | yes ab = ab
... | no notAB =
  ⊥-elim (QP.<-irrefl QP.≃-refl
    (QP.<-≤-trans (QP.*-mono-<-nonNeg {{Q.nonNegative bn}} {{Q.nonNegative bn}}
      (QP.≰⇒> notAB) (QP.≰⇒> notAB)) bound))

-- Root-free directed comparison: the square gap pays the linear
-- gap by a positive polynomial. No pre-existing real sqrt is used.
rootDirected : ∀ a b u v q r →
  0ℚᵘ ≤ b → 0ℚᵘ ≤ u → 0ℚᵘ ≤ v →
  a * a ≤ q → q ≤ r + (u * u + v * v) → r ≤ (b + v) * (b + v) →
  a ≤ b + ((u + u) + (v + v))
rootDirected a b u v q r bn un vn lo cross hi =
  let
    two = + 2 Q./ 1
    tn : 0ℚᵘ ≤ two
    tn = Q.*≤* (+≤+ z≤n)
    extra = (two * (b + v)) * (u + v) + (two * u) * v
    extraNN = addNN _ _
      (mulNN _ _ (mulNN _ _ tn (addNN b v bn vn)) (addNN u v un vn))
      (mulNN _ _ (mulNN _ _ tn un) vn)
    base = (b + v) * (b + v) + (u * u + v * v)
    mid = b + (u + (v + v))
    expand : base + extra ≃ mid * mid
    expand = let open QS in solve 3
      (λ b u v → (((b ⊕ v) ⊗ (b ⊕ v)) ⊕ ((u ⊗ u) ⊕ (v ⊗ v))) ⊕
        (((Κ (+ 2 Q./ 1) ⊗ (b ⊕ v)) ⊗ (u ⊕ v)) ⊕ ((Κ (+ 2 Q./ 1) ⊗ u) ⊗ v))
        ⊜ (b ⊕ (u ⊕ (v ⊕ v))) ⊗ (b ⊕ (u ⊕ (v ⊕ v)))) QP.≃-refl b u v
    midBound = squareReflect a mid (addNN b _ bn (addNN u _ un (addNN v v vn vn)))
      (QP.≤-trans lo (QP.≤-trans cross
        (QP.≤-trans (QP.+-monoˡ-≤ (u * u + v * v) hi)
          (QP.≤-respʳ-≃ expand (QP.p≤p+q base extra {{Q.nonNegative extraNN}})))))
    finalBound : mid + u ≃ b + ((u + u) + (v + v))
    finalBound = let open QS in solve 3
      (λ b u v → (b ⊕ (u ⊕ (v ⊕ v))) ⊕ u ⊜ b ⊕ ((u ⊕ u) ⊕ (v ⊕ v))) QP.≃-refl b u v
  in QP.≤-trans midBound (QP.≤-respʳ-≃ finalBound (QP.p≤p+q mid u {{Q.nonNegative un}}))

mesh : Nat → Nat
mesh n = 8 *N suc n

unitMesh : Nat → ℚᵘ
unitMesh n = + 1 Q./ mesh n

unitMeshNN : ∀ n → 0ℚᵘ ≤ unitMesh n
unitMeshNN n = Q.*≤* (+≤+ z≤n)

reciprocalSquare : (m : Nat) → .{{_ : NonZero m}} →
  (+ 1 Q./ m) * (+ 1 Q./ m) ≃ (+ 1 Q./ (m *N m))
reciprocalSquare (suc m) = QP.≃-refl

raw : R.ℝ → Nat → ℚᵘ
raw d n = R.seq d (mesh n *N mesh n)

rootRead : ∀ d n → rootApprox d (suc n) ≡ floorQ (raw d n) (mesh n)
rootRead d n = refl

rawFast : ∀ d m n →
  ∣ raw d m - raw d n ∣ ≤ unitMesh m * unitMesh m + unitMesh n * unitMesh n
rawFast d m n = QP.≤-respʳ-≃
  (QP.+-cong (QP.≃-sym (reciprocalSquare (mesh m))) (QP.≃-sym (reciprocalSquare (mesh n))))
  (R.fast-reg d (mesh m *N mesh m) (mesh n *N mesh n))

error : Nat → Nat → ℚᵘ
error m n = (unitMesh m + unitMesh m) + (unitMesh n + unitMesh n)

errorNN : ∀ m n → 0ℚᵘ ≤ error m n
errorNN m n = addNN _ _
  (addNN _ _ (unitMeshNN m) (unitMeshNN m)) (addNN _ _ (unitMeshNN n) (unitMeshNN n))

rootUpper : ∀ d m n → rootApprox d (suc m) ≤ rootApprox d (suc n) + error m n
rootUpper d m n rewrite rootRead d m | rootRead d n =
  rootDirected (floorQ (raw d m) (mesh m)) (floorQ (raw d n) (mesh n))
    (unitMesh m) (unitMesh n) (clip (raw d m)) (clip (raw d n))
    (floorNN (raw d n) (mesh n)) (unitMeshNN m) (unitMeshNN n)
    (floorLower (raw d m) (mesh m))
    (clippedUpper (raw d m) (raw d n) _
      (addNN _ _ (mulNN _ _ (unitMeshNN m) (unitMeshNN m))
        (mulNN _ _ (unitMeshNN n) (unitMeshNN n))) (rawFast d m n))
    (floorUpper (raw d n) (mesh n))

errorSym : ∀ m n → error m n ≃ error n m
errorSym m n = QP.+-comm (unitMesh m + unitMesh m) (unitMesh n + unitMesh n)

meshEight : ∀ n → ((+ 4 Q./ 1) * unitMesh n) + ((+ 4 Q./ 1) * unitMesh n) ≃ (+ 1 Q./ suc n)
meshEight n = Recip.doubleScaledReciprocalEquivalent 4 (suc n)

errorFour : ∀ m n → (error m n + error m n) + (error m n + error m n) ≃
  (+ 1 Q./ suc m) + (+ 1 Q./ suc n)
errorFour m n =
  QP.≃-trans
    (let open QS in solve 2
      (λ u v → (((u ⊕ u) ⊕ (v ⊕ v)) ⊕ ((u ⊕ u) ⊕ (v ⊕ v))) ⊕
        (((u ⊕ u) ⊕ (v ⊕ v)) ⊕ ((u ⊕ u) ⊕ (v ⊕ v))) ⊜
        (((Κ (+ 4 Q./ 1) ⊗ u) ⊕ (Κ (+ 4 Q./ 1) ⊗ u))) ⊕
        (((Κ (+ 4 Q./ 1) ⊗ v) ⊕ (Κ (+ 4 Q./ 1) ⊗ v)))) QP.≃-refl (unitMesh m) (unitMesh n))
    (QP.+-cong (meshEight m) (meshEight n))

rootRegular : ∀ d m n → .{{_ : NonZero m}} → .{{_ : NonZero n}} →
  ∣ rootApprox d m - rootApprox d n ∣ ≤ (+ 1 Q./ m) + (+ 1 Q./ n)
rootRegular d (suc m) (suc n) =
  let e = error m n
      doubleNN = addNN e e (errorNN m n) (errorNN m n)
  in QP.≤-trans
    (Abs.absoluteDifferenceBound {leftError = e} {rightError = e}
      {{Q.nonNegative (errorNN m n)}} {{Q.nonNegative (errorNN m n)}}
      (rootUpper d m n)
      (QP.≤-respʳ-≃ (QP.+-cong QP.≃-refl (errorSym n m)) (rootUpper d n m)))
    (QP.≤-respʳ-≃ (errorFour m n)
      (QP.p≤p+q (e + e) (e + e) {{Q.nonNegative doubleNN}}))

-- Actual vendored Real.mkℝ, with the now-written regularity proof.
regularRoot : R.ℝ → R.ℝ
regularRoot d = Approx.realizeRegularApproximation (record
  { approximation = rootApprox d
  ; regular = rootRegular d
  })



quarterQ : ℚᵘ
quarterQ = + 1 Q./ 4

quarter : R.ℝ
quarter = R._⋆ quarterQ

-- At root precision 4, the sample is seq(d,1024). The positive
-- pivot certificate is NonNegative(d-1/4), so its precision
-- 512 directly controls that very sample (vendor addition doubles).
pivotRawLower : ∀ d → R._≤_ quarter d → (+ 127 Q./ 512) ≤ raw d 3
pivotRawLower d (R.nonNeg* p) =
  QP.≤-respˡ-≃
    (let open QS in solve 0 ((⊝ (Κ (+ 1 Q./ 512))) ⊕ Κ quarterQ ⊜ Κ (+ 127 Q./ 512)) QP.≃-refl)
    (QP.≤-respʳ-≃
      (let open QS in solve 1 (λ x → (x ⊖ Κ quarterQ) ⊕ Κ quarterQ ⊜ x) QP.≃-refl (raw d 3))
      (QP.+-monoˡ-≤ quarterQ (p 512 {λ ()})))

pivotSamplePositive : ∀ d → R._≤_ quarter d → Q._<_ quarterQ (rootApprox d 4)
pivotSamplePositive d pivot = QP.≰⇒> impossible
  where
  a = floorQ (raw d 3) (mesh 3)
  e = unitMesh 3
  impossible : a ≤ quarterQ → ⊥
  impossible small =
    let
      lo = QP.≤-trans (pivotRawLower d pivot) (belowClip (raw d 3))
      upper = QP.≤-trans lo (floorUpper (raw d 3) (mesh 3))
      nn = addNN a e (floorNN (raw d 3) (mesh 3)) (unitMeshNN 3)
      bound = QP.+-monoˡ-≤ e small
      sqBound = QP.*-mono-≤-nonNeg {{Q.nonNegative nn}} {{Q.nonNegative nn}} bound bound
      bad = QP.≤-trans upper sqBound
      strict : Q._<_ ((quarterQ + e) * (quarterQ + e)) (+ 127 Q./ 512)
      strict = toWitness {a? = QP._<?_ ((quarterQ + e) * (quarterQ + e)) (+ 127 Q./ 512)} _
    in QP.<-irrefl QP.≃-refl (QP.<-≤-trans strict bad)

regularRootPositive : ∀ d → R._≤_ quarter d → R._<_ R.0ℝ (regularRoot d)
regularRootPositive d pivot =
  RP.posx⇒0<x (R.pos* (3 , pivotSamplePositive d pivot))


-- Positive precision (rather than predecessor) view of the same sequence.
delta : (p : Nat) → .{{_ : NonZero p}} → ℚᵘ
delta p = + 1 Q./ (8 *N p)

deltaNN : ∀ p → .{{_ : NonZero p}} → 0ℚᵘ ≤ delta p
deltaNN p = Q.*≤* (+≤+ z≤n)

sample : R.ℝ → Nat → ℚᵘ
sample d p = R.seq d ((8 *N p) *N (8 *N p))

sampleFloorNN : ∀ d p → .{{_ : NonZero p}} → 0ℚᵘ ≤ rootApprox d p
sampleFloorNN d (suc p) = floorNN (raw d p) (mesh p)

sampleFloorLower : ∀ d p → .{{_ : NonZero p}} →
  rootApprox d p * rootApprox d p ≤ clip (sample d p)
sampleFloorLower d (suc p) = floorLower (raw d p) (mesh p)

sampleFloorUpper : ∀ d p → .{{_ : NonZero p}} →
  clip (sample d p) ≤ (rootApprox d p + delta p) * (rootApprox d p + delta p)
sampleFloorUpper d (suc p) = floorUpper (raw d p) (mesh p)

sampleNonnegative : ∀ d → R.NonNegative d → (p : Nat) → .{{_ : NonZero p}} →
  Q.- (delta p * delta p) ≤ sample d p
sampleNonnegative d (R.nonNeg* proof) (suc p) =
  QP.≤-respˡ-≃ (QP.-‿cong (QP.≃-sym (reciprocalSquare (mesh p))))
    (proof (mesh p *N mesh p) {λ ()})

clippingError : ∀ a e → 0ℚᵘ ≤ e → Q.- e ≤ a → clip a ≤ a + e
clippingError a e en lo =
  QP.≤-respˡ-≃ (QP.≃-sym (clipMax a))
    (QP.⊔-lub
      (QP.≤-respˡ-≃ (let open QS in solve 1 (λ e → (⊝ e) ⊕ e ⊜ Κ 0ℚᵘ) QP.≃-refl e)
        (QP.+-monoˡ-≤ e lo))
      (QP.p≤p+q a e {{Q.nonNegative en}}))

sampleDistance : ∀ d p n → .{{_ : NonZero p}} → .{{_ : NonZero n}} →
  ∣ sample d p - R.seq d n ∣ ≤ delta p * delta p + (+ 1 Q./ n)
sampleDistance d (suc p) n =
  QP.≤-respʳ-≃ (QP.+-cong (QP.≃-sym (reciprocalSquare (mesh p))) QP.≃-refl)
    (R.fast-reg d (mesh p *N mesh p) n)

sampleDistanceReverse : ∀ d p n → .{{_ : NonZero p}} → .{{_ : NonZero n}} →
  ∣ R.seq d n - sample d p ∣ ≤ (+ 1 Q./ n) + delta p * delta p
sampleDistanceReverse d (suc p) n =
  QP.≤-respʳ-≃ (QP.+-cong QP.≃-refl (QP.≃-sym (reciprocalSquare (mesh p))))
    (R.fast-reg d n (mesh p *N mesh p))

-- Both directed estimates with ONE common radius give that radius,
-- not the sum of the two errors.
subBound : ∀ a b e → a ≤ b + e → a - b ≤ e
subBound a b e le =
  QP.≤-respʳ-≃
    (let open QS in solve 2 (λ b e → (b ⊕ e) ⊖ b ⊜ e) QP.≃-refl b e)
    (QP.+-monoˡ-≤ (Q.- b) le)

absoluteTight : ∀ a b e → a ≤ b + e → b ≤ a + e → ∣ a - b ∣ ≤ e
absoluteTight a b e ab ba with QP.∣p∣≡p∨∣p∣≡-p (a - b)
... | inj₁ p = subst (λ t → t ≤ e) (sym p) (subBound a b e ab)
... | inj₂ p = subst (λ t → t ≤ e) (sym p)
  (QP.≤-respˡ-≃ (QP.≃-sym (Abs.negDifferenceEquivalentReverse a b)) (subBound b a e ba))

scaleQ : Nat → ℚᵘ
scaleQ k = + k Q./ 1

scaleNN : ∀ k → 0ℚᵘ ≤ scaleQ k
scaleNN k = Q.*≤* (+≤+ z≤n)

oneBelowScale : ∀ k → .{{_ : NonZero k}} → (+ 1 Q./ 1) ≤ scaleQ k
oneBelowScale (suc k) = Q.*≤* (+≤+ (NP.*-mono-≤ (s≤s z≤n) NP.≤-refl))

deltaBelowOne : ∀ p → .{{_ : NonZero p}} → delta p ≤ (+ 1 Q./ 1)
deltaBelowOne (suc p) = Q.*≤* (+≤+
  (NP.*-mono-≤ NP.≤-refl (NP.*-mono-≤ (s≤s z≤n) (s≤s z≤n))))

-- At the actual vendor multiplication precision p=2*k*n,
-- 16*k*delta(p)=1/n, by TWO existing scaled-reciprocal laws.
sixteenMargin : ∀ k n → .{{_ : NonZero k}} → .{{_ : NonZero n}} →
  let p = Recip.productPrecision k n
      u = delta p
  in (+ 16 Q./ 1) * (scaleQ k * u) ≃ (+ 1 Q./ n)
sixteenMargin k n =
  let p = Recip.productPrecision k n
      u = delta p
      w = ((+ 4 Q./ 1) * u) + ((+ 4 Q./ 1) * u)
      eight = Recip.doubleScaledReciprocalEquivalent 4 p
  in QP.≃-trans
    (let open QS in solve 2
      (λ k u → Κ (+ 16 Q./ 1) ⊗ (k ⊗ u) ⊜
        (k ⊗ ((Κ (+ 4 Q./ 1) ⊗ u) ⊕ (Κ (+ 4 Q./ 1) ⊗ u))) ⊕
        (k ⊗ ((Κ (+ 4 Q./ 1) ⊗ u) ⊕ (Κ (+ 4 Q./ 1) ⊗ u))))
      QP.≃-refl (scaleQ k) u)
    (QP.≃-trans
      (QP.+-cong (QP.*-cong QP.≃-refl eight) (QP.*-cong QP.≃-refl eight))
      (Recip.doubleScaledReciprocalEquivalent k n))

margin : ℚᵘ → ℚᵘ → ℚᵘ
margin K u = (K * u + K * u) + (u * u + u * u)

marginPaid : ∀ k n → .{{_ : NonZero k}} → .{{_ : NonZero n}} →
  margin (scaleQ k) (delta (Recip.productPrecision k n)) ≤ (+ 1 Q./ n)
marginPaid k n =
  let
    p = Recip.productPrecision k n
    u = delta p
    K = scaleQ k
    a = K * u
    an = mulNN K u (scaleNN k) (deltaNN p)
    four = (a + a) + (a + a)
    fourNN = addNN _ _ (addNN a a an an) (addNN a a an an)
    extra = four + (four + four)
    extraNN = addNN _ _ fourNN (addNN four four fourNN fourNN)
    small = QP.*-monoˡ-≤-nonNeg u {{Q.nonNegative (deltaNN p)}}
      (QP.≤-trans (deltaBelowOne p) (oneBelowScale k))
  in QP.≤-trans
    (QP.+-mono-≤ QP.≤-refl (QP.+-mono-≤ small small))
    (QP.≤-respʳ-≃
      (QP.≃-trans
        (let open QS in solve 2
          (λ K u →
            (((K ⊗ u) ⊕ (K ⊗ u)) ⊕ ((K ⊗ u) ⊕ (K ⊗ u))) ⊕
            ((((K ⊗ u) ⊕ (K ⊗ u)) ⊕ ((K ⊗ u) ⊕ (K ⊗ u))) ⊕
             ((((K ⊗ u) ⊕ (K ⊗ u)) ⊕ ((K ⊗ u) ⊕ (K ⊗ u))) ⊕
              (((K ⊗ u) ⊕ (K ⊗ u)) ⊕ ((K ⊗ u) ⊕ (K ⊗ u)))))
            ⊜ Κ (+ 16 Q./ 1) ⊗ (K ⊗ u)) QP.≃-refl K u)
        (sixteenMargin k n))
      (QP.p≤p+q four extra {{Q.nonNegative extraNN}}))

-- Actual semantic square estimate, without using sqrt(d) in its proof.
squareAt : ∀ d → R.NonNegative d → (k n : Nat) → .{{_ : NonZero k}} → .{{_ : NonZero n}} →
  let p = Recip.productPrecision k n
  in rootApprox d p ≤ scaleQ k →
    ∣ rootApprox d p * rootApprox d p - R.seq d n ∣ ≤ (+ 2 Q./ n)
squareAt d nn k n upper =
  let
    p = Recip.productPrecision k n
    u = delta p
    a = rootApprox d p
    b = R.seq d n
    K = scaleQ k
    e = + 1 Q./ n
    v = u * u
    vn = mulNN u u (deltaNN p) (deltaNN p)
    en : 0ℚᵘ ≤ e
    en = Q.*≤* (+≤+ z≤n)
    w = K * u
    wn = mulNN K u (scaleNN k) (deltaNN p)
    gap = (w + w) + v
    gNN = addNN _ _ (addNN _ _ wn wn) vn
    m = margin K u
    mn = addNN _ _ (addNN _ _ wn wn) (addNN _ _ vn vn)
    sampleToB = fromAbsolute (sample d p) b (v + e)
      (addNN v e vn en) (sampleDistance d p n)
    bToSample = fromAbsolute b (sample d p) (e + v)
      (addNN e v en vn) (sampleDistanceReverse d p n)
    clipToSample = clippingError (sample d p) v vn (sampleNonnegative d nn p)
    sqGap = QP.≤-trans (sampleFloorUpper d p)
      (QP.≤-respˡ-≃ (QP.≃-sym (Sq.upperSquareExpansion a u))
        (QP.+-monoʳ-≤ (a * a)
          (QP.+-mono-≤
            (QP.+-mono-≤ (QP.*-monoˡ-≤-nonNeg u {{Q.nonNegative (deltaNN p)}} upper)
                          (QP.*-monoˡ-≤-nonNeg u {{Q.nonNegative (deltaNN p)}} upper))
            QP.≤-refl)))
    ab : a * a ≤ b + (e + m)
    ab = QP.≤-trans (sampleFloorLower d p)
      (QP.≤-trans clipToSample
        (QP.≤-trans (QP.+-monoˡ-≤ v sampleToB)
          (QP.≤-respʳ-≃
            (let open QS in solve 4
              (λ b v e w → ((b ⊕ (v ⊕ e)) ⊕ v) ⊕ (w ⊕ w) ⊜
                b ⊕ (e ⊕ ((w ⊕ w) ⊕ (v ⊕ v)))) QP.≃-refl b v e w)
            (QP.p≤p+q ((b + (v + e)) + v) (w + w) {{Q.nonNegative (addNN w w wn wn)}}))))
    ba : b ≤ a * a + (e + m)
    ba = QP.≤-trans bToSample
      (QP.≤-trans (QP.+-monoˡ-≤ (e + v) (belowClip (sample d p)))
        (QP.≤-respʳ-≃
          (let open QS in solve 4
            (λ a w v e → ((a ⊗ a) ⊕ ((w ⊕ w) ⊕ v)) ⊕ (e ⊕ v)
              ⊜ (a ⊗ a) ⊕ (e ⊕ ((w ⊕ w) ⊕ (v ⊕ v)))) QP.≃-refl a w v e)
          (QP.+-monoˡ-≤ (e + v) sqGap)))
  in QP.≤-trans (absoluteTight (a * a) b (e + m) ab ba)
    (QP.≤-respʳ-≃ (Recip.oneOverPlusOneOverEquivalentTwoOver n)
      (QP.+-monoʳ-≤ e (marginPaid k n)))

rootSquare : ∀ d → R.NonNegative d →
  R._≃_ (R._*_ (regularRoot d) (regularRoot d)) d
rootSquare d nn rewrite NP.⊔-idem (R.K (regularRoot d)) =
  R.*≃* λ { (suc n) →
    let x = regularRoot d
        k = R.K x
        p = Recip.productPrecision k (suc n)
        upper = QP.≤-respˡ-≃ (QP.0≤p⇒∣p∣≃p (sampleFloorNN d p))
          (QP.<⇒≤ (R.canonical-strict-upper-bound x p))
    in squareAt d nn k (suc n) upper }

-- Actual atlas consumer, with the selected positive pivot supplied by
-- the original base chart admission. No external PositiveRoot provider.
positiveRoot : ∀ d → R._≤_ quarter d → R.NonNegative d → Atlas.PositiveRoot d
positiveRoot d pivot nn = record
  { root = regularRoot d
  ; positive = regularRootPositive d pivot
  ; square = rootSquare d nn
  }


quarterNonnegative : R._≤_ R.0ℝ quarter
quarterNonnegative = RP.p≤q⇒p⋆≤q⋆ 0ℚᵘ quarterQ (Q.*≤* (+≤+ z≤n))

admittedRoot : ∀ d → R._≤_ quarter d → Atlas.PositiveRoot d
admittedRoot d p = positiveRoot d p
  (RP.0≤x⇒nonNegx (RP.≤-trans quarterNonnegative p))

northAdmitted : ∀ p → R._≤_ quarter (Atlas.d p) → Atlas.PositiveRoot (Atlas.d p)
northAdmitted p q = admittedRoot (Atlas.d p) q

southAdmitted : ∀ p → R._≤_ quarter (Atlas.e p) → Atlas.PositiveRoot (Atlas.e p)
southAdmitted p q = admittedRoot (Atlas.e p) q
