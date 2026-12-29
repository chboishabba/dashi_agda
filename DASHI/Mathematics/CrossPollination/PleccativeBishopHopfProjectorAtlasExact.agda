module DASHI.Mathematics.CrossPollination.PleccativeBishopHopfProjectorAtlasExact where

-- JMD/DASHI. Classical rank-one projector charts on the original
-- Bishop spinor carrier. No global section, no decidable real order.
-- The projective frame changes are root-free. The unit sections use
-- the positive-root producer separately; no root axiom introduced.
-- Source-written; kernel acceptance pending.

open import Data.Product using (_,_)
open import Data.Integer.Base using (+_)
open import Data.Rational.Unnormalised using (_/_)
import Real as R
import RealProperties as RP
import Inverse as I
import DASHI.Foundations.BishopGeometricReciprocalSquareFromCrossExact as Inv
import DASHI.Analysis.BishopComplexSeriesConvergenceExact as C
open import DASHI.Analysis.BishopComplexAlgebraExact as A using (_*C_; scaleC)
import DASHI.Mathematics.CrossPollination.PleccativeBishopHopfExact as H

open H using (Z; Spinor; Unit; _≈_; _≈S_; norm; bar; cross; total; act)

record Base : Set where
  constructor base
  field
    d e : R.ℝ
    z : Z
    traceOne : R._≃_ (R._+_ d e) R.1ℝ
    determinantZero : R._≃_ (norm z) (R._*_ d e)
open Base public

normCross : ∀ a b → R._≃_ (norm (a *C bar b)) (R._*_ (norm a) (norm b))
normCross (C.complex a b) (C.complex c d) =
  let open RP.ℝ-Solver in
  solve 4 (λ a b c d →
    (((a ⊗ c) ⊖ (b ⊗ (⊝ d))) ⊗ ((a ⊗ c) ⊖ (b ⊗ (⊝ d)))) ⊕
    (((a ⊗ (⊝ d)) ⊕ (b ⊗ c)) ⊗ ((a ⊗ (⊝ d)) ⊕ (b ⊗ c)))
    ⊜ ((a ⊗ a) ⊕ (b ⊗ b)) ⊗ ((c ⊗ c) ⊕ (d ⊗ d)))
    RP.≃-refl a b c d

project : (x : Spinor) → Unit x → Base
project (a , b) hx = base (norm a) (norm b) (cross (a , b)) hx (normCross a b)

real : R.ℝ → Z
real s = C.complex s R.0ℝ

scaleSpinor : R.ℝ → Spinor → Spinor
scaleSpinor s (a , b) = scaleC s a , scaleC s b

scaleSpinorCong : ∀ {s t x y} → R._≃_ s t → x ≈S y →
  scaleSpinor s x ≈S scaleSpinor t y
scaleSpinorCong {x = (a , b)} {y = (c , d)} e (p , q) =
  H.scaleCong e p , H.scaleCong e q

north south : Base → Spinor
north p = real (d p) , bar (z p)
south p = z p , real (e p)

northTotalExpansion : ∀ d z → R._≃_ (total (real d , bar z))
  (R._+_ (R._*_ d d) (norm z))
northTotalExpansion d (C.complex a b) =
  let open RP.ℝ-Solver in
  solve 3 (λ d a b →
    ((d ⊗ d) ⊕ (Κ (+ 0 / 1) ⊗ Κ (+ 0 / 1))) ⊕ ((a ⊗ a) ⊕ ((⊝ b) ⊗ (⊝ b)))
    ⊜ (d ⊗ d) ⊕ ((a ⊗ a) ⊕ (b ⊗ b)))
    RP.≃-refl d a b

southTotalExpansion : ∀ e z → R._≃_ (total (z , real e))
  (R._+_ (norm z) (R._*_ e e))
southTotalExpansion e (C.complex a b) =
  let open RP.ℝ-Solver in
  solve 3 (λ e a b →
    ((a ⊗ a) ⊕ (b ⊗ b)) ⊕ ((e ⊗ e) ⊕ (Κ (+ 0 / 1) ⊗ Κ (+ 0 / 1)))
    ⊜ ((a ⊗ a) ⊕ (b ⊗ b)) ⊕ (e ⊗ e))
    RP.≃-refl e a b

factorNorth : ∀ d e → R._≃_ (R._+_ (R._*_ d d) (R._*_ d e))
  (R._*_ d (R._+_ d e))
factorNorth d e =
  let open RP.ℝ-Solver in
  solve 2 (λ d e → (d ⊗ d) ⊕ (d ⊗ e) ⊜ d ⊗ (d ⊕ e)) RP.≃-refl d e

factorSouth : ∀ d e → R._≃_ (R._+_ (R._*_ d e) (R._*_ e e))
  (R._*_ e (R._+_ d e))
factorSouth d e =
  let open RP.ℝ-Solver in
  solve 2 (λ d e → (d ⊗ e) ⊕ (e ⊗ e) ⊜ e ⊗ (d ⊕ e)) RP.≃-refl d e

northNorm : ∀ p → R._≃_ (total (north p)) (d p)
northNorm p =
  RP.≃-trans (northTotalExpansion (d p) (z p))
    (RP.≃-trans (RP.+-cong RP.≃-refl (determinantZero p))
      (RP.≃-trans (factorNorth (d p) (e p))
        (RP.≃-trans (RP.*-cong RP.≃-refl (traceOne p)) (H.mulOne (d p)))))

southNorm : ∀ p → R._≃_ (total (south p)) (e p)
southNorm p =
  RP.≃-trans (southTotalExpansion (e p) (z p))
    (RP.≃-trans (RP.+-cong (determinantZero p) RP.≃-refl)
      (RP.≃-trans (factorSouth (d p) (e p))
        (RP.≃-trans (RP.*-cong RP.≃-refl (traceOne p)) (H.mulOne (e p)))))

realMul : ∀ d z → (real d *C z) ≈ scaleC d z
realMul d (C.complex a b) =
  (let open RP.ℝ-Solver in
   solve 3 (λ d a b → (d ⊗ a) ⊖ (Κ (+ 0 / 1) ⊗ b) ⊜ d ⊗ a) RP.≃-refl d a b)
  ,
  (let open RP.ℝ-Solver in
   solve 3 (λ d a b → (d ⊗ b) ⊕ (Κ (+ 0 / 1) ⊗ a) ⊜ d ⊗ b) RP.≃-refl d a b)

conjugateProduct : ∀ z → (bar z *C z) ≈ real (norm z)
conjugateProduct (C.complex a b) =
  (let open RP.ℝ-Solver in
   solve 2 (λ a b → (a ⊗ a) ⊖ ((⊝ b) ⊗ b) ⊜ (a ⊗ a) ⊕ (b ⊗ b)) RP.≃-refl a b)
  ,
  (let open RP.ℝ-Solver in
   solve 2 (λ a b → (a ⊗ b) ⊕ ((⊝ b) ⊗ a) ⊜ Κ (+ 0 / 1)) RP.≃-refl a b)

productConjugate : ∀ z → (z *C bar z) ≈ real (norm z)
productConjugate (C.complex a b) =
  (let open RP.ℝ-Solver in
   solve 2 (λ a b → (a ⊗ a) ⊖ (b ⊗ (⊝ b)) ⊜ (a ⊗ a) ⊕ (b ⊗ b)) RP.≃-refl a b)
  ,
  (let open RP.ℝ-Solver in
   solve 2 (λ a b → (a ⊗ (⊝ b)) ⊕ (b ⊗ a) ⊜ Κ (+ 0 / 1)) RP.≃-refl a b)

realCong : ∀ {a b} → R._≃_ a b → real a ≈ real b
realCong p = p , RP.≃-refl

realScale : ∀ d e → real (R._*_ d e) ≈ scaleC d (real e)
realScale d e = RP.≃-refl ,
  (let open RP.ℝ-Solver in
   solve 1 (λ d → Κ (+ 0 / 1) ⊜ d ⊗ Κ (+ 0 / 1)) RP.≃-refl d)

-- Polynomial frame change, even at the poles. The positive pivot
-- is required only when dividing to make an invertible transition.
northToSouth : ∀ p → act (north p) (z p) ≈S scaleSpinor (d p) (south p)
northToSouth p = realMul (d p) (z p) ,
  H.transC (conjugateProduct (z p))
    (H.transC (realCong (determinantZero p)) (realScale (d p) (e p)))

southToNorth : ∀ p → act (south p) (bar (z p)) ≈S scaleSpinor (e p) (north p)
southToNorth p =
  H.transC (productConjugate (z p))
    (H.transC (realCong (RP.≃-trans (determinantZero p) (RP.*-comm (d p) (e p))))
      (realScale (e p) (d p)))
  , realMul (e p) (bar (z p))

actScale : ∀ a b r → (a *C scaleC r b) ≈ scaleC r (a *C b)
actScale (C.complex a b) (C.complex c d) r =
  (let open RP.ℝ-Solver in
   solve 5 (λ a b c d r →
     (a ⊗ (r ⊗ c)) ⊖ (b ⊗ (r ⊗ d)) ⊜ r ⊗ ((a ⊗ c) ⊖ (b ⊗ d)))
     RP.≃-refl a b c d r)
  ,
  (let open RP.ℝ-Solver in
   solve 5 (λ a b c d r →
     (a ⊗ (r ⊗ d)) ⊕ (b ⊗ (r ⊗ c)) ⊜ r ⊗ ((a ⊗ d) ⊕ (b ⊗ c)))
     RP.≃-refl a b c d r)

actScaleSpinor : ∀ x u r → act x (scaleC r u) ≈S scaleSpinor r (act x u)
actScaleSpinor (a , b) u r = actScale a u r , actScale b u r

scaleCompose : ∀ r s x → scaleC r (scaleC s x) ≈ scaleC (R._*_ r s) x
scaleCompose r s (C.complex a b) =
  (let open RP.ℝ-Solver in
   solve 3 (λ r s a → r ⊗ (s ⊗ a) ⊜ (r ⊗ s) ⊗ a) RP.≃-refl r s a)
  ,
  (let open RP.ℝ-Solver in
   solve 3 (λ r s b → r ⊗ (s ⊗ b) ⊜ (r ⊗ s) ⊗ b) RP.≃-refl r s b)

scaleSpinorCompose : ∀ r s x → scaleSpinor r (scaleSpinor s x) ≈S scaleSpinor (R._*_ r s) x
scaleSpinorCompose r s (a , b) = scaleCompose r s a , scaleCompose r s b

spinorRefl : ∀ x → x ≈S x
spinorRefl (a , b) = C.≈C-refl a , C.≈C-refl b

spinorTrans : ∀ {x y z} → x ≈S y → y ≈S z → x ≈S z
spinorTrans {(a , b)} {(c , d)} {(e , f)} (p , q) (r , s) = H.transC p r , H.transC q s

scaleSpinorOne : ∀ x → scaleSpinor R.1ℝ x ≈S x
scaleSpinorOne (a , b) = H.scaleOne a , H.scaleOne b

inverse : ∀ d → R._<_ R.0ℝ d → R.ℝ
inverse d positive = I._⁻¹ d (Inv.xNonzero positive)

inverseLeft : ∀ d (positive : R._<_ R.0ℝ d) → R._≃_ (R._*_ (inverse d positive) d) R.1ℝ
inverseLeft d p =
  RP.≃-trans (RP.*-comm (inverse d p) d) (I.*-inverseʳ d (Inv.xNonzero p))

transitionNS : ∀ p → R._<_ R.0ℝ (d p) → Z
transitionNS p q = scaleC (inverse (d p) q) (z p)

transitionSN : ∀ p → R._<_ R.0ℝ (e p) → Z
transitionSN p q = scaleC (inverse (e p) q) (bar (z p))

northChartChange : ∀ p (q : R._<_ R.0ℝ (d p)) →
  act (north p) (transitionNS p q) ≈S south p
northChartChange p q =
  let r = inverse (d p) q
  in spinorTrans (actScaleSpinor (north p) (z p) r)
    (spinorTrans (scaleSpinorCong RP.≃-refl (northToSouth p))
      (spinorTrans (scaleSpinorCompose r (d p) (south p))
        (spinorTrans (scaleSpinorCong (inverseLeft (d p) q) (spinorRefl (south p)))
          (scaleSpinorOne (south p)))))

southChartChange : ∀ p (q : R._<_ R.0ℝ (e p)) →
  act (south p) (transitionSN p q) ≈S north p
southChartChange p q =
  let r = inverse (e p) q
  in spinorTrans (actScaleSpinor (south p) (bar (z p)) r)
    (spinorTrans (scaleSpinorCong RP.≃-refl (southToNorth p))
      (spinorTrans (scaleSpinorCompose r (e p) (north p))
        (spinorTrans (scaleSpinorCong (inverseLeft (e p) q) (spinorRefl (north p)))
          (scaleSpinorOne (north p)))))

-- Actual local projective frames are nonzero under the pivot
-- certificate. Unit normalization and continuous smoothness are
-- separate from this polynomial/reciprocal transition theorem.


-- Positive roots are certificates consumed from a constructive
-- producer, not postulates. The dyadic enclosure producer and its
-- convergence proof are recorded in roadmap AE.
record PositiveRoot (d : R.ℝ) : Set where
  field
    root : R.ℝ
    positive : R._<_ R.0ℝ root
    square : R._≃_ (R._*_ root root) d
open PositiveRoot

invRoot : ∀ {d} → PositiveRoot d → R.ℝ
invRoot r = inverse (root r) (positive r)

northUnit : (p : Base) → PositiveRoot (d p) → Spinor
northUnit p r = real (root r) , scaleC (invRoot r) (bar (z p))

southSection : (p : Base) → PositiveRoot (e p) → Spinor
southSection p r = scaleC (invRoot r) (z p) , real (root r)

normReal : ∀ r → R._≃_ (norm (real r)) (R._*_ r r)
normReal r =
  let open RP.ℝ-Solver in
  solve 1 (λ r → (r ⊗ r) ⊕ (Κ (+ 0 / 1) ⊗ Κ (+ 0 / 1)) ⊜ r ⊗ r)
    RP.≃-refl r

normBar : ∀ z → R._≃_ (norm (bar z)) (norm z)
normBar (C.complex a b) =
  let open RP.ℝ-Solver in
  solve 2 (λ a b → (a ⊗ a) ⊕ ((⊝ b) ⊗ (⊝ b)) ⊜ (a ⊗ a) ⊕ (b ⊗ b))
    RP.≃-refl a b

normScale : ∀ r z → R._≃_ (norm (scaleC r z)) (R._*_ (R._*_ r r) (norm z))
normScale r (C.complex a b) =
  let open RP.ℝ-Solver in
  solve 3 (λ r a b → ((r ⊗ a) ⊗ (r ⊗ a)) ⊕ ((r ⊗ b) ⊗ (r ⊗ b))
    ⊜ (r ⊗ r) ⊗ ((a ⊗ a) ⊕ (b ⊗ b))) RP.≃-refl r a b

regroupRoot : ∀ i r q → R._≃_
  (R._*_ (R._*_ i i) (R._*_ (R._*_ r r) q))
  (R._*_ (R._*_ (R._*_ i r) (R._*_ i r)) q)
regroupRoot i r q =
  let open RP.ℝ-Solver in
  solve 3 (λ i r q → (i ⊗ i) ⊗ ((r ⊗ r) ⊗ q)
    ⊜ ((i ⊗ r) ⊗ (i ⊗ r)) ⊗ q) RP.≃-refl i r q

oneSquareScale : ∀ q → R._≃_ (R._*_ (R._*_ R.1ℝ R.1ℝ) q) q
oneSquareScale q =
  let open RP.ℝ-Solver in
  solve 1 (λ q → (Κ (+ 1 / 1) ⊗ Κ (+ 1 / 1)) ⊗ q ⊜ q) RP.≃-refl q

cancelRoot : ∀ {d} (r : PositiveRoot d) q →
  R._≃_ (R._*_ (R._*_ (invRoot r) (invRoot r)) (R._*_ d q)) q
cancelRoot r q =
  let i = invRoot r
      u = root r
      e = inverseLeft u (positive r)
  in RP.≃-trans (RP.*-cong RP.≃-refl (RP.*-cong (RP.≃-symm (square r)) RP.≃-refl))
    (RP.≃-trans (regroupRoot i u q)
      (RP.≃-trans (RP.*-cong (RP.*-cong e e) RP.≃-refl) (oneSquareScale q)))

northDiagFirst : ∀ p (r : PositiveRoot (d p)) →
  R._≃_ (norm (real (root r))) (d p)
northDiagFirst p r = RP.≃-trans (normReal (root r)) (square r)

northDiagSecond : ∀ p (r : PositiveRoot (d p)) →
  R._≃_ (norm (scaleC (invRoot r) (bar (z p)))) (e p)
northDiagSecond p r =
  RP.≃-trans (normScale (invRoot r) (bar (z p)))
    (RP.≃-trans (RP.*-cong RP.≃-refl (RP.≃-trans (normBar (z p)) (determinantZero p)))
      (cancelRoot r (e p)))

southDiagFirst : ∀ p (r : PositiveRoot (e p)) →
  R._≃_ (norm (scaleC (invRoot r) (z p))) (d p)
southDiagFirst p r =
  RP.≃-trans (normScale (invRoot r) (z p))
    (RP.≃-trans (RP.*-cong RP.≃-refl (RP.≃-trans (determinantZero p) (RP.*-comm (d p) (e p))))
      (cancelRoot r (d p)))

southDiagSecond : ∀ p (r : PositiveRoot (e p)) →
  R._≃_ (norm (real (root r))) (e p)
southDiagSecond p r = RP.≃-trans (normReal (root r)) (square r)

northIsUnit : ∀ p r → Unit (northUnit p r)
northIsUnit p r = RP.≃-trans
  (RP.+-cong (northDiagFirst p r) (northDiagSecond p r)) (traceOne p)

southIsUnit : ∀ p r → Unit (southSection p r)
southIsUnit p r = RP.≃-trans
  (RP.+-cong (southDiagFirst p r) (southDiagSecond p r)) (traceOne p)

northCrossPolynomial : ∀ r i z →
  cross (real r , scaleC i (bar z)) ≈ scaleC (R._*_ i r) z
northCrossPolynomial r i (C.complex a b) =
  (let open RP.ℝ-Solver in
   solve 4 (λ r i a b → (r ⊗ (i ⊗ a)) ⊖ (Κ (+ 0 / 1) ⊗ (⊝ (i ⊗ (⊝ b)))) ⊜ (i ⊗ r) ⊗ a)
     RP.≃-refl r i a b)
  ,
  (let open RP.ℝ-Solver in
   solve 4 (λ r i a b → (r ⊗ (⊝ (i ⊗ (⊝ b)))) ⊕ (Κ (+ 0 / 1) ⊗ (i ⊗ a)) ⊜ (i ⊗ r) ⊗ b)
     RP.≃-refl r i a b)

southCrossPolynomial : ∀ r i z →
  cross (scaleC i z , real r) ≈ scaleC (R._*_ i r) z
southCrossPolynomial r i (C.complex a b) =
  (let open RP.ℝ-Solver in
   solve 4 (λ r i a b → ((i ⊗ a) ⊗ r) ⊖ ((i ⊗ b) ⊗ (⊝ (Κ (+ 0 / 1)))) ⊜ (i ⊗ r) ⊗ a)
     RP.≃-refl r i a b)
  ,
  (let open RP.ℝ-Solver in
   solve 4 (λ r i a b → ((i ⊗ a) ⊗ (⊝ (Κ (+ 0 / 1)))) ⊕ ((i ⊗ b) ⊗ r) ⊜ (i ⊗ r) ⊗ b)
     RP.≃-refl r i a b)

northCross : ∀ p r → cross (northUnit p r) ≈ z p
northCross p r = H.transC (northCrossPolynomial (root r) (invRoot r) (z p))
  (H.transC (H.scaleCong (inverseLeft (root r) (positive r)) (C.≈C-refl (z p))) (H.scaleOne (z p)))

southCross : ∀ p r → cross (southSection p r) ≈ z p
southCross p r = H.transC (southCrossPolynomial (root r) (invRoot r) (z p))
  (H.transC (H.scaleCong (inverseLeft (root r) (positive r)) (C.≈C-refl (z p))) (H.scaleOne (z p)))

overlap : ∀ p r s → H.SameBase (northUnit p r) (southSection p s)
overlap p r s = record
  { sourceUnit = northIsUnit p r
  ; targetUnit = southIsUnit p s
  ; heightEqual = RP.≃-trans
      (RP.+-cong (northDiagFirst p r) (RP.-‿cong (northDiagSecond p r)))
      (RP.≃-symm (RP.+-cong (southDiagFirst p s) (RP.-‿cong (southDiagSecond p s))))
  ; crossEqual = H.transC (northCross p r) (H.symC (southCross p s))
  }

unitTransition : ∀ p r s → Z
unitTransition p r s = H.relative (northUnit p r) (southSection p s)

unitTransitionNorm : ∀ p r s → R._≃_ (norm (unitTransition p r s)) R.1ℝ
unitTransitionNorm p r s = H.relativeUnit _ _ (overlap p r s)

unitTransitionPaid : ∀ p r s → act (northUnit p r) (unitTransition p r s) ≈S southSection p s
unitTransitionPaid p r s = H.reopen _ _ (overlap p r s)

-- The actual pleccative receiver can consume the overlap phase.
unitTransitionProbes : ∀ p r s →
  act (northUnit p r) (H.decode (H.probe (unitTransition p r s))) ≈S southSection p s
unitTransitionProbes p r s = H.reopenFromProbes _ _ (overlap p r s)
