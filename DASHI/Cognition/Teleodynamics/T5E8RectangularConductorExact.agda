module DASHI.Cognition.Teleodynamics.T5E8RectangularConductorExact where

-- Johl Brown / DASHI: common-denominator normalization of the
-- EXISTING original E8 Fourier conductor, using its actual rectangle
-- preimages. Classical Smith/character arithmetic retains attribution.
-- No scalar pi/root construction, no change of lattice carrier.
-- Source-written; kernel acceptance outstanding.

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
import Data.Nat.Base as N
import Data.Nat.Properties as NP
open import Data.Integer using (ℤ; +_; _+_; _*_)
open import Data.Product using (_×_; _,_; proj₁; proj₂; Σ)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; sym; trans)
open import Data.Integer.Solver using (module +-*-Solver)
open +-*-Solver using (solve; con; _:+_; _:*_; _:=_)
import DASHI.Analysis.GeometricFourierKernelNormalFormExact as K
import DASHI.Analysis.GeometricFourierRamifiedDigitInductionExact as R
import DASHI.Cognition.Teleodynamics.T5E8RamifiedHistoryExact as H
import DASHI.Cognition.Teleodynamics.T5E8RectangularPeriodExact as P
import DASHI.Cognition.Teleodynamics.T5E8RamifiedCharacterExact as C
import DASHI.Cognition.Teleodynamics.T5E8UnimodularDualExact as D

width height : P.Level → ℤ
width (P.even j) = P.pow3 j
width (P.odd j) = P.pow3 j
height (P.even j) = P.pow3 j
height (P.odd j) = P.pow3 (suc j)

rectSame : ∀ l p → P.rectangle l p ≡ P.rect (width l) (height l) p
rectSame (P.even j) p = refl
rectSame (P.odd j) p = refl

RowRectangle : ℤ → P.Level → R.Pair → Set
RowRectangle m l (u , v) =
  C.Divides m (u * width l) × C.Divides m (v * height l)

rectMultiple : ∀ m l p → RowRectangle m l p →
  ∀ q → C.Divides m (C.pair p (P.rectangle l q))
rectMultiple m l (u , v) ((a , ae) , (b , be)) (x , y) =
  (a * x + b * y) ,
  trans (cong (C.pair (u , v)) (rectSame l (x , y)))
    (trans (solve 6 (λ u v w h x y →
      u :* (w :* x) :+ v :* (h :* y) :=
      (u :* w) :* x :+ (v :* h) :* y)
      refl u v (width l) (height l) x y)
      (trans (cong₂ (λ s t → s * x + t * y) ae be)
        (solve 5 (λ m a b x y →
          (m :* a) :* x :+ (m :* b) :* y :=
          m :* (a :* x :+ b :* y)) refl m a b x y)))


rectNecessary : ∀ m l p →
  (∀ q → C.Divides m (C.pair p (P.rectangle l q))) →
  RowRectangle m l p
rectNecessary m l (u , v) all =
  (proj₁ first , trans (sym firstProbe) (proj₂ first)) ,
  (proj₁ second , trans (sym secondProbe) (proj₂ second))
  where
  first = all ((+ 1) , (+ 0))
  second = all ((+ 0) , (+ 1))
  firstProbe : C.pair (u , v) (P.rectangle l ((+ 1) , (+ 0))) ≡ u * width l
  firstProbe =
    trans (cong (C.pair (u , v)) (rectSame l ((+ 1) , (+ 0))))
      (solve 4 (λ u v w h → u :* (w :* con (+ 1)) :+
        v :* (h :* con (+ 0)) := u :* w) refl u v (width l) (height l))
  secondProbe : C.pair (u , v) (P.rectangle l ((+ 0) , (+ 1))) ≡ v * height l
  secondProbe =
    trans (cong (C.pair (u , v)) (rectSame l ((+ 0) , (+ 1))))
      (solve 4 (λ u v w h → u :* (w :* con (+ 0)) :+
        v :* (h :* con (+ 1)) := v :* h) refl u v (width l) (height l))

-- Both directions retain actual original R.power and its explicit
-- integral preimages; not an equal-cardinality argument.
toRectangle : ∀ m l p → C.RowConductor m (P.depth l) p → RowRectangle m l p
toRectangle m l p old = rectNecessary m l p multiple
  where
  multiple : ∀ q → C.Divides m (C.pair p (P.rectangle l q))
  multiple q with C.rowMultiple m (P.depth l) p old (P.backward l q)
  ... | a , eq = a , trans (sym (cong (C.pair p) (P.reverse l q))) eq

fromRectangle : ∀ m l p → RowRectangle m l p → C.RowConductor m (P.depth l) p
fromRectangle m l p condition = C.rowNecessary m (P.depth l) p multiple
  where
  multiple : ∀ q → C.Divides m (C.pair p (R.power (P.depth l) q))
  multiple q with rectMultiple m l p condition (P.forward l q)
  ... | a , eq = a , trans (cong (C.pair p) (P.factor l q)) eq

-- The common denominator is height(l). The even lattice admits
-- all rows. The odd lattice admits precisely rows (3a,b).
predSize : Nat → Nat
predSize zero = zero
predSize (suc j) = N._+_ 2 (N._*_ 3 (predSize j))

positivePow : ∀ j → P.pow3 j ≡ K.positive (predSize j)
positivePow zero = refl
positivePow (suc j) rewrite positivePow j |
  NP.*-suc 3 (predSize j) = refl

cancelPow : ∀ j x y → x * P.pow3 j ≡ y * P.pow3 j → x ≡ y
cancelPow j x y eq = K.cancelPositive (predSize j) x y
  (trans (cong (λ s → x * s) (sym (positivePow j)))
    (trans eq (cong (λ s → y * s) (positivePow j))))

selfMultiple : ∀ a s → C.Divides s (a * s)
selfMultiple a s = a , solve 2 (λ a s → a :* s := s :* a) refl a s

evenAll : ∀ j (p : R.Pair) → C.RowConductor (P.pow3 j) (P.depth (P.even j)) p
evenAll j (a , b) = fromRectangle (P.pow3 j) (P.even j) (a , b)
  (selfMultiple a (P.pow3 j) , selfMultiple b (P.pow3 j))

oddNecessary : ∀ j a b → C.RowConductor (P.pow3 (suc j)) (P.depth (P.odd j)) (a , b) →
  C.Divides P.three a
oddNecessary j a b old with proj₁ (toRectangle (P.pow3 (suc j)) (P.odd j) (a , b) old)
... | k , eq = k , cancelPow j a (P.three * k)
  (trans eq (solve 2 (λ s k → (con P.three :* s) :* k :=
    (con P.three :* k) :* s) refl (P.pow3 j) k))

oddSufficient : ∀ j a b → C.Divides P.three a →
  C.RowConductor (P.pow3 (suc j)) (P.depth (P.odd j)) (a , b)
oddSufficient j a b (k , eq) = fromRectangle (P.pow3 (suc j)) (P.odd j) (a , b)
  ((k , trans (cong (λ x → x * P.pow3 j) eq)
    (solve 2 (λ k s → (con P.three :* k) :* s :=
      (con P.three :* s) :* k) refl k (P.pow3 j))) ,
    selfMultiple b (P.pow3 (suc j)))

Normalized : P.Level → R.Pair → R.Pair
Normalized (P.even j) (a , b) = a , b
Normalized (P.odd j) (a , b) = P.three * a , b

normalizedRow : ∀ l p → C.RowConductor (height l) (P.depth l) (Normalized l p)
normalizedRow (P.even j) p = evenAll j p
normalizedRow (P.odd j) (a , b) = oddSufficient j (P.three * a) b (a , refl)

-- Four independent coordinate pairs, using the EXISTING conductor.
normalizedConductor : ∀ l p →
  C.Conductor (height l) (P.depth l) (H.map4 (Normalized l) p)
normalizedConductor l (H.four a b c d) =
  normalizedRow l a , (normalizedRow l b , (normalizedRow l c , normalizedRow l d))

normalizedPhaseFactors : ∀ l p x y → H.digits4 (P.depth l) x ≡ H.digits4 (P.depth l) y →
  Σ ℤ (λ k → C.phase (H.map4 (Normalized l) p) y ≡
    C.phase (H.map4 (Normalized l) p) x + height l * k)
normalizedPhaseFactors l p x y eq = C.phaseFactors (height l) (P.depth l)
  (H.map4 (Normalized l) p) (normalizedConductor l p) x y eq

-- Every admitted common-modulus covector has an actual rectangular
-- label, including the odd-depth horizontal divisibility constraint.
reopenRow : ∀ l p → C.RowConductor (height l) (P.depth l) p →
  Σ R.Pair (λ q → Normalized l q ≡ p)
reopenRow (P.even j) p condition = p , refl
reopenRow (P.odd j) (a , b) condition with oddNecessary j a b condition
... | k , eq = (k , b) , cong (λ x → x , b) (sym eq)

reopenRows : ∀ l p → C.Conductor (height l) (P.depth l) p →
  Σ (H.Four R.Pair) (λ q → H.map4 (Normalized l) q ≡ p)
reopenRows l (H.four a b c d) (ca , (cb , (cc , cd)))
  with reopenRow l a ca | reopenRow l b cb | reopenRow l c cc | reopenRow l d cd
... | i , ei | j , ej | k , ek | m , em = H.four i j k m ,
  trans (cong₂ (λ x y → H.four x y (Normalized l k) (Normalized l m)) ei ej)
    (cong₂ (λ x y → H.four a b x y) ek em)

-- The normalized character is now read as an actual original E8
-- metric covector, not an unrelated index-space phase.
metricLabel : P.Level → H.Four R.Pair → H.Lattice
metricLabel l p = D.labelLattice (H.map4 (Normalized l) p)

metricLabelPhase : ∀ l p x →
  D.metric (metricLabel l p) x ≡ C.phase (H.map4 (Normalized l) p) x
metricLabelPhase l p x =
  trans (sym (D.metricPhase (metricLabel l p) x))
    (cong (λ q → C.phase q x) (D.labelsRight (H.map4 (Normalized l) p)))

metricLabelFactors : ∀ l p x y → H.digits4 (P.depth l) x ≡ H.digits4 (P.depth l) y →
  Σ ℤ (λ k → D.metric (metricLabel l p) y ≡
    D.metric (metricLabel l p) x + height l * k)
metricLabelFactors l p x y eq with normalizedPhaseFactors l p x y eq
... | k , proof = k , trans (metricLabelPhase l p y)
  (trans proof (cong (λ z → z + height l * k) (sym (metricLabelPhase l p x))))
