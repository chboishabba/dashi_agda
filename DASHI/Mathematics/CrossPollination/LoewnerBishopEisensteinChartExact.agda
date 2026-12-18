module DASHI.Mathematics.CrossPollination.LoewnerBishopEisensteinChartExact where

-- JMD/DASHI. Classical Eisenstein basis, Murray/Bishop real carrier.
-- Reuse the actual constructed Nat square root, not a root axiom.
-- All equalities are semantic setoid equalities; source-written.

open import Data.Product using (_,_; proj₁; proj₂)
open import Data.Integer.Base using (+_)
open import Data.Rational.Unnormalised using (_/_)
import Real as R
import RealProperties as RP
import DASHI.Foundations.BishopNatSquareRootRegularFloorExact as Root
import DASHI.Foundations.BishopNatSquareRootSemanticSquareExact as Square
import DASHI.Analysis.BishopComplexSeriesConvergenceExact as C
import DASHI.Analysis.BishopComplexAlgebraExact as A
import DASHI.Mathematics.CrossPollination.LoewnerBishopDirectionalObserverExact as D

s : R.ℝ
s = Root.canonicalFloorSquareRootReal 3

sSquare : R._≃_ (R._*_ s s) (R._⋆ (+ 3 / 1))
sSquare = Square.canonicalFloorSquareRootSquaresToNat 3

half third twoThirds : R.ℝ
half = R._⋆ (+ 1 / 2)
third = R._⋆ (+ 1 / 3)
twoThirds = R._⋆ (+ 2 / 3)

-- a+b omega, omega=-1/2+i sqrt(3)/2.
toComplex : D.Coeff → C.BishopComplex
toComplex (a , b) = C.complex
  (R._-_ a (R._*_ half b))
  (R._*_ half (R._*_ s b))

fromComplex : C.BishopComplex → D.Coeff
fromComplex (C.complex x y) =
  R._+_ x (R._*_ third (R._*_ s y)) ,
  R._*_ twoThirds (R._*_ s y)

-- Normalize the squared root as one explicit rewrite, not a numerical value.
fromTo : ∀ x → D._≈_ (fromComplex (toComplex x)) x
fromTo (a , b) =
  RP.≃-trans
    (let open RP.ℝ-Solver in
     solve 3 (λ u v t →
       (u ⊖ (Κ (+ 1 / 2) ⊗ v)) ⊕
       (Κ (+ 1 / 3) ⊗ (t ⊗ (Κ (+ 1 / 2) ⊗ (t ⊗ v))))
       ⊜ u ⊕ ((Κ (+ 1 / 6) ⊗ v) ⊗ ((t ⊗ t) ⊖ Κ (+ 3 / 1))))
       RP.≃-refl a b s)
    (RP.≃-trans
      (RP.+-cong RP.≃-refl
        (RP.*-cong RP.≃-refl (RP.+-cong sSquare (RP.-‿cong RP.≃-refl))))
      (let open RP.ℝ-Solver in
       solve 2 (λ u v → u ⊕ ((Κ (+ 1 / 6) ⊗ v) ⊗
         (Κ (+ 3 / 1) ⊖ Κ (+ 3 / 1))) ⊜ u)
         RP.≃-refl a b))
  ,
  RP.≃-trans
    (let open RP.ℝ-Solver in
     solve 2 (λ v t → Κ (+ 2 / 3) ⊗ (t ⊗
       (Κ (+ 1 / 2) ⊗ (t ⊗ v))) ⊜
       (Κ (+ 1 / 3) ⊗ v) ⊗ (t ⊗ t))
       RP.≃-refl b s)
    (RP.≃-trans (RP.*-cong RP.≃-refl sSquare)
      (let open RP.ℝ-Solver in
       solve 1 (λ v → (Κ (+ 1 / 3) ⊗ v) ⊗ Κ (+ 3 / 1) ⊜ v)
         RP.≃-refl b))

toFrom : ∀ z → C._≈C_ (toComplex (fromComplex z)) z
toFrom (C.complex x y) =
  (let open RP.ℝ-Solver in
   solve 3 (λ u v t →
     (u ⊕ (Κ (+ 1 / 3) ⊗ (t ⊗ v))) ⊖
     (Κ (+ 1 / 2) ⊗ (Κ (+ 2 / 3) ⊗ (t ⊗ v))) ⊜ u)
     RP.≃-refl x y s)
  ,
  RP.≃-trans
    (let open RP.ℝ-Solver in
     solve 2 (λ v t → Κ (+ 1 / 2) ⊗
       (t ⊗ (Κ (+ 2 / 3) ⊗ (t ⊗ v))) ⊜
       (Κ (+ 1 / 3) ⊗ v) ⊗ (t ⊗ t))
       RP.≃-refl y s)
    (RP.≃-trans (RP.*-cong RP.≃-refl sSquare)
      (let open RP.ℝ-Solver in
       solve 1 (λ v → (Κ (+ 1 / 3) ⊗ v) ⊗ Κ (+ 3 / 1) ⊜ v)
         RP.≃-refl y))

toCong : ∀ {x y} → D._≈_ x y → C._≈C_ (toComplex x) (toComplex y)
toCong (a , b) =
  RP.+-cong a (RP.-‿cong (RP.*-cong RP.≃-refl b)) ,
  RP.*-cong RP.≃-refl (RP.*-cong RP.≃-refl b)

fromCong : ∀ {x y} → C._≈C_ x y → D._≈_ (fromComplex x) (fromComplex y)
fromCong (a , b) =
  RP.+-cong a (RP.*-cong RP.≃-refl (RP.*-cong RP.≃-refl b)) ,
  RP.*-cong RP.≃-refl (RP.*-cong RP.≃-refl b)

physicalObserve : C.BishopComplex → D.Coeff
physicalObserve z = D.observe (fromComplex z)

physicalObserveCong : ∀ {x y} → C._≈C_ x y →
  D._≈_ (physicalObserve x) (physicalObserve y)
physicalObserveCong eq = D.observeCong (fromCong eq)

physicalDecode : D.Coeff → D.Coeff → C.BishopComplex
physicalDecode u v = toComplex (D.sub u v)

-- Opposition in the actual inverse coefficient chart, exactly.
physicalAntipodalReadback : ∀ z →
  C._≈C_
    (physicalDecode (physicalObserve z) (D.observe (D.anti (fromComplex z))))
    z
physicalAntipodalReadback z =
  let eq = toCong (D.antipodalExact (fromComplex z))
      end = toFrom z
  in RP.≃-trans (proj₁ eq) (proj₁ end) ,
     RP.≃-trans (proj₂ eq) (proj₂ end)
