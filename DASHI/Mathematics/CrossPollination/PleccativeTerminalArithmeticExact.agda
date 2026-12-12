module DASHI.Mathematics.CrossPollination.PleccativeTerminalArithmeticExact where

-- JMD/DASHI. Direct consumer of the original rational Eisenstein and
-- Basrak/PolySign owners. Washington/Lang classical norm and inversion.
-- No new arithmetic carrier, postulates, or kernel-acceptance claim.
open import DASHI.Core.Prelude using (_≡_; refl; cong; cong₂; sym; trans; subst; ⊥; inj₁; inj₂; _×_; _,_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; -_; _≤_; 1/_; NonZero)
open import Data.Integer using (+_)
open import Data.Rational.Base using (_/_)
open import Data.Rational.Properties using (_≤?_)
open import Relation.Nullary.Decidable using (toWitness)
import Data.Rational.Properties as P
import Data.Rational.Tactic.RingSolver as Q
import DASHI.Codec.TriadicMaskSignFactorization as T
import DASHI.Biology.EisensteinNineRingInterferenceExact as E
import DASHI.Mathematics.CrossPollination.DirectionalMultisignResidualExact as D
import DASHI.Mathematics.CrossPollination.BasrakPolySignThreeExact as B
import DASHI.Moonshine.C3CyclotomicAmplitudeAlgebraExact as C
import DASHI.Moonshine.Monster3BCyclotomicNormSeparationExact as S
import DASHI.Moonshine.Monster3BCyclotomicNonzeroInverseExact as I
import DASHI.Physics.Closure.NSTriadKNRationalOrderedFiniteL2 as L2

toC : E.Eisenstein → C.Cyclotomic3
toC (E.eisenstein a b) = C.cyclotomic3 a b

fromC : C.Cyclotomic3 → E.Eisenstein
fromC (C.cyclotomic3 a b) = E.eisenstein a b

fromTo : ∀ x → fromC (toC x) ≡ x
fromTo (E.eisenstein a b) = refl

normParity : ∀ x → C.norm (toC x) ≡ E.norm x
normParity (E.eisenstein a b) = refl

productParity : ∀ x y → fromC (C.multiply x y) ≡ E.multiply (fromC x) (fromC y)
productParity (C.cyclotomic3 a b) (C.cyclotomic3 c d) = refl

normMultiplicativeCoeffs : ∀ (a b c d : ℚ) →
  E.norm (E.multiply (E.eisenstein a b) (E.eisenstein c d)) ≡
  E.norm (E.eisenstein a b) * E.norm (E.eisenstein c d)
normMultiplicativeCoeffs = Q.solve-∀

normMultiplicative : ∀ x y → E.norm (E.multiply x y) ≡ E.norm x * E.norm y
normMultiplicative (E.eisenstein a b) (E.eisenstein c d) = normMultiplicativeCoeffs a b c d

normZeroImpliesZero : ∀ x → E.norm x ≡ 0ℚ → x ≡ D.zero
normZeroImpliesZero x eq =
  trans (sym (fromTo x))
    (cong fromC (S.normZeroImpliesZero (toC x) (trans (normParity x) eq)))

nonzeroToC : ∀ x → (x ≡ D.zero → ⊥) → toC x ≡ C.zero → ⊥
nonzeroToC x nz eq = nz (trans (sym (fromTo x)) (cong fromC eq))

inverseWitness : ∀ x → (x ≡ D.zero → ⊥) → I.NonzeroCyclotomicAmplitude
inverseWitness x nz = S.nonzeroAmplitudeFromValue (toC x) (nonzeroToC x nz)

inverse : ∀ x → (x ≡ D.zero → ⊥) → E.Eisenstein
inverse x nz = fromC (I.inverse (inverseWitness x nz))

rightInverse : ∀ x nz → E.multiply x (inverse x nz) ≡ E.one
rightInverse x nz =
  trans (cong (λ t → E.multiply t (inverse x nz)) (sym (fromTo x)))
    (trans (sym (productParity (toC x) (I.inverse (inverseWitness x nz))))
      (cong fromC (I.rightInverse (inverseWitness x nz))))

mulCommR : ∀ (a b c d : ℚ) →
  E.realCoordinate (E.multiply (E.eisenstein a b) (E.eisenstein c d)) ≡
  E.realCoordinate (E.multiply (E.eisenstein c d) (E.eisenstein a b))
mulCommR = Q.solve-∀

mulCommW : ∀ (a b c d : ℚ) →
  E.omegaCoordinate (E.multiply (E.eisenstein a b) (E.eisenstein c d)) ≡
  E.omegaCoordinate (E.multiply (E.eisenstein c d) (E.eisenstein a b))
mulCommW = Q.solve-∀

mulComm : ∀ x y → E.multiply x y ≡ E.multiply y x
mulComm (E.eisenstein a b) (E.eisenstein c d) = D.ext (mulCommR a b c d) (mulCommW a b c d)

leftInverse : ∀ x nz → E.multiply (inverse x nz) x ≡ E.one
leftInverse x nz = trans (mulComm (inverse x nz) x) (rightInverse x nz)

divide : (x y : E.Eisenstein) → (y ≡ D.zero → ⊥) → E.Eisenstein
divide x y nz = E.multiply x (inverse y nz)

-- Context separation on the actual observer, not an assumed faithful map.
subSelf : ∀ x → D.sub x x ≡ D.zero
subSelf (E.eisenstein a b) = D.ext (B.minusSelf a) (B.minusSelf b)

antiDiff : ∀ (a c : ℚ) → (- (a - c)) ≡ c - a
antiDiff = Q.solve-∀

antiSub : ∀ x y → B.anti (D.sub x y) ≡ D.sub y x
antiSub (E.eisenstein a b) (E.eisenstein c d) = D.ext (antiDiff a c) (antiDiff b d)

subZeroImpliesEqual : ∀ x y → D.sub x y ≡ D.zero → x ≡ y
subZeroImpliesEqual x (E.eisenstein c d) eq =
  trans (sym (D.reopenSub x (E.eisenstein c d)))
    (trans (cong (E.add (E.eisenstein c d)) eq)
      (D.ext (P.+-identityʳ c) (P.+-identityʳ d)))

contextComplete : ∀ x y →
  (∀ t → D.coarse (D.sub x t) ≡ D.coarse (D.sub y t)) → x ≡ y
contextComplete x y same = subZeroImpliesEqual x y
  (trans (sym (B.antipodalExact (D.sub x y)))
    (cong₂ D.sub
      (trans (same y) (cong D.coarse (subSelf y)))
      (trans (cong D.coarse (antiSub x y))
        (trans (sym (same x)) (cong D.coarse (subSelf x))))))

-- The six possible ordered pairs of distinct ray labels. Zero magnitude
-- labels are immaterial because all zero rays coincide.
data GapImage : E.Eisenstein → E.Eisenstein → Set where
  gapAB0 : ∀ p q → 0ℚ ≤ p → 0ℚ ≤ q → GapImage (D.rayOmegaSquared p) (D.rayOne q)
  gapBA0 : ∀ p q → 0ℚ ≤ p → 0ℚ ≤ q → GapImage (D.rayOmegaSquared p) (D.rayOmega q)
  gapA0B : ∀ p q → 0ℚ ≤ p → 0ℚ ≤ q → GapImage (D.rayOmega p) (D.rayOne q)
  gapB0A : ∀ p q → 0ℚ ≤ p → 0ℚ ≤ q → GapImage (D.rayOne p) (D.rayOmega q)
  gap0AB : ∀ p q → 0ℚ ≤ p → 0ℚ ≤ q → GapImage (D.rayOmega p) (D.rayOmegaSquared q)
  gap0BA : ∀ p q → 0ℚ ≤ p → 0ℚ ≤ q → GapImage (D.rayOne p) (D.rayOmegaSquared q)

-- Forward image: reuse the six ordered chamber lemmas of the actual C.
imageAB0 : ∀ a b → a ≤ b → b ≤ 0ℚ →
  GapImage (D.coarse (E.eisenstein a b)) (D.coarse (B.anti (E.eisenstein a b)))
imageAB0 a b ab bz =
  subst (λ u → GapImage u (D.coarse (B.anti (E.eisenstein a b)))) (sym (B.coarseAB0 a b ab bz))
    (subst (GapImage (D.rayOmegaSquared (0ℚ - b))) (sym (B.coarse0BA (- a) (- b) (B.negLE bz) (B.negLE ab)))
      (gapAB0 (0ℚ - b) ((- a) - (- b)) (B.minusNonneg bz) (B.minusNonneg (B.negLE ab))))

imageBA0 : ∀ a b → b ≤ a → a ≤ 0ℚ →
  GapImage (D.coarse (E.eisenstein a b)) (D.coarse (B.anti (E.eisenstein a b)))
imageBA0 a b ba az =
  subst (λ u → GapImage u (D.coarse (B.anti (E.eisenstein a b)))) (sym (B.coarseBA0 a b ba az))
    (subst (GapImage (D.rayOmegaSquared (0ℚ - a))) (sym (B.coarse0AB (- a) (- b) (B.negLE az) (B.negLE ba)))
      (gapBA0 (0ℚ - a) ((- b) - (- a)) (B.minusNonneg az) (B.minusNonneg (B.negLE ba))))

imageA0B : ∀ a b → a ≤ 0ℚ → 0ℚ ≤ b →
  GapImage (D.coarse (E.eisenstein a b)) (D.coarse (B.anti (E.eisenstein a b)))
imageA0B a b az zb =
  subst (λ u → GapImage u (D.coarse (B.anti (E.eisenstein a b)))) (sym (B.coarseA0B a b az zb))
    (subst (GapImage (D.rayOmega (b))) (sym (B.coarseB0A (- a) (- b) (B.negLE zb) (B.negLE az)))
      (gapA0B (b) (- a) (zb) (B.negLE az)))

imageB0A : ∀ a b → b ≤ 0ℚ → 0ℚ ≤ a →
  GapImage (D.coarse (E.eisenstein a b)) (D.coarse (B.anti (E.eisenstein a b)))
imageB0A a b bz za =
  subst (λ u → GapImage u (D.coarse (B.anti (E.eisenstein a b)))) (sym (B.coarseB0A a b bz za))
    (subst (GapImage (D.rayOne (a))) (sym (B.coarseA0B (- a) (- b) (B.negLE za) (B.negLE bz)))
      (gapB0A (a) (- b) (za) (B.negLE bz)))

image0AB : ∀ a b → 0ℚ ≤ a → a ≤ b →
  GapImage (D.coarse (E.eisenstein a b)) (D.coarse (B.anti (E.eisenstein a b)))
image0AB a b za ab =
  subst (λ u → GapImage u (D.coarse (B.anti (E.eisenstein a b)))) (sym (B.coarse0AB a b za ab))
    (subst (GapImage (D.rayOmega (b - a))) (sym (B.coarseBA0 (- a) (- b) (B.negLE ab) (B.negLE za)))
      (gap0AB (b - a) (0ℚ - (- a)) (B.minusNonneg ab) (B.minusNonneg (B.negLE za))))

image0BA : ∀ a b → 0ℚ ≤ b → b ≤ a →
  GapImage (D.coarse (E.eisenstein a b)) (D.coarse (B.anti (E.eisenstein a b)))
image0BA a b zb ba =
  subst (λ u → GapImage u (D.coarse (B.anti (E.eisenstein a b)))) (sym (B.coarse0BA a b zb ba))
    (subst (GapImage (D.rayOne (a - b))) (sym (B.coarseAB0 (- a) (- b) (B.negLE ba) (B.negLE zb)))
      (gap0BA (a - b) (0ℚ - (- b)) (B.minusNonneg ba) (B.minusNonneg (B.negLE zb))))

imageForward : ∀ x → GapImage (D.coarse x) (D.coarse (B.anti x))
imageForward (E.eisenstein a b)
  with P.≤-total a b | P.≤-total b 0ℚ | P.≤-total a 0ℚ
... | inj₁ ab | inj₁ bz | _ = imageAB0 a b ab bz
... | inj₁ ab | inj₂ zb | inj₁ az = imageA0B a b az zb
... | inj₁ ab | inj₂ zb | inj₂ za = image0AB a b za ab
... | inj₂ ba | _ | inj₁ az = imageBA0 a b ba az
... | inj₂ ba | inj₁ bz | inj₂ za = imageB0A a b bz za
... | inj₂ ba | inj₂ zb | inj₂ za = image0BA a b zb ba

-- Exact norm in each of the six antipodal chambers.
gapNormAB0 : ∀ (p q : ℚ) → E.norm (D.sub (D.rayOmegaSquared p) (D.rayOne q)) ≡ p * p + p * q + q * q
gapNormAB0 = Q.solve-∀
gapNormBA0 : ∀ (p q : ℚ) → E.norm (D.sub (D.rayOmegaSquared p) (D.rayOmega q)) ≡ p * p + p * q + q * q
gapNormBA0 = Q.solve-∀
gapNormA0B : ∀ (p q : ℚ) → E.norm (D.sub (D.rayOmega p) (D.rayOne q)) ≡ p * p + p * q + q * q
gapNormA0B = Q.solve-∀
gapNormB0A : ∀ (p q : ℚ) → E.norm (D.sub (D.rayOne p) (D.rayOmega q)) ≡ p * p + p * q + q * q
gapNormB0A = Q.solve-∀
gapNorm0AB : ∀ (p q : ℚ) → E.norm (D.sub (D.rayOmega p) (D.rayOmegaSquared q)) ≡ p * p + p * q + q * q
gapNorm0AB = Q.solve-∀
gapNorm0BA : ∀ (p q : ℚ) → E.norm (D.sub (D.rayOne p) (D.rayOmegaSquared q)) ≡ p * p + p * q + q * q
gapNorm0BA = Q.solve-∀

-- Reverse image: place +p at the upper label, -q at the lower label,
-- and 0 at the median label. The original chart proves each observation.
reverseAB0R : ∀ (p q : ℚ) → E.realCoordinate (B.chart (T.triple (- q) 0ℚ p)) ≡ E.realCoordinate (D.sub (D.rayOmegaSquared p) (D.rayOne q))
reverseAB0R = Q.solve-∀

reverseAB0W : ∀ (p q : ℚ) → E.omegaCoordinate (B.chart (T.triple (- q) 0ℚ p)) ≡ E.omegaCoordinate (D.sub (D.rayOmegaSquared p) (D.rayOne q))
reverseAB0W = Q.solve-∀

reverseAB0AntiR : ∀ (p q : ℚ) → E.realCoordinate (B.chart (T.triple q 0ℚ (- p))) ≡ E.realCoordinate (B.anti (D.sub (D.rayOmegaSquared p) (D.rayOne q)))
reverseAB0AntiR = Q.solve-∀

reverseAB0AntiW : ∀ (p q : ℚ) → E.omegaCoordinate (B.chart (T.triple q 0ℚ (- p))) ≡ E.omegaCoordinate (B.anti (D.sub (D.rayOmegaSquared p) (D.rayOne q)))
reverseAB0AntiW = Q.solve-∀

reverseAB0 : ∀ p q → 0ℚ ≤ p → 0ℚ ≤ q →
  (D.coarse (D.sub (D.rayOmegaSquared p) (D.rayOne q)) ≡ D.rayOmegaSquared p) ×
  (D.coarse (B.anti (D.sub (D.rayOmegaSquared p) (D.rayOne q))) ≡ D.rayOne q)
reverseAB0 p q pp qq =
  (trans (cong D.coarse (sym (D.ext (reverseAB0R p q) (reverseAB0W p q))))
    (trans (B.chartABC (- q) 0ℚ p (B.negLE qq) pp)
      (cong D.rayOmegaSquared (B.minusZero p)))) ,
  (trans (cong D.coarse (sym (D.ext (reverseAB0AntiR p q) (reverseAB0AntiW p q))))
    (trans (B.chartCBA q 0ℚ (- p) (B.negLE pp) qq)
      (cong D.rayOne (B.minusZero q))))

reverseBA0R : ∀ (p q : ℚ) → E.realCoordinate (B.chart (T.triple 0ℚ (- q) p)) ≡ E.realCoordinate (D.sub (D.rayOmegaSquared p) (D.rayOmega q))
reverseBA0R = Q.solve-∀

reverseBA0W : ∀ (p q : ℚ) → E.omegaCoordinate (B.chart (T.triple 0ℚ (- q) p)) ≡ E.omegaCoordinate (D.sub (D.rayOmegaSquared p) (D.rayOmega q))
reverseBA0W = Q.solve-∀

reverseBA0AntiR : ∀ (p q : ℚ) → E.realCoordinate (B.chart (T.triple 0ℚ q (- p))) ≡ E.realCoordinate (B.anti (D.sub (D.rayOmegaSquared p) (D.rayOmega q)))
reverseBA0AntiR = Q.solve-∀

reverseBA0AntiW : ∀ (p q : ℚ) → E.omegaCoordinate (B.chart (T.triple 0ℚ q (- p))) ≡ E.omegaCoordinate (B.anti (D.sub (D.rayOmegaSquared p) (D.rayOmega q)))
reverseBA0AntiW = Q.solve-∀

reverseBA0 : ∀ p q → 0ℚ ≤ p → 0ℚ ≤ q →
  (D.coarse (D.sub (D.rayOmegaSquared p) (D.rayOmega q)) ≡ D.rayOmegaSquared p) ×
  (D.coarse (B.anti (D.sub (D.rayOmegaSquared p) (D.rayOmega q))) ≡ D.rayOmega q)
reverseBA0 p q pp qq =
  (trans (cong D.coarse (sym (D.ext (reverseBA0R p q) (reverseBA0W p q))))
    (trans (B.chartBAC 0ℚ (- q) p (B.negLE qq) pp)
      (cong D.rayOmegaSquared (B.minusZero p)))) ,
  (trans (cong D.coarse (sym (D.ext (reverseBA0AntiR p q) (reverseBA0AntiW p q))))
    (trans (B.chartCAB 0ℚ q (- p) (B.negLE pp) qq)
      (cong D.rayOmega (B.minusZero q))))

reverseA0BR : ∀ (p q : ℚ) → E.realCoordinate (B.chart (T.triple (- q) p 0ℚ)) ≡ E.realCoordinate (D.sub (D.rayOmega p) (D.rayOne q))
reverseA0BR = Q.solve-∀

reverseA0BW : ∀ (p q : ℚ) → E.omegaCoordinate (B.chart (T.triple (- q) p 0ℚ)) ≡ E.omegaCoordinate (D.sub (D.rayOmega p) (D.rayOne q))
reverseA0BW = Q.solve-∀

reverseA0BAntiR : ∀ (p q : ℚ) → E.realCoordinate (B.chart (T.triple q (- p) 0ℚ)) ≡ E.realCoordinate (B.anti (D.sub (D.rayOmega p) (D.rayOne q)))
reverseA0BAntiR = Q.solve-∀

reverseA0BAntiW : ∀ (p q : ℚ) → E.omegaCoordinate (B.chart (T.triple q (- p) 0ℚ)) ≡ E.omegaCoordinate (B.anti (D.sub (D.rayOmega p) (D.rayOne q)))
reverseA0BAntiW = Q.solve-∀

reverseA0B : ∀ p q → 0ℚ ≤ p → 0ℚ ≤ q →
  (D.coarse (D.sub (D.rayOmega p) (D.rayOne q)) ≡ D.rayOmega p) ×
  (D.coarse (B.anti (D.sub (D.rayOmega p) (D.rayOne q))) ≡ D.rayOne q)
reverseA0B p q pp qq =
  (trans (cong D.coarse (sym (D.ext (reverseA0BR p q) (reverseA0BW p q))))
    (trans (B.chartACB (- q) p 0ℚ (B.negLE qq) pp)
      (cong D.rayOmega (B.minusZero p)))) ,
  (trans (cong D.coarse (sym (D.ext (reverseA0BAntiR p q) (reverseA0BAntiW p q))))
    (trans (B.chartBCA q (- p) 0ℚ (B.negLE pp) qq)
      (cong D.rayOne (B.minusZero q))))

reverseB0AR : ∀ (p q : ℚ) → E.realCoordinate (B.chart (T.triple p (- q) 0ℚ)) ≡ E.realCoordinate (D.sub (D.rayOne p) (D.rayOmega q))
reverseB0AR = Q.solve-∀

reverseB0AW : ∀ (p q : ℚ) → E.omegaCoordinate (B.chart (T.triple p (- q) 0ℚ)) ≡ E.omegaCoordinate (D.sub (D.rayOne p) (D.rayOmega q))
reverseB0AW = Q.solve-∀

reverseB0AAntiR : ∀ (p q : ℚ) → E.realCoordinate (B.chart (T.triple (- p) q 0ℚ)) ≡ E.realCoordinate (B.anti (D.sub (D.rayOne p) (D.rayOmega q)))
reverseB0AAntiR = Q.solve-∀

reverseB0AAntiW : ∀ (p q : ℚ) → E.omegaCoordinate (B.chart (T.triple (- p) q 0ℚ)) ≡ E.omegaCoordinate (B.anti (D.sub (D.rayOne p) (D.rayOmega q)))
reverseB0AAntiW = Q.solve-∀

reverseB0A : ∀ p q → 0ℚ ≤ p → 0ℚ ≤ q →
  (D.coarse (D.sub (D.rayOne p) (D.rayOmega q)) ≡ D.rayOne p) ×
  (D.coarse (B.anti (D.sub (D.rayOne p) (D.rayOmega q))) ≡ D.rayOmega q)
reverseB0A p q pp qq =
  (trans (cong D.coarse (sym (D.ext (reverseB0AR p q) (reverseB0AW p q))))
    (trans (B.chartBCA p (- q) 0ℚ (B.negLE qq) pp)
      (cong D.rayOne (B.minusZero p)))) ,
  (trans (cong D.coarse (sym (D.ext (reverseB0AAntiR p q) (reverseB0AAntiW p q))))
    (trans (B.chartACB (- p) q 0ℚ (B.negLE pp) qq)
      (cong D.rayOmega (B.minusZero q))))

reverse0ABR : ∀ (p q : ℚ) → E.realCoordinate (B.chart (T.triple 0ℚ p (- q))) ≡ E.realCoordinate (D.sub (D.rayOmega p) (D.rayOmegaSquared q))
reverse0ABR = Q.solve-∀

reverse0ABW : ∀ (p q : ℚ) → E.omegaCoordinate (B.chart (T.triple 0ℚ p (- q))) ≡ E.omegaCoordinate (D.sub (D.rayOmega p) (D.rayOmegaSquared q))
reverse0ABW = Q.solve-∀

reverse0ABAntiR : ∀ (p q : ℚ) → E.realCoordinate (B.chart (T.triple 0ℚ (- p) q)) ≡ E.realCoordinate (B.anti (D.sub (D.rayOmega p) (D.rayOmegaSquared q)))
reverse0ABAntiR = Q.solve-∀

reverse0ABAntiW : ∀ (p q : ℚ) → E.omegaCoordinate (B.chart (T.triple 0ℚ (- p) q)) ≡ E.omegaCoordinate (B.anti (D.sub (D.rayOmega p) (D.rayOmegaSquared q)))
reverse0ABAntiW = Q.solve-∀

reverse0AB : ∀ p q → 0ℚ ≤ p → 0ℚ ≤ q →
  (D.coarse (D.sub (D.rayOmega p) (D.rayOmegaSquared q)) ≡ D.rayOmega p) ×
  (D.coarse (B.anti (D.sub (D.rayOmega p) (D.rayOmegaSquared q))) ≡ D.rayOmegaSquared q)
reverse0AB p q pp qq =
  (trans (cong D.coarse (sym (D.ext (reverse0ABR p q) (reverse0ABW p q))))
    (trans (B.chartCAB 0ℚ p (- q) (B.negLE qq) pp)
      (cong D.rayOmega (B.minusZero p)))) ,
  (trans (cong D.coarse (sym (D.ext (reverse0ABAntiR p q) (reverse0ABAntiW p q))))
    (trans (B.chartBAC 0ℚ (- p) q (B.negLE pp) qq)
      (cong D.rayOmegaSquared (B.minusZero q))))

reverse0BAR : ∀ (p q : ℚ) → E.realCoordinate (B.chart (T.triple p 0ℚ (- q))) ≡ E.realCoordinate (D.sub (D.rayOne p) (D.rayOmegaSquared q))
reverse0BAR = Q.solve-∀

reverse0BAW : ∀ (p q : ℚ) → E.omegaCoordinate (B.chart (T.triple p 0ℚ (- q))) ≡ E.omegaCoordinate (D.sub (D.rayOne p) (D.rayOmegaSquared q))
reverse0BAW = Q.solve-∀

reverse0BAAntiR : ∀ (p q : ℚ) → E.realCoordinate (B.chart (T.triple (- p) 0ℚ q)) ≡ E.realCoordinate (B.anti (D.sub (D.rayOne p) (D.rayOmegaSquared q)))
reverse0BAAntiR = Q.solve-∀

reverse0BAAntiW : ∀ (p q : ℚ) → E.omegaCoordinate (B.chart (T.triple (- p) 0ℚ q)) ≡ E.omegaCoordinate (B.anti (D.sub (D.rayOne p) (D.rayOmegaSquared q)))
reverse0BAAntiW = Q.solve-∀

reverse0BA : ∀ p q → 0ℚ ≤ p → 0ℚ ≤ q →
  (D.coarse (D.sub (D.rayOne p) (D.rayOmegaSquared q)) ≡ D.rayOne p) ×
  (D.coarse (B.anti (D.sub (D.rayOne p) (D.rayOmegaSquared q))) ≡ D.rayOmegaSquared q)
reverse0BA p q pp qq =
  (trans (cong D.coarse (sym (D.ext (reverse0BAR p q) (reverse0BAW p q))))
    (trans (B.chartCBA p 0ℚ (- q) (B.negLE qq) pp)
      (cong D.rayOne (B.minusZero p)))) ,
  (trans (cong D.coarse (sym (D.ext (reverse0BAAntiR p q) (reverse0BAAntiW p q))))
    (trans (B.chartABC (- p) 0ℚ q (B.negLE pp) qq)
      (cong D.rayOmegaSquared (B.minusZero q))))

imageReverse : ∀ {u v} → GapImage u v →
  (D.coarse (D.sub u v) ≡ u) × (D.coarse (B.anti (D.sub u v)) ≡ v)
imageReverse (gapAB0 p q pp qq) = reverseAB0 p q pp qq
imageReverse (gapBA0 p q pp qq) = reverseBA0 p q pp qq
imageReverse (gapA0B p q pp qq) = reverseA0B p q pp qq
imageReverse (gapB0A p q pp qq) = reverseB0A p q pp qq
imageReverse (gap0AB p q pp qq) = reverse0AB p q pp qq
imageReverse (gap0BA p q pp qq) = reverse0BA p q pp qq

-- Positive definiteness is paid by the original separation proof and
-- an explicit nonnegative sum of squares, not by an extra premise.
half threeQuarters : ℚ
half = + 1 / 2
threeQuarters = + 3 / 4

threeQuartersNonnegative : 0ℚ ≤ threeQuarters
threeQuartersNonnegative = toWitness {a? = 0ℚ ≤? threeQuarters} _

normSquareIdentity : ∀ (a b : ℚ) →
  E.norm (E.eisenstein a b) ≡
  L2.square (a - half * b) + threeQuarters * L2.square b
normSquareIdentity = Q.solve-∀

normNonnegative : ∀ x → 0ℚ ≤ E.norm x
normNonnegative (E.eisenstein a b) =
  subst (0ℚ ≤_) (sym (normSquareIdentity a b))
    (L2.addNonnegative
      (L2.squareNonnegative (a - half * b))
      (P.*-nonNegative threeQuartersNonnegative (L2.squareNonnegative b)))
