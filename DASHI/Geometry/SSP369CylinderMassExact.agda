module DASHI.Geometry.SSP369CylinderMassExact where

-- Cut72: native cylinder readout of the actual Cut71 operator.
-- The cylinder is a query (a fixed native prefix followed by free axes),
-- not another address carrier. Standard finite bilinear sums / Gram laws.
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_)
import Data.Rational.Properties as RP
open import Data.Rational.Solver using (module +-*-Solver)
open +-*-Solver using (solve; con; _:+_; _:*_; _:=_)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; trans; sym)
import DASHI.Foundations.RecursiveRadixHypervoxel as H
import DASHI.Geometry.SSP369Ultrametric as U
import DASHI.Geometry.SSP369CylinderPathChartExact as C
open import DASHI.Geometry.SSP369CylinderPathOperatorExact
open H using (Axis3; axis-low; axis-mid; axis-high; address-root; address-refine; block-cons; block-root)

data Cylinder : Nat → Set where
  leaf : ∀ {n} → Site n → Cylinder n
  free : ∀ {n} → Cylinder n → Cylinder (suc n)

-- The existing SSP369 address is the fixed prefix.
fromPrefix : ∀ {n} → U.Address n → Cylinder n
fromPrefix p = leaf (C.toRadix p)

cylinderSum : ∀ {n} → Cylinder n → Field n → ℚ
cylinderSum (leaf p) f = f p
cylinderSum (free c) f =
  cylinderSum c (λ p → axisSum (λ a → f (append p a)))

whole : (n : Nat) → Cylinder n
whole zero = leaf address-root
whole (suc n) = free (whole n)

wholeExact : ∀ {n} (f : Field n) → cylinderSum (whole n) f ≡ siteSum f
wholeExact {zero} f = refl
wholeExact {suc n} f =
  wholeExact (λ p → axisSum (λ a → f (append p a)))

cylCong : ∀ {n} (c : Cylinder n) (f g : Field n) →
  (∀ p → f p ≡ g p) → cylinderSum c f ≡ cylinderSum c g
cylCong (leaf p) f g h = h p
cylCong (free c) f g h =
  cylCong c _ _ (λ p → axisSumCong _ _ (λ a → h (append p a)))

cylAdd : ∀ {n} (c : Cylinder n) (f g : Field n) →
  cylinderSum c (λ p → f p + g p) ≡ cylinderSum c f + cylinderSum c g
cylAdd (leaf p) f g = refl
cylAdd (free c) f g =
  trans (cylCong c _ _ (λ p → axisSumAdd (λ a → f (append p a)) (λ a → g (append p a))))
    (cylAdd c (λ p → axisSum (λ a → f (append p a)))
              (λ p → axisSum (λ a → g (append p a))))

cylScale : ∀ {n} (c : Cylinder n) (f : Field n) k →
  cylinderSum c (λ p → f p * k) ≡ cylinderSum c f * k
cylScale (leaf p) f k = refl
cylScale (free c) f k =
  trans (cylCong c _ _ (λ p → axisSumScale (λ a → f (append p a)) k))
    (cylScale c (λ p → axisSum (λ a → f (append p a))) k)

cylAxisSwap : ∀ {n} (c : Cylinder n) (f : Site n → Axis3 → ℚ) →
  cylinderSum c (λ p → axisSum (f p)) ≡ axisSum (λ a → cylinderSum c (λ p → f p a))
cylAxisSwap c f =
  trans (cylAdd c (λ p → f p axis-low) (λ p → f p axis-mid + f p axis-high))
    (cong (cylinderSum c (λ p → f p axis-low) +_)
      (cylAdd c (λ p → f p axis-mid) (λ p → f p axis-high)))

cylSiteSwap : ∀ {n m} (c : Cylinder n) (f : Site n → Site m → ℚ) →
  cylinderSum c (λ p → siteSum (f p)) ≡ siteSum (λ e → cylinderSum c (λ p → f p e))
cylSiteSwap {m = zero} c f = refl
cylSiteSwap {m = suc m} c f =
  trans (cylSiteSwap {m = m} c (λ p e → axisSum (λ a → f p (append e a))))
    (siteSumCong _ _ (λ e → cylAxisSwap c (λ p a → f p (append e a))))

-- Split the FIRST free coordinate, retaining all later free axes.
-- No subtraction of large masses and no dependence on the field sign.
splitChild : ∀ {n} → Cylinder n → Axis3 → Cylinder n
splitChild (leaf p) a = leaf p
splitChild (free (leaf p)) a = leaf (append p a)
splitChild (free (free c)) a = free (splitChild (free c) a)

-- Only non-leaves have a child partition.
childPartition : ∀ {n} (c : Cylinder n) (f : Field (suc n)) →
  cylinderSum (free c) f ≡ axisSum (λ a → cylinderSum (splitChild (free c) a) f)
childPartition (leaf p) f = refl
childPartition (free c) f =
  childPartition c (λ p → axisSum (λ a → f (append p a)))

sq : ℚ → ℚ
sq x = x * x

mass : ∀ {n} → Cylinder n → Field n → ℚ
mass c f = cylinderSum c (λ p → sq (f p))

massPartition : ∀ {n} (c : Cylinder n) (f : Field (suc n)) →
  mass (free c) f ≡ axisSum (λ a → mass (splitChild (free c) a) f)
massPartition c f = childPartition c (λ p → sq (f p))

-- Every signed pair survives the bilinear expansion, even if two
-- distinct modes share the same shell value.
sumProduct : ∀ {n m} (f : Field n) (g : Field m) →
  siteSum f * siteSum g ≡ siteSum (λ e → siteSum (λ h → f e * g h))
sumProduct f g =
  trans (sym (siteSumScale f (siteSum g)))
    (siteSumCong _ _ (λ e → sym (siteSumScaleLeft g (f e))))

term : ∀ {n} → Nat → Field n → Site n → Field n
term t f e p = (mode e p * modeWeight e) * evolveSpectrum t (transform f) e

pairMass : ∀ {n} → Cylinder n → Nat → Field n → ℚ
pairMass c t f =
  siteSum (λ e → siteSum (λ h →
    cylinderSum c (λ p → term t f e p * term t f h p)))

spectralMassExact : ∀ {n} (c : Cylinder n) t (f : Field n) →
  mass c (scaledInverse (evolveSpectrum t (transform f))) ≡ pairMass c t f
spectralMassExact c t f =
  trans (cylCong c _ _ (λ p → sumProduct (λ e → term t f e p) (λ h → term t f h p)))
    (trans (cylSiteSwap c (λ p e → siteSum (λ h → term t f e p * term t f h p)))
      (siteSumCong _ _ (λ e → cylSiteSwap c (λ p h → term t f e p * term t f h p))))

squareScale : ∀ a b → sq (a * b) ≡ sq a * sq b
squareScale a b = solve 2 (λ a b → (a :* b) :* (a :* b) := (a :* a) :* (b :* b)) refl a b

-- This is the actual arbitrary-field native terminal cylinder identity.
-- The square of the common scale is 6^(2n).
terminalMassExact : ∀ {n} (c : Cylinder n) t (f : Field n) →
  pairMass c t f ≡ mass c (iterate t f) * sq (power six n)
terminalMassExact {n} c t f =
  trans (sym (spectralMassExact c t f))
    (trans (cylCong c _ _ (λ p →
      trans (cong sq (terminalExact t f p))
        (squareScale (iterate t f p) (power six n))))
      (cylScale c (λ p → sq (iterate t f p)) (sq (power six n))))

-- Native Cut67 local kernel: transformed factors u and v, same
-- eigenrows and weights as Cut71. Free coordinates use diagonal Gram.
localAmplitude : (Axis3 → ℚ) → Axis3 → Axis3 → ℚ
localAmplitude u x j = (axisWeight j * row j x) * u j

fixedKernel : (Axis3 → ℚ) → (Axis3 → ℚ) → Axis3 → Axis3 → Axis3 → ℚ
fixedKernel u v x j k = localAmplitude u x j * localAmplitude v x k

gram : Axis3 → Axis3 → ℚ
gram axis-low axis-low = six * axisWeight axis-low
gram axis-mid axis-mid = six * axisWeight axis-mid
gram axis-high axis-high = six * axisWeight axis-high
gram _ _ = 0ℚ

freeKernel : (Axis3 → ℚ) → (Axis3 → ℚ) → Axis3 → Axis3 → ℚ
freeKernel u v j k = gram j k * (u j * v k)

weightedGram : ∀ j k →
  axisSum (λ x → (axisWeight j * row j x) * (axisWeight k * row k x)) ≡ gram j k
weightedGram axis-low axis-low = refl
weightedGram axis-low axis-mid = refl
weightedGram axis-low axis-high = refl
weightedGram axis-mid axis-low = refl
weightedGram axis-mid axis-mid = refl
weightedGram axis-mid axis-high = refl
weightedGram axis-high axis-low = refl
weightedGram axis-high axis-mid = refl
weightedGram axis-high axis-high = refl

childKernelSum : ∀ u v j k →
  axisSum (λ x → fixedKernel u v x j k) ≡ freeKernel u v j k
childKernelSum u v j k =
  trans (axisSumCong _ _ (λ x →
    solve 4 (λ a b c d → (a :* b) :* (c :* d) := (a :* c) :* (b :* d))
      refl (axisWeight j * row j x) (u j) (axisWeight k * row k x) (v k)))
    (trans (axisSumScale (λ x → (axisWeight j * row j x) * (axisWeight k * row k x)) (u j * v k))
      (cong (_* (u j * v k)) (weightedGram j k)))

-- The native local backward shell readout uses the SAME eigenvalues.
-- Shell keys are rational here, equal to the integral spectral sums
-- of the reference. This is not a new physical coefficient authority.
ShellKernel : Set
ShellKernel = Axis3 → Axis3 → ℚ

Readout : Set
Readout = ℚ → ℚ → ℚ

pull : ShellKernel → Readout → Readout
pull K F s q = axisSum (λ j → axisSum (λ k →
  K j k * F (s + eigen j) (q + eigen k)))

terminalReadout : Nat → Readout
terminalReadout t s q = power (diff three s) t * power (diff three q) t
