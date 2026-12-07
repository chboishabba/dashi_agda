module DASHI.Analysis.BishopMachinOriginalPositiveCoefficientBoundExact where

-- Johl Brown / DASHI: positivity and all-cutoff domination of the
-- original finite Machin composition in its phase-stripped chart.
-- Every coefficient of EVERY finite inner/outer truncation lies
-- between zero and its exact stabilized Cayley coefficient.
-- This is a native algebra/order proof, not a sampled tail bound.

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Equality using (refl)
open import Data.Sum.Base using (inj₁; inj₂)
import Real as R
import RealProperties as RP
import DASHI.Analysis.BishopOriginalFiniteCauchyWeightedExact as S
import DASHI.Analysis.BishopOriginalFiniteDividedPowerChainExact as D
import DASHI.Analysis.BishopMachinOriginalPositiveCoefficientExact as M
import DASHI.Foundations.BishopMachinArctanConstructionExact as Atan
import DASHI.Foundations.BishopExponentialSeriesConvergenceExact as Exp
import DASHI.Foundations.BishopEvenOddFullSequenceConvergenceExact as P
import DASHI.Physics.YangMills.BalabanClayGate4BishopHalfRadiusRealEstimatesExact as E
open import Data.Rational.Unnormalised using (0ℚᵘ; 1ℚᵘ; _/_)
open import Data.Integer.Base using (+_)
import Data.Rational.Unnormalised.Properties

open S using (Series; conv; add; scale; nil; unit; _≤_; z≤; s≤)
open R using (0ℝ; 1ℝ; _*_; _≃_)
open RP using (≃-refl; ≃-symm; ≃-trans)

Positive : Series → Set
Positive a = ∀ j → R.NonNegative (a j)

Below : Series → Series → Set
Below a b = ∀ j → R._≤_ (a j) (b j)

zeroNN : R.NonNegative 0ℝ
zeroNN = RP.0≤x⇒nonNegx RP.≤-refl

oneNN : R.NonNegative 1ℝ
oneNN = RP.0≤x⇒nonNegx (RP.p≤q⇒p⋆≤q⋆ 0ℚᵘ 1ℚᵘ (Data.Rational.Unnormalised.Properties.nonNegative⁻¹ 1ℚᵘ))

twoNN : R.NonNegative M.two
twoNN = RP.0≤x⇒nonNegx (RP.p≤q⇒p⋆≤q⋆ 0ℚᵘ (+ 2 / 1) (Data.Rational.Unnormalised.Properties.nonNegative⁻¹ (+ 2 / 1)))

unitPositive : Positive unit
unitPositive zero = oneNN
unitPositive (suc n) = zeroNN

convPositive : ∀ a b → Positive a → Positive b → Positive (conv a b)
convPositive a b an bn zero = RP.nonNegx,y⇒nonNegx*y (an zero) (bn zero)
convPositive a b an bn (suc n) =
  RP.nonNegx,y⇒nonNegx+y
    (RP.nonNegx,y⇒nonNegx*y (an zero) (bn (suc n)))
    (convPositive (S.shift a) b (λ j → an (suc j)) bn n)

convMono : ∀ a b c d → Positive b → Positive c →
  Below a c → Below b d → Below (conv a b) (conv c d)
convMono a b c d bn cn ac bd zero =
  RP.≤-trans (RP.*-monoʳ-≤-nonNeg (ac zero) (bn zero))
    (RP.*-monoˡ-≤-nonNeg (bd zero) (cn zero))
convMono a b c d bn cn ac bd (suc n) =
  RP.+-mono-≤
    (RP.≤-trans (RP.*-monoʳ-≤-nonNeg (ac zero) (bn (suc n)))
      (RP.*-monoˡ-≤-nonNeg (bd (suc n)) (cn zero)))
    (convMono (S.shift a) b (S.shift c) d bn (λ j → cn (suc j)) (λ j → ac (suc j)) bd n)

inputPositive : Positive M.input
inputPositive n with P.parityCover n
... | P.even j = zeroNN
... | P.odd j = RP.nonNegx,y⇒nonNegx*y twoNN (Atan.embeddedInverseOddNonnegative j)

truncatePositive : ∀ a → Positive a → ∀ d → Positive (M.truncate a d)
truncatePositive a an zero zero = an zero
truncatePositive a an zero (suc j) = zeroNN
truncatePositive a an (suc d) zero = an zero
truncatePositive a an (suc d) (suc j) = truncatePositive (S.shift a) (λ k → an (suc k)) d j

truncateBelow : ∀ a → Positive a → ∀ d → Below (M.truncate a d) a
truncateBelow a an zero zero = RP.≤-refl
truncateBelow a an zero (suc j) = RP.nonNegx⇒0≤x (an (suc j))
truncateBelow a an (suc d) zero = RP.≤-refl
truncateBelow a an (suc d) (suc j) = truncateBelow (S.shift a) (λ k → an (suc k)) d j

powerPositive : ∀ a → Positive a → ∀ m → Positive (D.power a m)
powerPositive a an zero = unitPositive
powerPositive a an (suc m) = convPositive a (D.power a m) an (powerPositive a an m)

powerMono : ∀ a b → Positive a → Positive b → Below a b → ∀ m → Below (D.power a m) (D.power b m)
powerMono a b an bn ab zero j = RP.≤-refl
powerMono a b an bn ab (suc m) =
  convMono a (D.power a m) b (D.power b m) (powerPositive a an m) bn ab (powerMono a b an bn ab m)

dividedPositive : ∀ a → Positive a → ∀ m → Positive (D.divided a m)
dividedPositive a an m j =
  RP.nonNegx,y⇒nonNegx*y (Exp.embeddedInverseFactorialNonnegative m) (powerPositive a an m j)

dividedMono : ∀ a b → Positive a → Positive b → Below a b → ∀ m → Below (D.divided a m) (D.divided b m)
dividedMono a b an bn ab m j =
  RP.*-monoˡ-≤-nonNeg (powerMono a b an bn ab m j) (Exp.embeddedInverseFactorialNonnegative m)

outerPositive : ∀ a → Positive a → ∀ m → Positive (D.outer a m)
outerPositive a an zero = dividedPositive a an zero
outerPositive a an (suc m) j =
  RP.nonNegx,y⇒nonNegx+y (outerPositive a an m j) (dividedPositive a an (suc m) j)

outerMono : ∀ a b → Positive a → Positive b → Below a b → ∀ m → Below (D.outer a m) (D.outer b m)
outerMono a b an bn ab zero = dividedMono a b an bn ab zero
outerMono a b an bn ab (suc m) j =
  RP.+-mono-≤ (outerMono a b an bn ab m j) (dividedMono a b an bn ab (suc m) j)

outerStep : ∀ a → Positive a → ∀ m → Below (D.outer a m) (D.outer a (suc m))
outerStep a an m j =
  RP.≤-respˡ-≃ (RP.+-identityʳ (D.outer a m j))
    (RP.+-mono-≤ RP.≤-refl (RP.nonNegx⇒0≤x (dividedPositive a an (suc m) j)))

-- Either cutoff is sufficient: use a common upper cutoff m+j
-- with elementary structural witnesses. No order-decision axiom.
lePlusLeft : ∀ m j → m ≤ m + j
lePlusLeft zero j = z≤
lePlusLeft (suc m) j = s≤ (lePlusLeft m j)

lePlusRight : ∀ m j → j ≤ m + j
lePlusRight zero j = S.leRefl j
lePlusRight (suc m) j = S.leStep (lePlusRight m j)

outerCountMono : ∀ a → Positive a → ∀ m n → m ≤ n → Below (D.outer a m) (D.outer a n)
outerCountMono a an zero zero z≤ j = RP.≤-refl
outerCountMono a an (suc m) zero ()
outerCountMono a an m (suc n) le j with D.splitLe le
... | inj₁ refl = RP.≤-refl
... | inj₂ q = RP.≤-trans (outerCountMono a an m n q j) (outerStep a an n j)

allFiniteBelow : ∀ d m → Below (D.outer (M.truncate M.input d) m) M.canonical
allFiniteBelow d m j =
  RP.≤-trans
    (outerMono (M.truncate M.input d) M.input
      (truncatePositive M.input inputPositive d) inputPositive
      (truncateBelow M.input inputPositive d) m j)
    (RP.≤-trans
      (outerCountMono M.input inputPositive m (m + j) (lePlusLeft m j) j)
      (RP.≤-reflexive (M.allOuterCutoffs (m + j) j (lePlusRight m j))))

allFiniteNonnegative : ∀ d m → Positive (D.outer (M.truncate M.input d) m)
allFiniteNonnegative d m = outerPositive (M.truncate M.input d) (truncatePositive M.input inputPositive d) m

-- Exact per-degree finite comparison; this bound is valid beyond
-- both truncation cutoffs, where equality is no longer guaranteed.
coefficientAbsoluteBound : ∀ d m j →
  R._≤_ (R.∣ D.outer (M.truncate M.input d) m j ∣) (M.canonical j)
coefficientAbsoluteBound d m j =
  RP.≤-respˡ-≃
    (RP.≃-symm (RP.nonNegx⇒∣x∣≃x (allFiniteNonnegative d m j)))
    (allFiniteBelow d m j)
