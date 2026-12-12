module DASHI.Analysis.BishopMachinOriginalPositiveCoefficientExact where

-- Johl Brown / DASHI: remove i^degree from the ORIGINAL Machin
-- 2i*atan source. The unsigned coefficients are 2/(2j+1) at
-- odd degree, zero at even degree. Prove the literal finite
-- factorial composition has stabilized coefficients 1,2,2,...
-- via the actual divided-power chain rule, not a selected recurrence.
-- Classical Gaussian phase and formal series prior art.

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Data.Rational.Unnormalised using (0ℚᵘ; 1ℚᵘ)
open import Data.Integer.Base using (+_)
import Real as R
import RealProperties as RP
import DASHI.Analysis.BishopOriginalFiniteCauchyWeightedExact as S
import DASHI.Analysis.BishopOriginalFiniteDividedPowerChainExact as D
import DASHI.Foundations.BishopMachinArctanConstructionExact as Atan
import DASHI.Foundations.BishopEvenOddFullSequenceConvergenceExact as P
import DASHI.Physics.YangMills.BalabanClayGate4BishopHalfRadiusRealEstimatesExact as E
import DASHI.Analysis.BishopConcreteSineCosineFiniteTermDerivativeExact as Index
import DASHI.Foundations.BishopFiniteDegreeOneGeometricIdentityExact as N
import DASHI.Foundations.BishopNatRealReciprocalSquareBaselExact as Recip

open R using (_+_; _*_; _≃_; 0ℝ; 1ℝ)
open RP using (≃-refl; ≃-symm; ≃-trans; +-cong; *-cong)
open S using (Series; _≈_; conv; weight; _≤_; z≤; s≤)

two : R.ℝ
two = R._⋆ (+ 2 / 1)

input : Series
input d with P.parityCover d
... | P.even j = 0ℝ
... | P.odd j = two * R._⋆ (Atan.inverseOddRational j)

mask : Series
mask zero = 0ℝ
mask (suc zero) = two
mask (suc (suc n)) = mask n

maskEven : ∀ j → mask (E.evenExponent j) ≃ 0ℝ
maskEven zero = ≃-refl
maskEven (suc j) = maskEven j

maskOdd : ∀ j → mask (suc (E.evenExponent j)) ≃ two
maskOdd zero = ≃-refl
maskOdd (suc j) = maskOdd j

oddReciprocal : ∀ j → R._⋆ (Atan.inverseOddRational j) * N.natReal (suc (E.evenExponent j)) ≃ 1ℝ
oddReciprocal j rewrite Index.oddIsSuccessorEven j =
  Recip.embeddedReciprocalNatCancels (E.evenExponent j)

weightInput : weight input ≈ mask
weightInput d with P.parityCover d
... | P.even j = ≃-trans (RP.*-zeroʳ (N.natReal (E.evenExponent j))) (≃-symm (maskEven j))
... | P.odd j =
  let
    k = N.natReal (suc (E.evenExponent j))
    r = R._⋆ (Atan.inverseOddRational j)
    open RP.ℝ-Solver
  in
  ≃-trans (solve 3 (λ k t r → k ⊗ (t ⊗ r) ⊜ t ⊗ (r ⊗ k)) ≃-refl k two r)
    (≃-trans (*-cong ≃-refl (oddReciprocal j))
      (≃-trans (RP.*-identityʳ two) (≃-symm (maskOdd j))))

canonical : Series
canonical zero = 1ℝ
canonical (suc n) = two

inputZero : input zero ≃ 0ℝ
inputZero = ≃-refl

maskStep : ∀ n → conv mask canonical (suc (suc n)) ≃ two * two + conv mask canonical n
maskStep n =
  ≃-trans (+-cong (RP.*-zeroˡ two) ≃-refl)
    (≃-trans (RP.+-identityˡ (conv (S.shift mask) canonical (suc n)))
      (+-cong ≃-refl (S.convCong (λ _ → ≃-refl) D.pointRefl n)))

maskOne : conv mask canonical 1 ≃ two
maskOne = let open RP.ℝ-Solver in
  solve 0 (Κ 0ℚᵘ ⊗ Κ (+ 2 / 1) ⊕ Κ (+ 2 / 1) ⊗ Κ 1ℚᵘ ⊜ Κ (+ 2 / 1)) ≃-refl

weightCanonical : ∀ n → weight canonical n ≃ conv mask canonical n
weightCanonical zero =
  ≃-trans (S.weightZero canonical) (≃-symm (RP.*-zeroˡ 1ℝ))
weightCanonical (suc zero) =
  ≃-trans (RP.*-identityˡ two) (≃-symm maskOne)
weightCanonical (suc (suc zero)) =
  ≃-trans (let open RP.ℝ-Solver in
    solve 0 (Κ (+ 2 / 1) ⊗ Κ (+ 2 / 1) ⊜ Κ (+ 2 / 1) ⊗ Κ (+ 2 / 1) ⊕ Κ 0ℚᵘ ⊗ Κ 1ℚᵘ) ≃-refl)
    (≃-symm (maskStep zero))
weightCanonical (suc (suc (suc n))) =
  let
    k = N.natReal (suc n)
    open RP.ℝ-Solver
  in
  ≃-trans (*-cong
    (≃-trans (N.natRealSuccessor (suc (suc n))) (+-cong (N.natRealSuccessor (suc n)) ≃-refl)) ≃-refl)
    (≃-trans (solve 1 (λ k → ((k ⊕ Κ 1ℚᵘ) ⊕ Κ 1ℚᵘ) ⊗ Κ (+ 2 / 1)
      ⊜ Κ (+ 2 / 1) ⊗ Κ (+ 2 / 1) ⊕ k ⊗ Κ (+ 2 / 1)) ≃-refl k)
      (≃-trans (+-cong ≃-refl (weightCanonical (suc n))) (≃-symm (maskStep (suc n)))))

canonicalLaw : ∀ n → weight canonical (suc n) ≃ conv (weight input) canonical (suc n)
canonicalLaw n =
  ≃-trans (weightCanonical (suc n))
    (≃-symm (S.convCong weightInput D.pointRefl (suc n)))

-- Actual all-degree finite nested factorial composition, not the
-- previous formal Cayley recurrence assumed on a synthetic stream.
actualCoefficient : D.diagonal input ≈ canonical
actualCoefficient = D.diagonalUnique input inputZero canonical ≃-refl canonicalLaw

allOuterCutoffs : ∀ m j → j ≤ m → D.outer input m j ≃ canonical j
allOuterCutoffs m j le =
  ≃-trans (D.outerStable input inputZero m j le) (actualCoefficient j)

-- Truncating the inner stream through a given degree cannot affect
-- any finite product coefficient at or below that degree.
truncate : Series → Nat → Series
truncate a zero zero = a zero
truncate a zero (suc j) = 0ℝ
truncate a (suc d) zero = a zero
truncate a (suc d) (suc j) = truncate (S.shift a) d j

truncateLocal : ∀ a d j → j ≤ d → truncate a d j ≃ a j
truncateLocal a d zero z≤ = ≃-refl
truncateLocal a (suc d) (suc j) (s≤ le) = truncateLocal (S.shift a) d j le

powerLocal : ∀ a b d →
  (∀ j → j ≤ d → a j ≃ b j) →
  ∀ m j → j ≤ d → D.power a m j ≃ D.power b m j
powerLocal a b d eq zero j le = ≃-refl
powerLocal a b d eq (suc m) j le =
  S.convLocal a b (D.power a m) (D.power b m) j
    (λ k p → eq k (leTrans p le))
    (λ k p → powerLocal a b d eq m k (leTrans p le))
  where
  leTrans : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
  leTrans z≤ q = z≤
  leTrans (s≤ p) (s≤ q) = s≤ (leTrans p q)

outerLocal : ∀ a b d →
  (∀ j → j ≤ d → a j ≃ b j) →
  ∀ m j → j ≤ d → D.outer a m j ≃ D.outer b m j
outerLocal a b d eq zero j le = ≃-refl
outerLocal a b d eq (suc m) j le =
  +-cong (outerLocal a b d eq m j le) (*-cong ≃-refl (powerLocal a b d eq (suc m) j le))

-- Both literal finite cutoffs: inner degree d and outer order m.
-- No convergence or infinite rearrangement enters this theorem.
actualTruncatedCoefficient : ∀ d m j → j ≤ d → j ≤ m →
  D.outer (truncate input d) m j ≃ canonical j
actualTruncatedCoefficient d m j leD leM =
  ≃-trans (outerLocal (truncate input d) input d (truncateLocal input d) m j leD)
    (allOuterCutoffs m j leM)
