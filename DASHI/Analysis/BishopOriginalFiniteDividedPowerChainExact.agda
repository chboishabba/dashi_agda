module DASHI.Analysis.BishopOriginalFiniteDividedPowerChainExact where

-- Johl Brown / DASHI: finite exponential chain-rule proof, using
-- actual original Bishop factorial weights and all-degree Cauchy.
-- Classical formal power series prior art. No limit or analytic axiom.

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Relation.Binary.PropositionalEquality using (subst)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Rational.Unnormalised using (0ℚᵘ; 1ℚᵘ)
import Real as R
import RealProperties as RP
import DASHI.Analysis.BishopOriginalFiniteCauchyWeightedExact as S
import DASHI.Foundations.BishopFiniteDegreeOneGeometricIdentityExact as N
import DASHI.Foundations.BishopExponentialSeriesConvergenceExact as Exp
import DASHI.Analysis.BishopInverseFactorialDerivativeCoefficientExact as Factor
import DASHI.Analysis.BishopNaturalScaleEmbeddingBridgeExact as NatScale
import DASHI.Moonshine.AbelBishopFactorialComplexExpDiskExact as OriginalFactor
import DASHI.Foundations.BishopNatRealReciprocalSquareBaselExact as Recip

open R using (_+_; _*_; _≃_; 0ℝ; 1ℝ)
open RP using (≃-refl; ≃-symm; ≃-trans; +-cong; *-cong)
open S using (Series; _≈_; conv; add; scale; weight; nil; unit; _≤_; z≤; s≤)

pointRefl : ∀ {a : Series} → a ≈ a
pointRefl n = ≃-refl

power : Series → Nat → Series
power a zero = unit
power a (suc m) = conv a (power a m)

powerSupport : ∀ a → a zero ≃ 0ℝ → ∀ m → S.BelowZero m (power a m)
powerSupport a a0 zero j ()
powerSupport a a0 (suc m) = S.convRaise a (power a m) m a0 (powerSupport a a0 m)

-- swap the two left factors, using the actual finite associativity
-- and commutativity bodies (not a new algebra record).
swapFactors : ∀ a b c → conv a (conv b c) ≈ conv b (conv a c)
swapFactors a b c n =
  ≃-trans (≃-symm (S.convAssoc a b c n))
    (≃-trans (S.convCong (S.convComm a b) pointRefl n) (S.convAssoc b a c n))

-- Euler weight of an actual m+1-fold convolution power.
powerWeight : ∀ a m → weight (power a (suc m)) ≈
  scale (N.natReal (suc m)) (conv (weight a) (power a m))
powerWeight a zero n =
  ≃-trans (S.weightConv a unit n)
    (≃-trans (+-cong ≃-refl (≃-trans (S.convCong pointRefl S.weightUnit n) (S.convZeroR a n)))
      (≃-trans (RP.+-identityʳ (conv (weight a) unit n))
        (≃-symm (RP.*-identityˡ (conv (weight a) unit n)))))
powerWeight a (suc m) n =
  let
    k = N.natReal (suc m)
    q = conv (weight a) (power a (suc m)) n
    open RP.ℝ-Solver
  in
  ≃-trans (S.weightConv a (power a (suc m)) n)
    (≃-trans (+-cong ≃-refl (S.convCong pointRefl (powerWeight a m) n))
      (≃-trans (+-cong ≃-refl (S.convScaleR k a (conv (weight a) (power a m)) n))
        (≃-trans (+-cong ≃-refl (*-cong ≃-refl (swapFactors a (weight a) (power a m) n)))
          (≃-trans (solve 2 (λ q k → q ⊕ k ⊗ q ⊜ (k ⊕ Κ 1ℚᵘ) ⊗ q) ≃-refl q k)
            (*-cong (≃-symm (N.natRealSuccessor (suc m))) ≃-refl)))))

factorial : Nat → R.ℝ
factorial m = Exp.embed (Exp.inverseFactorial m)

divided : Series → Nat → Series
divided a m = scale (factorial m) (power a m)

factorialWeight : ∀ m → factorial (suc m) * N.natReal (suc m) ≃ factorial m
factorialWeight m =
  ≃-trans (RP.*-comm (factorial (suc m)) (N.natReal (suc m)))
    (≃-trans (≃-symm (NatScale.recursiveScaleIsEmbeddedNaturalMultiply (suc m) (factorial (suc m))))
      (Factor.scaledInverseFactorialSuccessor m))

-- m+1 divided power derivative equals one actual m-th divided power
-- times the weighted original input. This is the finite chain rule.
dividedWeight : ∀ a m → weight (divided a (suc m)) ≈ conv (weight a) (divided a m)
dividedWeight a m n =
  ≃-trans (S.weightScale (factorial (suc m)) (power a (suc m)) n)
    (≃-trans (*-cong ≃-refl (powerWeight a m n))
      (≃-trans (S.scaleScale (factorial (suc m)) (N.natReal (suc m)) (conv (weight a) (power a m)) n)
        (≃-trans (*-cong (factorialWeight m) ≃-refl)
          (≃-symm (S.convScaleR (factorial m) (weight a) (power a m) n)))))

dividedZero : ∀ a → divided a zero ≈ unit
dividedZero a n =
  ≃-trans (S.scaleCong OriginalFactor.factorialCoefficientZeroIsOne pointRefl n)
    (S.scaleOne unit n)

dividedWeightZero : ∀ a → weight (divided a zero) ≈ nil
dividedWeightZero a n =
  ≃-trans (*-cong ≃-refl (dividedZero a n)) (S.weightUnit n)

dividedSupport : ∀ a → a zero ≃ 0ℝ → ∀ m → S.BelowZero m (divided a m)
dividedSupport a a0 m j lt =
  ≃-trans (*-cong ≃-refl (powerSupport a a0 m j lt)) (RP.*-zeroʳ (factorial m))

-- Literal outer factorial sum through m, including order zero.
outer : Series → Nat → Series
outer a zero = divided a zero
outer a (suc m) = add (outer a m) (divided a (suc m))

-- Exact all-degree finite outer chain rule, with its correct boundary:
-- W E_{m+1} = (W a) * E_m. No dropped outer boundary term.
outerWeight : ∀ a m → weight (outer a (suc m)) ≈ conv (weight a) (outer a m)
outerWeight a zero n =
  ≃-trans (S.weightAdd (outer a zero) (divided a 1) n)
    (≃-trans (+-cong (dividedWeightZero a n) (dividedWeight a zero n))
      (RP.+-identityˡ (conv (weight a) (divided a zero) n)))
outerWeight a (suc m) n =
  ≃-trans (S.weightAdd (outer a (suc m)) (divided a (suc (suc m))) n)
    (≃-trans (+-cong (outerWeight a m n) (dividedWeight a (suc m) n))
      (≃-symm (S.convAddR (weight a) (outer a m) (divided a (suc m)) n)))

-- Stabilization at each requested degree for all outer cutoffs >= it.
outerStepStable : ∀ a → a zero ≃ 0ℝ → ∀ m j → j ≤ m →
  outer a (suc m) j ≃ outer a m j
outerStepStable a a0 m j le =
  ≃-trans (+-cong ≃-refl (dividedSupport a a0 (suc m) j (s≤ le)))
    (RP.+-identityʳ (outer a m j))

splitLe : ∀ {j m} → j ≤ suc m → (j ≡ suc m) ⊎ (j ≤ m)
splitLe z≤ = inj₂ z≤
splitLe {suc j} {zero} (s≤ z≤) = inj₁ refl
splitLe {suc j} {suc m} (s≤ p) with splitLe p
... | inj₁ refl = inj₁ refl
... | inj₂ q = inj₂ (s≤ q)

outerStable : ∀ a → a zero ≃ 0ℝ → ∀ m j → j ≤ m →
  outer a m j ≃ outer a j j
outerStable a a0 zero zero z≤ = ≃-refl
outerStable a a0 (suc m) j le with splitLe le
... | inj₁ refl = ≃-refl
... | inj₂ q = ≃-trans (outerStepStable a a0 m j q) (outerStable a a0 m j q)

diagonal : Series → Series
diagonal a j = outer a j j

-- This is the finite diagonal, not a selected solution of an ODE.
-- The literal convolution of the actual divided powers is what is
-- transported to the coefficient recurrence.
diagonalRecurrence : ∀ a → a zero ≃ 0ℝ → ∀ n →
  weight (diagonal a) (suc n) ≃ conv (weight a) (diagonal a) (suc n)
diagonalRecurrence a a0 n =
  ≃-trans (outerWeight a n (suc n))
    (≃-trans (+-cong (*-cong (S.weightZero a) ≃-refl)
        (S.convLocal (S.shift (weight a)) (S.shift (weight a)) (outer a n) (diagonal a) n
          (λ _ _ → ≃-refl) (λ j le → outerStable a a0 n j le)))
      (≃-trans (+-cong (RP.*-zeroˡ (outer a n (suc n))) ≃-refl)
        (≃-trans (RP.+-identityˡ (conv (S.shift (weight a)) (diagonal a) n))
          (≃-symm
            (≃-trans (+-cong (*-cong (S.weightZero a) ≃-refl) ≃-refl)
              (≃-trans (+-cong (RP.*-zeroˡ (diagonal a (suc n))) ≃-refl)
                (RP.+-identityˡ (conv (S.shift (weight a)) (diagonal a) n))))))))

diagonalConstant : ∀ a → diagonal a zero ≃ 1ℝ
diagonalConstant a = dividedZero a zero

-- The natural coefficient at positive degree is cancellable, using
-- the ORIGINAL reciprocal, not an abstract no-zero-divisor premise.
cancelDegree : ∀ n x y → N.natReal (suc n) * x ≃ N.natReal (suc n) * y → x ≃ y
cancelDegree n x y eq =
  let
    k = N.natReal (suc n)
    r = R._⋆ (Recip.reciprocalNatRational n)
    rk = Recip.embeddedReciprocalNatCancels n
    open RP.ℝ-Solver
    restore : ∀ z → r * (k * z) ≃ z
    restore z = ≃-trans (solve 3 (λ r k z → r ⊗ (k ⊗ z) ⊜ (r ⊗ k) ⊗ z) ≃-refl r k z)
      (≃-trans (*-cong rk ≃-refl) (RP.*-identityˡ z))
  in ≃-trans (≃-symm (restore x)) (≃-trans (*-cong ≃-refl eq) (restore y))

-- Bounded induction transfers the recurrence of the actual diagonal
-- to any candidate; no function extensionality or coefficient axiom.
uniqueThrough : ∀ a → a zero ≃ 0ℝ → ∀ candidate →
  candidate zero ≃ 1ℝ →
  (∀ n → weight candidate (suc n) ≃ conv (weight a) candidate (suc n)) →
  ∀ n j → j ≤ n → diagonal a j ≃ candidate j
uniqueThrough a a0 candidate c0 law zero zero z≤ =
  ≃-trans (diagonalConstant a) (≃-symm c0)
uniqueThrough a a0 candidate c0 law (suc n) j le with splitLe le
... | inj₂ q = uniqueThrough a a0 candidate c0 law n j q
... | inj₁ refl =
  cancelDegree n (diagonal a (suc n)) (candidate (suc n))
    (≃-trans (diagonalRecurrence a a0 n)
      (≃-trans (+-cong (*-cong (S.weightZero a) ≃-refl)
        (S.convLocal (S.shift (weight a)) (S.shift (weight a)) (diagonal a) candidate n
          (λ _ _ → ≃-refl) (uniqueThrough a a0 candidate c0 law n)))
        (≃-trans (+-cong (RP.*-zeroˡ (diagonal a (suc n))) ≃-refl)
          (≃-trans (RP.+-identityˡ (conv (S.shift (weight a)) candidate n))
            (≃-trans (≃-symm (≃-trans (+-cong (*-cong (S.weightZero a) ≃-refl) ≃-refl)
              (≃-trans (+-cong (RP.*-zeroˡ (candidate (suc n))) ≃-refl)
                (RP.+-identityˡ (conv (S.shift (weight a)) candidate n)))))
              (≃-symm (law n)))))))

diagonalUnique : ∀ a → a zero ≃ 0ℝ → ∀ candidate →
  candidate zero ≃ 1ℝ →
  (∀ n → weight candidate (suc n) ≃ conv (weight a) candidate (suc n)) →
  diagonal a ≈ candidate
diagonalUnique a a0 candidate c0 law n = uniqueThrough a a0 candidate c0 law n n (S.leRefl n)
