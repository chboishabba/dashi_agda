module DASHI.Analysis.BishopOriginalImaginaryFactorialContinuityExact where

-- Johl Brown / DASHI. Actual original full-degree imaginary factorial
-- component limits; original Abel/Gielis/Round11 term parity and
-- factorial majorants are reused. No additional analytic continuity
-- assumption for the original Machin finite-input phase.
-- Source-written; no kernel run.

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Rational.Unnormalised using (0ℚᵘ)
import Real as R
import RealProperties as RP
import Sequence as Seq
import DASHI.Analysis.BishopSetoidComplexExact as C
import DASHI.Foundations.BishopPowerSeriesElementaryBridgeExact as Elementary
import DASHI.Foundations.BishopFiniteSeriesExtensionalityExact as Ext
import DASHI.Foundations.BishopEvenOddFullSequenceConvergenceExact as Parity
import DASHI.Physics.YangMills.BalabanClayGate4BishopHalfRadiusRealEstimatesExact as E
import DASHI.Physics.YangMills.BalabanBishopConcreteSineCosineTermParityExact as Signed
import DASHI.Moonshine.AbelBishopFactorialComplexImaginaryAxisTwoStepExact as Axis
import DASHI.Moonshine.AbelBishopFactorialComplexImaginaryAxisSignedTermsExact as Terms
import DASHI.Moonshine.AbelBishopFactorialComplexImaginaryAxisFiniteReindexExact as Reindex
import DASHI.Moonshine.AbelBishopFactorialImaginaryAxisAllCutoffsExact as All
import DASHI.Analysis.BishopComplexTriangleTailsVanishingExact as Triangle
import DASHI.Foundations.BishopExponentialSeriesConvergenceExact as Exp
import DASHI.Analysis.BishopOriginalExponentialUniformCompactTailExact as Tail
import DASHI.Analysis.BishopOriginalDominatedFactorialContinuityExact as Dominated
import DASHI.Analysis.BishopFinitePowerSeriesSequentialContinuityExact as Finite
import DASHI.Analysis.BishopUniformLimitSequentialContinuityExact as Uniform

data Component : Set where
  real imag : Component

term : Component → R.ℝ → Nat → R.ℝ
term real = Reindex.factorialImaginaryRealTerm
term imag = Reindex.factorialImaginaryImagTerm

value : C.BishopSetoidComplexTranscendentals → Component → R.ℝ → R.ℝ
value T real = Elementary.bishopCos (C.dataSet T)
value T imag = Elementary.bishopSin (C.dataSet T)

converges : ∀ T c point → Seq._ConvergesTo_ (Seq.SeriesOf (term c point)) (value T c point)
converges T real point = All.originalBishopImaginaryFactorialRealAllCutoffs T point
converges T imag point = All.originalBishopImaginaryFactorialImagAllCutoffs T point

majorizes : ∀ c bound → R.NonNegative bound → ∀ point →
  R._≤_ (R.∣ point ∣) bound → ∀ degree →
  R._≤_ (R.∣ term c point degree ∣) (Exp.expMagnitudeTerm bound degree)
majorizes real bound nn point inside degree =
  RP.≤-trans (Triangle.originalBishopImaginaryRealAbsBound point degree)
    (Tail.sourceExpTermUniformMagnitude bound nn point inside degree)
majorizes imag bound nn point inside degree =
  RP.≤-trans (Triangle.originalBishopImaginaryImagAbsBound point degree)
    (Tail.sourceExpTermUniformMagnitude bound nn point inside degree)

signedCoefficient : Nat → Nat → R.ℝ
signedCoefficient j d = R._*_ (Signed.alternatingSign j) (R._⋆ (E.inverseFactorialRational d))

coefficient : Component → Nat → R.ℝ
coefficient real n with Parity.parityCover n
... | Parity.even j = signedCoefficient j (E.evenExponent j)
... | Parity.odd j = R.0ℝ
coefficient imag n with Parity.parityCover n
... | Parity.even j = R.0ℝ
... | Parity.odd j = signedCoefficient j (E.oddExponent j)

associate : ∀ s c x → R._≃_ (R._*_ s (R._*_ c x)) (R._*_ (R._*_ s c) x)
associate s c x = let open RP.ℝ-Solver in
  solve 3 (λ s c x → s ⊗ (c ⊗ x) ⊜ (s ⊗ c) ⊗ x) RP.≃-refl s c x

termPolynomial : ∀ c point degree →
  R._≃_ (term c point degree) (R._*_ (coefficient c degree) (R.pow point degree))
termPolynomial real point degree with Parity.parityCover degree
... | Parity.even j =
  RP.≃-trans (Terms.originalBishopImaginaryAxisCosineSignedTerm point j)
    (associate (Signed.alternatingSign j) (R._⋆ (E.inverseFactorialRational (E.evenExponent j)))
      (R.pow point (E.evenExponent j)))
... | Parity.odd j =
  RP.≃-trans (proj₁ (Axis.originalBishopImaginaryAxisFactorialOddTerm point j))
    (RP.≃-symm (RP.*-zeroˡ (R.pow point (E.oddExponent j))))
termPolynomial imag point degree with Parity.parityCover degree
... | Parity.even j =
  RP.≃-trans (proj₂ (Axis.originalBishopImaginaryAxisFactorialEvenTerm point j))
    (RP.≃-symm (RP.*-zeroˡ (R.pow point (E.evenExponent j))))
... | Parity.odd j =
  RP.≃-trans (Terms.originalBishopImaginaryAxisSineSignedTerm point j)
    (associate (Signed.alternatingSign j) (R._⋆ (E.inverseFactorialRational (E.oddExponent j)))
      (R.pow point (E.oddExponent j)))

partialPolynomial : ∀ c point count →
  R._≃_ (Seq.SeriesOf (term c point) count)
    (Finite.finiteOriginalBishopPowerSeries (coefficient c) point count)
partialPolynomial c point count = Ext.seriesPartialSumsCongruent (termPolynomial c point) count

finiteContinuous : ∀ c (input : Nat → R.ℝ) limit →
  Seq._ConvergesTo_ input limit → ∀ count →
  Seq._ConvergesTo_ (λ n → Seq.SeriesOf (term c (input n)) count) (Seq.SeriesOf (term c limit) count)
finiteContinuous c input limit inputConverges count =
  Seq.xₙ→x∧x≃y⇒xₙ→y
    (Seq.xₙ≃yₙ∧xₙ→x₀⇒yₙ→x₀
      (λ {(suc n) → RP.≃-symm (partialPolynomial c (input (suc n)) count)})
      (Finite.finiteOriginalBishopPowerSeries (coefficient c) limit count ,
        Finite.bishopFinitePowerSeriesSequentiallyContinuous
          (coefficient c) input limit inputConverges count))
    (RP.≃-symm (partialPolynomial c limit count))

module Actual (T : C.BishopSetoidComplexTranscendentals) (c : Component) where
  module TailProof = Dominated.Series (term c) (value T c) (converges T c) (majorizes c)
  module Continuity = TailProof.Continuous (finiteContinuous c)

  sequentiallyContinuous : Uniform.SequentiallyContinuous (value T c)
  sequentiallyContinuous = Continuity.sequentiallyContinuous

-- Both actual scalar producers are unconditional on the configured
-- original source data and factorial identification already in T.
originalCosineSequentiallyContinuous : ∀ T →
  Uniform.SequentiallyContinuous (Elementary.bishopCos (C.dataSet T))
originalCosineSequentiallyContinuous T = Actual.sequentiallyContinuous T real

originalSineSequentiallyContinuous : ∀ T →
  Uniform.SequentiallyContinuous (Elementary.bishopSin (C.dataSet T))
originalSineSequentiallyContinuous T = Actual.sequentiallyContinuous T imag
