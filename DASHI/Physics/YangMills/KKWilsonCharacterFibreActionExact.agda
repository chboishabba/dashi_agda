module DASHI.Physics.YangMills.KKWilsonCharacterFibreActionExact where

-- Algebraic consumer of the ORIGINAL OCT369 P0.38/P0.39 open-interval
-- Haar slab (Docs/research/OCT369P039OriginalSUNHaarCharacterAllCouplingFibreWeld20261122.md).
-- Wilson / Peter-Weyl / Schur orthogonality retain their original ownership.
-- Each supplied coefficient is that of the SAME selected irrep. The
-- continuous Haar integral, convergence and full periodic KK action
-- are not replaced by this rational coefficient computation.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using ([]; _∷_)
open import Data.Integer using (+_)
import Data.Rational as Rat
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_)
open import Data.Rational.Tactic.RingSolver using (solve)
open import Relation.Binary.PropositionalEquality using (cong; trans; sym)
import DASHI.Geometry.CalabiYau369CompactFibreBridge as CY

-- Normalized character convolution chi_R * chi_R = chi_R/d_R.
-- invDim represents the exact reciprocal of the irrep dimension.
convolve : ℚ → ℚ → ℚ → ℚ
convolve invDim a b = invDim * a * b

pow4 : ℚ → ℚ
pow4 a = a * a * a * a

slab : ℚ → ℚ → ℚ → ℚ
slab invDim eta beta =
  convolve invDim eta
    (convolve invDim eta
      (convolve invDim eta (convolve invDim eta beta)))

-- P0.39: four vertical mixed-edge convolutions, all at the same irrep.
slabCoefficient : (invDim eta beta : ℚ) →
  slab invDim eta beta ≡ pow4 invDim * pow4 eta * beta
slabCoefficient d eta beta = solve (d ∷ eta ∷ beta ∷ [])

convolveAssociative : (d a b c : ℚ) →
  convolve d a (convolve d b c) ≡ convolve d (convolve d a b) c
convolveAssociative d a b c = solve (d ∷ a ∷ b ∷ c ∷ [])

decoupledEta : (d beta : ℚ) → slab d 0ℚ beta ≡ 0ℚ
decoupledEta d beta = solve (d ∷ beta ∷ [])

decoupledBeta : (d eta : ℚ) → slab d eta 0ℚ ≡ 0ℚ
decoupledBeta d eta = solve (d ∷ eta ∷ [])

third half sixth : ℚ
third = (+ 1) Rat./ 3
half = (+ 1) Rat./ 2
sixth = (+ 1) Rat./ 6

two three : ℚ
two = (+ 2) Rat./ 1
three = (+ 3) Rat./ 1

-- P0.38/P0.39 leading fundamental coefficient: SU3 F and Fbar
-- are distinct, so ReTr has two conjugate character contributions.
su3LeadingWilsonShift : ℚ → ℚ → ℚ
su3LeadingWilsonShift eta beta =
  three * two * slab third (sixth * eta) (sixth * beta)

su3ShiftExact : (eta beta : ℚ) →
  su3LeadingWilsonShift eta beta ≡
  ((+ 1) Rat./ 104976) * beta * pow4 eta
su3ShiftExact eta beta = solve (eta ∷ beta ∷ [])

-- SU2 F is self-conjugate. The previous source explicitly rejects
-- applying the SU3 complex-pair counting to this representation.
su2LeadingWilsonShift : ℚ → ℚ → ℚ
su2LeadingWilsonShift eta beta =
  two * slab half (half * eta) (half * beta)

su2ShiftExact : (eta beta : ℚ) →
  su2LeadingWilsonShift eta beta ≡ ((+ 1) Rat./ 256) * beta * pow4 eta
su2ShiftExact eta beta = solve (eta ∷ beta ∷ [])

-- Original P0.38 normalized pushforward identity without division.
-- normalised is a selected expectation satisfying Z * normalised = raw.
-- This consumes the actual normalizer; it does not choose it or infer
-- positivity from a finite dimension count.
covarianceNumerator : ℚ → ℚ → ℚ → ℚ
covarianceNumerator mean kernelMean raw = raw - mean * kernelMean

normalizedCovarianceTransfer :
  (mean kernelMean raw normalised : ℚ) →
  kernelMean * normalised ≡ raw →
  kernelMean * (normalised - mean) ≡
  covarianceNumerator mean kernelMean raw
normalizedCovarianceTransfer mean z raw n h =
  trans (expand mean z n) (cong (λ v → v - mean * z) h)
  where
  expand : (m z n : ℚ) →
    z * (n - m) ≡ z * n - m * z
  expand m z n = solve (m ∷ z ∷ n ∷ [])

-- Connect to the original CY fibre integration interface itself. The
-- effective field is exactly the source-supplied integration, not a
-- zero-mode deletion. The integration law is inherited, not postulated.
effectiveFibreAt :
  ∀ {Base Internal : Set} →
  (source : CY.EffectiveFibreObservable Base Internal ℚ) →
  (x : Base) →
  CY.effectiveField source x ≡
  CY.integrateInternalFibre source (CY.fineField source) x
effectiveFibreAt source x =
  cong (λ f → f x) (CY.effectiveFieldIsFibreAggregation source)
