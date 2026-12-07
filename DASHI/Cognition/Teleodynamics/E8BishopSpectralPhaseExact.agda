module DASHI.Cognition.Teleodynamics.E8BishopSpectralPhaseExact where

-- Johl Brown / DASHI, ChatGPT-assisted. Bishop & Bridges, Murray,
-- Csimma, original Round11 factorial and Machin owners retain credit.
-- Actual analytic imaginary exponential; no classical-pi identification
-- or arbitrary primitive-root premise is silently introduced.
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Rational.Unnormalised using (1ℚᵘ)
open import Data.Rational.Base using (ℚ)
import Real as R
import RealProperties as RP
import DASHI.Analysis.BishopSetoidComplexExact as C
import DASHI.Analysis.BishopImaginaryProductPythagoreanReuseExact as P
import DASHI.Analysis.BishopK04dK05NativeProductDischargeExact as N
import DASHI.Foundations.BishopExponentialPositiveOrderExact as Exp
import DASHI.Foundations.BishopTrigAtZeroExact as Zero
import DASHI.Moonshine.BishopMachinSetoidComplexInstanceExact as Route
import DASHI.Foundations.BishopMachinArctanConstructionExact as Machin
import DASHI.Analysis.BishopMachinRationalCayleyToOriginalComplexExact as Q
import DASHI.Physics.YangMills.YangMillsSubmissionBishopCutsetExact as Round11
import DASHI.Biology.Physical.C3CubeCyclotomicFourierExact as F

phase : Round11.BishopCutset → R.ℝ → C.BishopComplex
phase inputs t = C.expC (Route.machinTranscendentals inputs) (C.pureImaginary t)

cartesian : Round11.BishopCutset → R.ℝ → C.BishopComplex
cartesian inputs t = C.complex (P.cosB inputs t) (P.sinB inputs t)

phaseCartesian : (inputs : Round11.BishopCutset) (t : R.ℝ) →
  C._≈C_ (phase inputs t) (cartesian inputs t)
phaseCartesian inputs t = C.complex-equivalent
  (RP.≃-trans (RP.*-cong Exp.bishopExpZero RP.≃-refl)
              (RP.*-identityˡ (P.cosB inputs t)))
  (RP.≃-trans (RP.*-cong Exp.bishopExpZero RP.≃-refl)
              (RP.*-identityˡ (P.sinB inputs t)))

phaseAdd : (inputs : Round11.BishopCutset) (s t : R.ℝ) →
  C._≈C_ (phase inputs (R._+_ s t))
         (C._*C_ (phase inputs s) (phase inputs t))
phaseAdd = N.sourceImaginaryProduct

phaseZero : (inputs : Round11.BishopCutset) →
  C._≈C_ (phase inputs R.0ℝ) C.oneC
phaseZero inputs = C.≈C-trans (phaseCartesian inputs R.0ℝ)
  (C.complex-equivalent (Zero.round11CosineAtZero inputs)
                         (Zero.round11SineAtZero inputs))

normSq : C.BishopComplex → R.ℝ
normSq (C.complex a b) = R._+_ (R._*_ a a) (R._*_ b b)

normCong : ∀ {a b} → C._≈C_ a b → R._≃_ (normSq a) (normSq b)
normCong p = RP.+-cong
  (RP.*-cong (C.reEquivalent p) (C.reEquivalent p))
  (RP.*-cong (C.imEquivalent p) (C.imEquivalent p))

phaseUnit : (inputs : Round11.BishopCutset) (t : R.ℝ) →
  R._≃_ (normSq (phase inputs t)) R.1ℝ
phaseUnit inputs t =
  RP.≃-trans (normCong (phaseCartesian inputs t)) (N.sourcePythagorean inputs t)

mulAssoc : (x y z : C.BishopComplex) →
  C._≈C_ (C._*C_ (C._*C_ x y) z) (C._*C_ x (C._*C_ y z))
mulAssoc (C.complex a b) (C.complex c d) (C.complex e f) =
  C.complex-equivalent
    (let open RP.ℝ-Solver in
      solve 6 (λ a b c d e f →
        (((a ⊗ c) ⊖ (b ⊗ d)) ⊗ e) ⊖ (((a ⊗ d) ⊕ (b ⊗ c)) ⊗ f)
        ⊜ (a ⊗ ((c ⊗ e) ⊖ (d ⊗ f))) ⊖ (b ⊗ ((c ⊗ f) ⊕ (d ⊗ e))))
        RP.≃-refl a b c d e f)
    (let open RP.ℝ-Solver in
      solve 6 (λ a b c d e f →
        (((a ⊗ c) ⊖ (b ⊗ d)) ⊗ f) ⊕ (((a ⊗ d) ⊕ (b ⊗ c)) ⊗ e)
        ⊜ (a ⊗ ((c ⊗ f) ⊕ (d ⊗ e))) ⊕ (b ⊗ ((c ⊗ e) ⊖ (d ⊗ f))))
        RP.≃-refl a b c d e f)

normMul : (x y : C.BishopComplex) →
  R._≃_ (normSq (C._*C_ x y)) (R._*_ (normSq x) (normSq y))
normMul (C.complex a b) (C.complex c d) =
  let open RP.ℝ-Solver in
  solve 4 (λ a b c d →
    (((a ⊗ c) ⊖ (b ⊗ d)) ⊗ ((a ⊗ c) ⊖ (b ⊗ d))) ⊕
    (((a ⊗ d) ⊕ (b ⊗ c)) ⊗ ((a ⊗ d) ⊕ (b ⊗ c)))
    ⊜ ((a ⊗ a) ⊕ (b ⊗ b)) ⊗ ((c ⊗ c) ⊕ (d ⊗ d)))
    RP.≃-refl a b c d

rotate : Round11.BishopCutset → R.ℝ → C.BishopComplex → C.BishopComplex
rotate inputs t x = C._*C_ (phase inputs t) x

rotateCompose : (inputs : Round11.BishopCutset) (s t : R.ℝ) (x : C.BishopComplex) →
  C._≈C_ (rotate inputs s (rotate inputs t x)) (rotate inputs (R._+_ s t) x)
rotateCompose inputs s t x =
  C.≈C-trans (C.≈C-sym (mulAssoc (phase inputs s) (phase inputs t) x))
    (C.mulCongruent (C.≈C-sym (phaseAdd inputs s t)) (C.≈C-refl x))

rotateEnergy : (inputs : Round11.BishopCutset) (t : R.ℝ) (x : C.BishopComplex) →
  R._≃_ (normSq (rotate inputs t x)) (normSq x)
rotateEnergy inputs t x = RP.≃-trans (normMul (phase inputs t) x)
  (RP.≃-trans (RP.*-cong (phaseUnit inputs t) RP.≃-refl)
              (RP.*-identityˡ (normSq x)))

-- Actual angle rational multiples of the selected Bishop Machin real.
-- This defines the scalar for every requested rational phase. The proof
-- that a specified fraction is a primitive root depends on the separate
-- source Machin period/first-positive-zero endpoint.
phaseFraction : Round11.BishopCutset → ℚ → C.BishopComplex
phaseFraction inputs q = phase inputs (R._*_ (Q.embedQ q) Machin.bishopMachinPi)

-- Use the original generic Triple carrier. These are spectral modes,
-- not three spatial samples. The two signs implement the C3 generator.
Spectrum : Set
Spectrum = F.Triple C.BishopComplex

evolve : Round11.BishopCutset → R.ℝ → Spectrum → Spectrum
evolve inputs t (F.triple a b c) =
  F.triple a (rotate inputs t b) (rotate inputs (R.- t) c)

spectralNorm : Spectrum → R.ℝ
spectralNorm (F.triple a b c) =
  R._+_ (normSq a) (R._+_ (normSq b) (normSq c))

evolveEnergy : (inputs : Round11.BishopCutset) (t : R.ℝ) (f : Spectrum) →
  R._≃_ (spectralNorm (evolve inputs t f)) (spectralNorm f)
evolveEnergy inputs t (F.triple a b c) =
  RP.+-cong RP.≃-refl (RP.+-cong
    (rotateEnergy inputs t b) (rotateEnergy inputs (R.- t) c))
