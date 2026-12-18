module DASHI.Cognition.Teleodynamics.E8BishopSelectedSpectralWeldExact where

-- Johl Brown / DASHI, ChatGPT-assisted. Original Machin endpoint and
-- selected-angle donor #1579, original Eisenstein embedding #1580.
-- Classical roots of unity and Bishop/Machin prior art retained.
-- Source-written, kernel acceptance outstanding.
open import Data.Integer.Base using (+_)
open import Data.Rational.Unnormalised using (0ℚᵘ; 1ℚᵘ; _/_)
open import Data.Product.Base using (_×_; _,_)
import Data.Rational.Base as Rat
import Real as R
import RealProperties as RP
import DASHI.Analysis.BishopSetoidComplexExact as C
import DASHI.Analysis.BishopMachinSelectedCyclotomicExact as A
import DASHI.Analysis.BishopMachinTwoPointCayleyCompositionExact as Two
import DASHI.Cognition.Teleodynamics.E8BishopSpectralPhaseExact as S
import DASHI.Biology.Physical.C3CubeCyclotomicFourierExact as F
import DASHI.Physics.YangMills.YangMillsSubmissionBishopCutsetExact as Round11

omegaEmbedding : C._≈C_ (S.embedCyclotomic F.omega)
  (C.complex (R.- (R._⋆ (+ 1 / 2))) (R._*_ (R._⋆ (+ 1 / 2)) S.sqrt3))
omegaEmbedding = C.complex-equivalent
  (let open RP.ℝ-Solver in solve 0
    (Κ 0ℚᵘ ⊖ (Κ (+ 1 / 2) ⊗ Κ 1ℚᵘ) ⊜ ⊝ (Κ (+ 1 / 2))) RP.≃-refl)
  (let open RP.ℝ-Solver in solve 1
    (λ r → Κ (+ 1 / 2) ⊗ (r ⊗ Κ 1ℚᵘ) ⊜ Κ (+ 1 / 2) ⊗ r) RP.≃-refl S.sqrt3)

omega2Conjugate : C._≈C_ (C.conjugate (S.embedCyclotomic F.omega)) (S.embedCyclotomic F.omega2)
omega2Conjugate = C.complex-equivalent
  (let open RP.ℝ-Solver in solve 0
    (Κ 0ℚᵘ ⊖ (Κ (+ 1 / 2) ⊗ Κ 1ℚᵘ) ⊜
      (⊝ (Κ 1ℚᵘ)) ⊖ (Κ (+ 1 / 2) ⊗ (⊝ (Κ 1ℚᵘ)))) RP.≃-refl)
  (let open RP.ℝ-Solver in solve 1
    (λ r → ⊝ (Κ (+ 1 / 2) ⊗ (r ⊗ Κ 1ℚᵘ)) ⊜
      Κ (+ 1 / 2) ⊗ (r ⊗ (⊝ (Κ 1ℚᵘ)))) RP.≃-refl S.sqrt3)

angle : R.ℝ
angle = A.angle (+ 2 / 3)

module Actual (inputs : Round11.BishopCutset) where
  module Selected = A.Selected inputs

  omegaPhase : C._≈C_ (S.phase inputs angle) (S.embedCyclotomic F.omega)
  omegaPhase = C.≈C-trans (S.phaseCartesian inputs angle)
    (C.≈C-trans Selected.omegaCartesian (C.≈C-sym omegaEmbedding))

  negativeOmegaPhase : C._≈C_ (S.phase inputs (R.- angle)) (S.embedCyclotomic F.omega2)
  negativeOmegaPhase =
    C.≈C-trans (Two.nativeExpImagNegateIsConjugate inputs angle)
      (C.≈C-trans (C.conjugateCongruent omegaPhase) omega2Conjugate)

  omegaFraction : C._≈C_ (S.phaseFraction inputs (Rat.normalize 2 3)) (S.embedCyclotomic F.omega)
  omegaFraction = omegaPhase

  rotateOmega : (x : F.Cyclotomic3) →
    C._≈C_ (S.rotate inputs angle (S.embedCyclotomic x))
      (S.embedCyclotomic (F.omega F.*C x))
  rotateOmega x = C.≈C-trans (C.mulCongruent omegaPhase (C.≈C-refl (S.embedCyclotomic x)))
    (C.≈C-sym (S.embedCyclotomicMul F.omega x))

  rotateOmega2 : (x : F.Cyclotomic3) →
    C._≈C_ (S.rotate inputs (R.- angle) (S.embedCyclotomic x))
      (S.embedCyclotomic (F.omega2 F.*C x))
  rotateOmega2 x = C.≈C-trans (C.mulCongruent negativeOmegaPhase (C.≈C-refl (S.embedCyclotomic x)))
    (C.≈C-sym (S.embedCyclotomicMul F.omega2 x))

  endpoint : (a b c : F.Cyclotomic3) →
    let f = F.triple (S.embedCyclotomic a) (S.embedCyclotomic b) (S.embedCyclotomic c)
        y = S.evolve inputs angle f
    in C._≈C_ (F.t0 y) (S.embedCyclotomic a) ×
       (C._≈C_ (F.t1 y) (S.embedCyclotomic (F.omega F.*C b)) ×
        C._≈C_ (F.t2 y) (S.embedCyclotomic (F.omega2 F.*C c)))
  endpoint a b c = C.≈C-refl (S.embedCyclotomic a) , (rotateOmega b , rotateOmega2 c)
