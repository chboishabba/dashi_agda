module DASHI.Cognition.Teleodynamics.E8CyclotomicWaveEvolutionExact where

-- Johl Brown / DASHI, ChatGPT-assisted. Classical Fourier spectral
-- calculus; original C3 transform and marked orbit receiver reused.
-- Exact finite scalar action, not a Bishop exponential construction.

open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Rational.Base using (ℚ; 1ℚ; _*_; _+_; _-_)
open import Relation.Binary.PropositionalEquality using (cong; trans; sym)
import Data.Rational.Tactic.RingSolver as Ring
import DASHI.Biology.Physical.C3CubeCyclotomicFourierExact as C
import DASHI.Cognition.Teleodynamics.E8PhaseMarkedFibreReopeningExact as M
import DASHI.Cognition.Teleodynamics.E8RamifiedDepthAverageExact as W

Signal : Set
Signal = M.Signal

-- For unit z this is a unitary spectral action; for general z it is
-- merely a multiplier. The zero mode is unchanged.
diagonal : C.Cyclotomic3 → Signal → Signal
diagonal z (C.triple a b c) =
  C.triple a (z C.*C b) (C.conjC z C.*C c)

step : C.Cyclotomic3 → Signal → Signal
step z f = C.inverse1 (diagonal z (C.forward1 f))

diagCompose : (z w : C.Cyclotomic3) (f : Signal) →
  diagonal z (diagonal w f) ≡ diagonal (z C.*C w) f
diagCompose z w (C.triple a b c) =
  C.triple-ext refl
    (sym (C.mulAssociative z w b))
    (trans (sym (C.mulAssociative (C.conjC z) (C.conjC w) c))
           (cong (λ v → v C.*C c) (sym (C.conjugationMultiplicative z w))))

stepCompose : (z w : C.Cyclotomic3) (f : Signal) →
  step z (step w f) ≡ step (z C.*C w) f
stepCompose z w f =
  trans (cong (λ a → C.inverse1 (diagonal z a))
              (C.oneDimensionalFourierForwardInverse (diagonal w (C.forward1 f))))
        (cong C.inverse1 (diagCompose z w (C.forward1 f)))

diagOne : (f : Signal) → diagonal C.oneC f ≡ f
diagOne (C.triple a b c) =
  C.triple-ext refl (M.oneLeft b) (conjOneLeft c)
  where
  conjOneLeft : (x : C.Cyclotomic3) → C.conjC C.oneC C.*C x ≡ x
  conjOneLeft (C.cyc a b) = C.cyc-ext Ring.solve-∀ Ring.solve-∀

stepOne : (f : Signal) → step C.oneC f ≡ f
stepOne f = trans (cong C.inverse1 (diagOne (C.forward1 f)))
                  (C.oneDimensionalFourierInversion f)

stepInverse : (z : C.Cyclotomic3) →
  C.conjC z C.*C z ≡ C.oneC →
  (f : Signal) → step (C.conjC z) (step z f) ≡ f
stepInverse z unit f =
  trans (stepCompose (C.conjC z) z f)
    (trans (cong (λ a → step a f) unit) (stepOne f))

omegaConj : C.conjC C.omega ≡ C.omega2
omegaConj = C.cyc-ext Ring.solve-∀ Ring.solve-∀

diagonalOmega : (f : Signal) → diagonal C.omega f ≡ W.spectralPhase f
diagonalOmega (C.triple a b c) =
  C.triple-ext refl refl (cong (λ z → z C.*C c) omegaConj)

-- Exact endpoint on the actual original cyclic orbit.
stepOmega : (f : Signal) → step C.omega f ≡ W.cycle f
stepOmega f =
  trans (cong C.inverse1 (diagonalOmega (C.forward1 f)))
    (trans (cong C.inverse1 (sym (W.cycleFourier f)))
           (C.oneDimensionalFourierInversion (W.cycle f)))

reverseDiagonal : (z : C.Cyclotomic3) (f : Signal) →
  M.reverseOrbit (diagonal z f) ≡ diagonal (C.conjC z) (M.reverseOrbit f)
reverseDiagonal z (C.triple a b c) =
  C.triple-ext refl refl (cong (λ t → t C.*C b) (sym (C.conjugationInvolutive z)))

-- Normalizer reversal of actual spectral evolution, expressed on the
-- invertible Fourier representation. No assumption of scalar conjugation
-- of the amplitudes.
reverseStepFourier : (z : C.Cyclotomic3) (f : Signal) →
  C.forward1 (M.reverseOrbit (step z f)) ≡
  diagonal (C.conjC z) (C.forward1 (M.reverseOrbit f))
reverseStepFourier z f =
  trans (M.reverseFourier (step z f))
    (trans (cong M.reverseOrbit
                 (C.oneDimensionalFourierForwardInverse (diagonal z (C.forward1 f))))
      (trans (reverseDiagonal z (C.forward1 f))
             (cong (diagonal (C.conjC z)) (sym (M.reverseFourier f)))))

norm : C.Cyclotomic3 → ℚ
norm = W.normC

normMul : (a b : C.Cyclotomic3) → norm (a C.*C b) ≡ norm a * norm b
normMul (C.cyc a b) (C.cyc c d) = Ring.solve-∀

normConj : (a : C.Cyclotomic3) → norm (C.conjC a) ≡ norm a
normConj (C.cyc a b) = Ring.solve-∀

normUnitLeft : (z a : C.Cyclotomic3) → norm z ≡ 1ℚ →
  norm (z C.*C a) ≡ norm a
normUnitLeft z a p =
  trans (normMul z a) (trans (cong (λ t → t * norm a) p) (oneScale (norm a)))
  where
  oneScale : (x : ℚ) → 1ℚ * x ≡ x
  oneScale = Ring.solve-∀

diagEnergy : (z : C.Cyclotomic3) → norm z ≡ 1ℚ →
  (f : Signal) → W.spectralEnergy (diagonal z f) ≡ W.spectralEnergy f
diagEnergy z p (C.triple a b c)
  rewrite normUnitLeft z b p
        | normUnitLeft (C.conjC z) c (trans (normConj z) p) = refl

stepEnergy : (z : C.Cyclotomic3) → norm z ≡ 1ℚ →
  (f : Signal) → W.orbitEnergy (step z f) ≡ W.orbitEnergy f
stepEnergy z p f =
  trans (W.orbitParseval (step z f))
    (trans (cong W.spectralEnergy
                 (C.oneDimensionalFourierForwardInverse (diagonal z (C.forward1 f))))
      (trans (diagEnergy z p (C.forward1 f)) (sym (W.orbitParseval f))))
