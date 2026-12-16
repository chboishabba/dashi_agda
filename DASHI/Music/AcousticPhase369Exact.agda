module DASHI.Music.AcousticPhase369Exact where

-- JMD/DASHI, classical phase cycling and Fourier prior art.
-- Coherent phase-coded observations, not arbitrary microphone windows.
-- The original inverse-normalized transform convention is retained.
open import Agda.Builtin.Equality using (_≡_)
import DASHI.Biology.Physical.C3CubeCyclotomicFourierExact as F

Coefficients : Set
Coefficients = F.Triple F.Cyclotomic3

observe decode : Coefficients → Coefficients
observe = F.inverse1
decode = F.forward1

recover : ∀ a → decode (observe a) ≡ a
recover = F.oneDimensionalFourierForwardInverse

observeAgain : ∀ y → observe (decode y) ≡ y
observeAgain = F.oneDimensionalFourierInversion

ternaryCancellation : F._+C_ (F._+C_ F.oneC F.omega) F.omega2 ≡ F.zeroC
ternaryCancellation = F.cyclotomicPolynomial
