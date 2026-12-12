module DASHI.Mathematics.CrossPollination.LoewnerMusicBeatReferenceExact where

-- JMD/DASHI: exact linked 3:2 harmonic carrier and signed beat observer.
-- Classical difference tones, Eisenstein arithmetic, and phase-shifting
-- interferometry retain attribution. No claim of physical transduction.
-- Reuse original norm, conjugation, phase and host-guest interference.
-- Source-written, kernel pending.

open import DASHI.Core.Prelude using (_≡_; refl)
open import Data.Rational.Base using (ℚ; _+_; _-_; _*_; _/_; 0ℚ)
open import Data.Integer.Base using (+_)
import Data.Rational.Tactic.RingSolver as Q
import DASHI.Biology.EisensteinNineRingInterferenceExact as E
import DASHI.Mathematics.CrossPollination.DirectionalMultisignResidualExact as P

third : ℚ
third = + 1 / 3

beat : E.Eisenstein → E.Eisenstein → E.Eisenstein
beat p q = E.multiply q (E.conjugate p)

intensity : E.Eisenstein → E.Eisenstein → E.Eisenstein → ℚ
intensity p q phase = E.norm (E.add p (E.multiply q phase))

read0 read1 read2 : E.Eisenstein → E.Eisenstein → ℚ
read0 p q = intensity p q E.one
read1 p q = intensity p q E.omega
read2 p q = intensity p q E.omegaSquared

decode : ℚ → ℚ → ℚ → E.Eisenstein
decode a b c = E.eisenstein (third * (a - b)) (third * (c - b))

decodeReal : ∀ (a b c d : ℚ) →
  E.realCoordinate (decode
    (read0 (E.eisenstein a b) (E.eisenstein c d))
    (read1 (E.eisenstein a b) (E.eisenstein c d))
    (read2 (E.eisenstein a b) (E.eisenstein c d))) ≡
  E.realCoordinate (beat (E.eisenstein a b) (E.eisenstein c d))
decodeReal = Q.solve-∀

decodeOmega : ∀ (a b c d : ℚ) →
  E.omegaCoordinate (decode
    (read0 (E.eisenstein a b) (E.eisenstein c d))
    (read1 (E.eisenstein a b) (E.eisenstein c d))
    (read2 (E.eisenstein a b) (E.eisenstein c d))) ≡
  E.omegaCoordinate (beat (E.eisenstein a b) (E.eisenstein c d))
decodeOmega = Q.solve-∀

decodeExact : ∀ p q → decode (read0 p q) (read1 p q) (read2 p q) ≡ beat p q
decodeExact (E.eisenstein a b) (E.eisenstein c d) =
  P.ext (decodeReal a b c d) (decodeOmega a b c d)

square cube : E.Eisenstein → E.Eisenstein
square z = E.multiply z z
cube z = E.multiply (square z) z

linkedBeat : E.Eisenstein → E.Eisenstein
linkedBeat z = beat (square z) (cube z)

scale : ℚ → E.Eisenstein → E.Eisenstein
scale r (E.eisenstein a b) = E.eisenstein (r * a) (r * b)

radial : E.Eisenstein → E.Eisenstein
radial z = scale (E.norm z * E.norm z) z

radialReal : ∀ (a b : ℚ) →
  E.realCoordinate (linkedBeat (E.eisenstein a b)) ≡
  E.realCoordinate (radial (E.eisenstein a b))
radialReal = Q.solve-∀

radialOmega : ∀ (a b : ℚ) →
  E.omegaCoordinate (linkedBeat (E.eisenstein a b)) ≡
  E.omegaCoordinate (radial (E.eisenstein a b))
radialOmega = Q.solve-∀

beatRadial : ∀ z → linkedBeat z ≡ radial z
beatRadial (E.eisenstein a b) = P.ext (radialReal a b) (radialOmega a b)

normFifth : ∀ (a b : ℚ) →
  E.norm (linkedBeat (E.eisenstein a b)) ≡
  let n = E.norm (E.eisenstein a b) in n * n * n * n * n
normFifth = Q.solve-∀

-- The analytic decoder uses positive fifth-root radial inversion.
-- Do not pretend Q(omega) contains arbitrary fifth roots, or that
-- these three intensity reads separate arbitrary independent p,q.
-- They recover the signed beat. Linked p=z²,q=z³ is the admitted
-- source constraint for the stronger identity-consumer theorem.
