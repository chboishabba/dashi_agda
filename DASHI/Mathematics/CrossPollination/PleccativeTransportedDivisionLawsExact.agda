module DASHI.Mathematics.CrossPollination.PleccativeTransportedDivisionLawsExact where

-- Original rational Eisenstein carrier and original coarse/fine codec.
-- Directional exponent contractions are NOT a second field inverse.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; sym; trans)
open import Data.Rational.Base using (ℚ)
import Data.Rational.Tactic.RingSolver as Q
import DASHI.Biology.EisensteinNineRingInterferenceExact as E
import DASHI.Mathematics.CrossPollination.DirectionalMultisignResidualExact as D
import DASHI.Mathematics.CrossPollination.PleccativeTerminalArithmeticExact as T

Nonzero : D.Encoded → Set
Nonzero x = D.decode x ≡ D.zero → ⊥

divide : (x y : D.Encoded) → Nonzero y → D.Encoded
divide x y nz = D.encode (T.divide (D.decode x) (D.decode y) nz)

divideReopens : ∀ x y nz →
  D.decode (divide x y nz) ≡ T.divide (D.decode x) (D.decode y) nz
divideReopens x y nz = D.decodeEncode (T.divide (D.decode x) (D.decode y) nz)

oneRightA : ∀ (a b : ℚ) →
  E.realCoordinate (E.multiply (E.eisenstein a b) E.one) ≡ a
oneRightA = Q.solve-∀

oneRightB : ∀ (a b : ℚ) →
  E.omegaCoordinate (E.multiply (E.eisenstein a b) E.one) ≡ b
oneRightB = Q.solve-∀

oneRight : ∀ x → E.multiply x E.one ≡ x
oneRight (E.eisenstein a b) = D.ext (oneRightA a b) (oneRightB a b)

oneLeft : ∀ x → E.multiply E.one x ≡ x
oneLeft x = trans (T.mulComm E.one x) (oneRight x)

cancel : ∀ x y nz → E.multiply (T.divide x y nz) y ≡ x
cancel x y nz =
  trans (D.mulAssoc x (T.inverse y nz) y)
    (trans (cong (E.multiply x) (T.leftInverse y nz)) (oneRight x))

uniqueQuotient : ∀ x y nz q → E.multiply q y ≡ x → q ≡ T.divide x y nz
uniqueQuotient x y nz q eq =
  trans (sym (oneRight q))
    (trans (cong (E.multiply q) (sym (T.rightInverse y nz)))
      (trans (sym (D.mulAssoc q y (T.inverse y nz)))
        (cong (λ a → E.multiply a (T.inverse y nz)) eq)))

-- Normalisation is necessary on arbitrary coarse/fine pairs.
normalise : D.Encoded → D.Encoded
normalise x = D.encode (D.decode x)

normaliseIdem : ∀ x → normalise (normalise x) ≡ normalise x
normaliseIdem x = cong D.encode (D.decodeEncode (D.decode x))

multiplyAfterDivide : ∀ x y nz → D.fineTimes (divide x y nz) y ≡ normalise x
multiplyAfterDivide x y nz =
  cong D.encode
    (trans (cong (λ a → E.multiply a (D.decode y)) (divideReopens x y nz))
      (cancel (D.decode x) (D.decode y) nz))

canonicalCancel : ∀ x y nz → normalise x ≡ x →
  D.fineTimes (divide x y nz) y ≡ x
canonicalCancel x y nz canonical = trans (multiplyAfterDivide x y nz) canonical

zeroDenominatorRefused : ∀ y → D.decode y ≡ D.zero → Nonzero y → ⊥
zeroDenominatorRefused y eq nz = nz eq
