module DASHI.Mathematics.CrossPollination.LoewnerStationaryRowRankExact where

-- JMD/DASHI; classical adjugate linear algebra.
-- Actual original Eisenstein coordinates and stationary chamber read.
-- Two globally equal independent scalar rows force a fixed linear map.
-- This division-free algebraic seam is not itself an analytic
-- continuation, guard decision or kernel acceptance receipt.

open import DASHI.Core.Prelude using (_≡_; cong; cong₂; sym; trans)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _-_; _*_)
import Data.Rational.Tactic.RingSolver as Q
import DASHI.Biology.EisensteinNineRingInterferenceExact as E
import DASHI.Mathematics.CrossPollination.DirectionalMultisignResidualExact as P
import DASHI.Mathematics.CrossPollination.LoewnerStationaryMomentExact as M

det : ℚ → ℚ → ℚ → ℚ → ℚ
det a b c d = a * d - b * c

adjFirst : (a b c d u v : ℚ) →
  d * (a * u + b * v) - b * (c * u + d * v) ≡ det a b c d * u
adjFirst = Q.solve-∀

adjSecond : (a b c d u v : ℚ) →
  a * (c * u + d * v) - c * (a * u + b * v) ≡ det a b c d * v
adjSecond = Q.solve-∀

scale : ℚ → E.Eisenstein → E.Eisenstein
scale k (E.eisenstein a b) = E.eisenstein (k * a) (k * b)

scaledMap : (a b c d p q r s : ℚ) → E.Eisenstein → E.Eisenstein
scaledMap a b c d p q r s x =
  E.eisenstein
    (s * M.linearRead a b x - q * M.linearRead c d x)
    (p * M.linearRead c d x - r * M.linearRead a b x)

twoRowsForceScaledMap : (a b c d p q r s : ℚ) → (x y : E.Eisenstein) →
  M.linearRead a b x ≡ M.linearRead p q y →
  M.linearRead c d x ≡ M.linearRead r s y →
  scale (det p q r s) y ≡ scaledMap a b c d p q r s x
twoRowsForceScaledMap a b c d p q r s x (E.eisenstein u v) h k =
  P.ext
    (trans (sym (adjFirst p q r s u v))
      (cong₂ (λ l m → s * l - q * m) (sym h) (sym k)))
    (trans (sym (adjSecond p q r s u v))
      (cong₂ (λ l m → p * m - r * l) (sym h) (sym k)))

opposedReadCoeff : (a b u v : ℚ) →
  M.linearRead (0ℚ - a) (0ℚ - b) (E.eisenstein u v) ≡
  0ℚ - M.linearRead a b (E.eisenstein u v)
opposedReadCoeff = Q.solve-∀

opposedRead : (a b : ℚ) → (x : E.Eisenstein) →
  M.linearRead (0ℚ - a) (0ℚ - b) x ≡ 0ℚ - M.linearRead a b x
opposedRead a b (E.eisenstein u v) = opposedReadCoeff a b u v


-- At the positive ray both adjacent magnitude rows are a.  If two
-- analytic identities have been transported to the crossing, the other
-- state has equal a and a-b readings there, even for swapped rows.
differenceReopens : (a b : ℚ) → a - (a - b) ≡ b
differenceReopens = Q.solve-∀

selfDifference : (a : ℚ) → a - a ≡ 0ℚ
selfDifference = Q.solve-∀

positiveRayMeet : (a c d : ℚ) → a ≡ c → a ≡ c - d →
  E.eisenstein a 0ℚ ≡ E.eisenstein c d
positiveRayMeet a c d p q =
  P.ext p (sym (trans (sym (differenceReopens c d))
    (trans (cong₂ _-_ (sym p) (sym q)) (selfDifference a))))

positiveRayMeetSwapped : (a c d : ℚ) → a ≡ c - d → a ≡ c →
  E.eisenstein a 0ℚ ≡ E.eisenstein c d
positiveRayMeetSwapped a c d p q = positiveRayMeet a c d q p

-- Actual analytic continuation and positive-ray crossing producer
-- remain external to this algebraic seam.  Flow injectivity discharges
-- the terminal initial-state equality once the meet is obtained.
module InjectiveMeet {X : Set} (flow : X → E.Eisenstein)
  (injective : ∀ x y → flow x ≡ flow y → x ≡ y) where

  crossingForcesIdentity : (x y : X) (a c d : ℚ) →
    flow x ≡ E.eisenstein a 0ℚ →
    flow y ≡ E.eisenstein c d →
    a ≡ c → a ≡ c - d → x ≡ y
  crossingForcesIdentity x y a c d fx fy p q =
    injective x y (trans fx (trans (positiveRayMeet a c d p q) (sym fy)))
