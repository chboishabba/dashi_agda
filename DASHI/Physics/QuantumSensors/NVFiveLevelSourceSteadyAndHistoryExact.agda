module DASHI.Physics.QuantumSensors.NVFiveLevelSourceSteadyAndHistoryExact where

-- Reuse the original five-level population generator, not a new rate model.
-- Homogeneous stationary weights, exact source/sink balance, explicit
-- normalization and finite population history. Laboratory spectroscopy.
-- Nonnegative rates, time-step bounds, uniqueness and calibrated optical
-- coefficients are independent physical obligations.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_; _-_)
open import Data.Rational.Tactic.RingSolver using (solve)
open import Relation.Binary.PropositionalEquality using (cong; trans; sym)
import DASHI.Physics.QuantumSensors.NVFiveLevelOpticalMasterExact as O
import DASHI.Physics.QuantumSensors.NVCayleyFullHamiltonianStepExact as C
import DASHI.Physics.QuantumSensors.NVTransversePreparationExact as Q

decay0 decay1 shelfDecay : O.Rates → ℚ
decay0 r = O.fluorescence0 r + O.isc0 r
decay1 r = O.fluorescence1 r + O.isc1 r
shelfDecay r = O.shelfTo0 r + O.shelfTo1 r

flow0 flow1 : O.Rates → ℚ
flow0 r = O.microwave r * decay1 r * shelfDecay r +
  O.shelfTo0 r * O.isc1 r * O.pump r
flow1 r = O.microwave r * decay0 r * shelfDecay r +
  O.shelfTo1 r * O.isc0 r * O.pump r

weights : O.Rates → O.Populations
weights r = O.populations
  (shelfDecay r * decay0 r * flow0 r)
  (shelfDecay r * decay1 r * flow1 r)
  (shelfDecay r * O.pump r * flow0 r)
  (shelfDecay r * O.pump r * flow1 r)
  (O.pump r * (O.isc0 r * flow0 r + O.isc1 r * flow1 r))

balance0 : (r : O.Rates) → O.g0 (O.derivative r (weights r)) ≡ 0ℚ
balance0 (O.rates p w f0 f1 i0 i1 s0 s1) =
  solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ [])

balance1 : (r : O.Rates) → O.g1 (O.derivative r (weights r)) ≡ 0ℚ
balance1 (O.rates p w f0 f1 i0 i1 s0 s1) =
  solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ [])

balance2 : (r : O.Rates) → O.e0 (O.derivative r (weights r)) ≡ 0ℚ
balance2 (O.rates p w f0 f1 i0 i1 s0 s1) =
  solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ [])

balance3 : (r : O.Rates) → O.e1 (O.derivative r (weights r)) ≡ 0ℚ
balance3 (O.rates p w f0 f1 i0 i1 s0 s1) =
  solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ [])

balance4 : (r : O.Rates) → O.s (O.derivative r (weights r)) ≡ 0ℚ
balance4 (O.rates p w f0 f1 i0 i1 s0 s1) =
  solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ [])

scale : ℚ → O.Populations → O.Populations
scale a p = O.populations (a * O.g0 p) (a * O.g1 p)
  (a * O.e0 p) (a * O.e1 p) (a * O.s p)

massScale : (a : ℚ) (p : O.Populations) →
  O.totalMass (scale a p) ≡ a * O.totalMass p
massScale a (O.populations p q x y z) = solve (a ∷ p ∷ q ∷ x ∷ y ∷ z ∷ [])

normalizer : O.Rates → ℚ
normalizer r = O.totalMass (weights r)

steady : O.Rates → ℚ → O.Populations
steady r inverse = scale inverse (weights r)

steadyMass : (r : O.Rates) (inverse : ℚ) →
  inverse * normalizer r ≡ 1ℚ → O.totalMass (steady r inverse) ≡ 1ℚ
steadyMass r inverse h = trans (massScale inverse (weights r)) h

linear0 : (r : O.Rates) (a : ℚ) (p : O.Populations) →
  O.g0 (O.derivative r (scale a p)) ≡ a * O.g0 (O.derivative r p)
linear0 (O.rates p w f0 f1 i0 i1 s0 s1) a (O.populations b c d e f) =
  solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ [])

steadyBalance0 : (r : O.Rates) (a : ℚ) → O.g0 (O.derivative r (steady r a)) ≡ 0ℚ
steadyBalance0 r a = trans (linear0 r a (weights r))
  (trans (cong (λ v → a * v) (balance0 r)) (solve (a ∷ [])))

linear1 : (r : O.Rates) (a : ℚ) (p : O.Populations) →
  O.g1 (O.derivative r (scale a p)) ≡ a * O.g1 (O.derivative r p)
linear1 (O.rates p w f0 f1 i0 i1 s0 s1) a (O.populations b c d e f) =
  solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ [])

steadyBalance1 : (r : O.Rates) (a : ℚ) → O.g1 (O.derivative r (steady r a)) ≡ 0ℚ
steadyBalance1 r a = trans (linear1 r a (weights r))
  (trans (cong (λ v → a * v) (balance1 r)) (solve (a ∷ [])))

linear2 : (r : O.Rates) (a : ℚ) (p : O.Populations) →
  O.e0 (O.derivative r (scale a p)) ≡ a * O.e0 (O.derivative r p)
linear2 (O.rates p w f0 f1 i0 i1 s0 s1) a (O.populations b c d e f) =
  solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ [])

steadyBalance2 : (r : O.Rates) (a : ℚ) → O.e0 (O.derivative r (steady r a)) ≡ 0ℚ
steadyBalance2 r a = trans (linear2 r a (weights r))
  (trans (cong (λ v → a * v) (balance2 r)) (solve (a ∷ [])))

linear3 : (r : O.Rates) (a : ℚ) (p : O.Populations) →
  O.e1 (O.derivative r (scale a p)) ≡ a * O.e1 (O.derivative r p)
linear3 (O.rates p w f0 f1 i0 i1 s0 s1) a (O.populations b c d e f) =
  solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ [])

steadyBalance3 : (r : O.Rates) (a : ℚ) → O.e1 (O.derivative r (steady r a)) ≡ 0ℚ
steadyBalance3 r a = trans (linear3 r a (weights r))
  (trans (cong (λ v → a * v) (balance3 r)) (solve (a ∷ [])))

linear4 : (r : O.Rates) (a : ℚ) (p : O.Populations) →
  O.s (O.derivative r (scale a p)) ≡ a * O.s (O.derivative r p)
linear4 (O.rates p w f0 f1 i0 i1 s0 s1) a (O.populations b c d e f) =
  solve (p ∷ w ∷ f0 ∷ f1 ∷ i0 ∷ i1 ∷ s0 ∷ s1 ∷ a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ [])

steadyBalance4 : (r : O.Rates) (a : ℚ) → O.s (O.derivative r (steady r a)) ≡ 0ℚ
steadyBalance4 r a = trans (linear4 r a (weights r))
  (trans (cong (λ v → a * v) (balance4 r)) (solve (a ∷ [])))

-- Exact algebraic finite Euler population step. This is not the
-- continuous-time exponential and positivity needs a step restriction.
advance : O.Rates → ℚ → O.Populations → O.Populations
advance r dt p = O.populations
  (O.g0 p + dt * O.g0 d) (O.g1 p + dt * O.g1 d)
  (O.e0 p + dt * O.e0 d) (O.e1 p + dt * O.e1 d)
  (O.s p + dt * O.s d)
  where d = O.derivative r p

advanceMass : (r : O.Rates) (dt : ℚ) (p : O.Populations) →
  O.totalMass (advance r dt p) ≡ O.totalMass p
advanceMass r dt p =
  trans (expand p (O.derivative r p) dt)
    (trans (cong (λ x → O.totalMass p + dt * x)
      (O.massConservedInfinitesimally r p))
      (solve (O.totalMass p ∷ dt ∷ [])))
  where
  expand : (p d : O.Populations) (t : ℚ) →
    O.totalMass (O.populations
      (O.g0 p + t * O.g0 d) (O.g1 p + t * O.g1 d)
      (O.e0 p + t * O.e0 d) (O.e1 p + t * O.e1 d) (O.s p + t * O.s d))
    ≡ O.totalMass p + t * O.totalMass d
  expand (O.populations a b c d e) (O.populations f g h i j) t =
    solve (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ i ∷ j ∷ t ∷ [])

record Interval : Set where
  constructor interval
  field
    rates : O.Rates
    duration : ℚ
open Interval

history : List Interval → O.Populations → O.Populations
history [] p = p
history (i ∷ is) p = history is (advance (rates i) (duration i) p)

historyMass : (is : List Interval) (p : O.Populations) →
  O.totalMass (history is p) ≡ O.totalMass p
historyMass [] p = refl
historyMass (i ∷ is) p =
  trans (historyMass is (advance (rates i) (duration i) p))
    (advanceMass (rates i) (duration i) p)

-- The explicit dephased, ground-only preparation bridge. It consumes
-- the same three complex amplitudes; no new population is guessed.
-- Optical rate dynamics subsequently discard +/- phase and population
-- distinction; this is a declared coarse consumer, not a Lindblad proof.
prepare : C.State → O.Populations
prepare x = O.populations (Q.modulusSquared (C.neutral x))
  (Q.modulusSquared (C.plus x) + Q.modulusSquared (C.minus x)) 0ℚ 0ℚ 0ℚ

prepareMass : (x : C.State) → O.totalMass (prepare x) ≡ C.norm x
prepareMass x = solve
  (Q.modulusSquared (C.neutral x) ∷ Q.modulusSquared (C.plus x) ∷
   Q.modulusSquared (C.minus x) ∷ [])

preparedHistoryMass : (is : List Interval) (x : C.State) →
  O.totalMass (history is (prepare x)) ≡ C.norm x
preparedHistoryMass is x = trans (historyMass is (prepare x)) (prepareMass x)

photonAfterHistory : O.PhotonCollection → O.Rates → List Interval → C.State → ℚ
photonAfterHistory d r is x = O.expectedPhotonRate d r (history is (prepare x))
