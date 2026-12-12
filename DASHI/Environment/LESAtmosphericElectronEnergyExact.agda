module DASHI.Environment.LESAtmosphericElectronEnergyExact where

open import Agda.Builtin.Equality using (_≡_)
open import Data.Rational using (ℚ; _+_; _-_; _*_; _≤_)
import Data.Rational.Properties as Q
import Data.Rational.Tactic.RingSolver as Ring
import DASHI.Environment.LESAtmosphericDirectionalPhotoExact as Photo
import DASHI.Environment.LESAtmosphericNonlinearPhotoExact as Plasma

-- Extensive moment is transported with the admitted electron population.
-- The same carried energy is removed and added, and field work is not
-- credited twice (neutral heat originally receives it).
transport-moment : ∀ donor receiver carried →
  (donor - carried) + (receiver + carried) ≡ donor + receiver
transport-moment = Ring.solve-∀

redirect-work : ∀ neutral electron work →
  (neutral + work - work) + (electron + work) ≡ neutral + electron + work
redirect-work = Ring.solve-∀

-- Impact ionization draws from electron energy; chemistry and dielectric
-- revision retain separate signed stores.
reaction-moment : ∀ electron chemical revision →
  (electron - (chemical + revision)) + chemical + revision ≡ electron
reaction-moment = Ring.solve-∀

relax-moment : ∀ electron neutral released →
  (electron - released) + (neutral + released) ≡ electron + neutral
relax-moment = Ring.solve-∀

-- Joint harmonic product n*w/(n+w), rather than dividing by n at vacuum.
-- For nonnegative n,n',w with positive denominators the two factors
-- w/(n+w), w/(n'+w) are <=1. Divide the identity by their denominators.
harmonic-density-difference : ∀ n n′ w →
  n * w * (n′ + w) - n′ * w * (n + w) ≡ w * w * (n - n′)
harmonic-density-difference = Ring.solve-∀

harmonic-energy-difference : ∀ n w w′ →
  n * w * (n + w′) - n * w′ * (n + w) ≡ n * n * (w - w′)
harmonic-energy-difference = Ring.solve-∀

-- Ordered reaction cost envelopes, including zero available energy.
-- These implications are the root-set inclusion step; maximal feasible
-- roots and outward-rounded arithmetic require additional qualification.
inner-feasible : ∀ cost upper budget lowerBudget →
  cost ≤ upper → upper ≤ lowerBudget → lowerBudget ≤ budget → cost ≤ budget
inner-feasible cost upper budget lowerBudget a b c = Q.≤-trans a (Q.≤-trans b c)

outer-feasible : ∀ lower cost budget upperBudget →
  lower ≤ cost → cost ≤ budget → budget ≤ upperBudget → lower ≤ upperBudget
outer-feasible lower cost budget upperBudget a b c = Q.≤-trans a (Q.≤-trans b c)

open Photo using (reaction-storage-remainder; arrival-merge; photo-charge; photo-heavy) public
open Plasma using (thermal-ledger; transport-tail; transport-head) public

-- No proof of calibrated rates, full active transport chronology, or moment
-- trajectory stability is asserted by these local identities.
