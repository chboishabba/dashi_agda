module DASHI.Environment.LESAtmosphericReactivePlasmaExact where

open import Agda.Builtin.Equality using (_≡_)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_)
import Data.Rational.Tactic.RingSolver as ℚRing
open import Relation.Binary.PropositionalEquality using (cong; trans)
import DASHI.Physics.Common.CoarseDynamicsCommutatorExact as Coarse

-- Actual four-channel stoichiometry: ionization, attachment,
-- electron-ion recombination, ion-ion recombination.
-- Signed extents are algebraic; nonnegative admitted physical populations
-- and energy budgets are independent runtime/analytic obligations.
heavy-conserved : ∀ n p a x y z w →
  ((n - x - y + z + w + w) + (p + x - z - w) + (a + y - w))
  ≡ n + p + a
heavy-conserved = ℚRing.solve-∀

charge-conserved : ∀ p e a x y z w →
  (p + x - z - w) - (e + x - y - z) - (a + y - w)
  ≡ p - e - a
charge-conserved = ℚRing.solve-∀

-- Two independent cycle directions: (1,0,1,0), (0,1,-1,1).
-- All four endpoint populations are insensitive to these directions.
neutral-cycle : ∀ x y z w u v →
  0ℚ - (x + u) - (y + v) + (z + u - v) + (w + v) + (w + v)
  ≡ 0ℚ - x - y + z + w + w
neutral-cycle = ℚRing.solve-∀

positive-cycle : ∀ x z w u v →
  (x + u) - (z + u - v) - (w + v) ≡ x - z - w
positive-cycle = ℚRing.solve-∀

electron-cycle : ∀ x y z u v →
  (x + u) - (y + v) - (z + u - v) ≡ x - y - z
electron-cycle = ℚRing.solve-∀

negative-cycle : ∀ y w v →
  (y + v) - (w + v) ≡ y - w
negative-cycle = ℚRing.solve-∀

-- Same signed charge impulse as the original oriented material transfer.
transport-tail : ∀ q a h → q * (a - h) - q * a ≡ 0ℚ - q * h
transport-tail = ℚRing.solve-∀

transport-head : ∀ q a h → q * (a + h) - q * a ≡ q * h
transport-head = ℚRing.solve-∀

-- Division-cleared work at frozen positive Hodge. Passivity additionally
-- requires the admitted impulse to have the field sign and bounded magnitude.
drift-work : ∀ d i →
  d * d - (d - i) * (d - i) ≡ i * (d + (d - i))
drift-work = ℚRing.solve-∀

-- Local thermal account pays both the signed dielectric revision and the
-- chemical storage change; not a constitutive law for either quantity.
thermal-ledger : ∀ heat drift revision chem →
  ((heat + drift - revision - chem) - heat) + revision + chem ≡ drift
thermal-ledger = ℚRing.solve-∀

-- Actual scalar geometric-polynomial extension. Matrix lifting and the
-- operator-norm remainder bound are separate analytic proof obligations.
series-distribute : ∀ x s t →
  (1ℚ - x) * (s + t) ≡ (1ℚ - x) * s + (1ℚ - x) * t
series-distribute = ℚRing.solve-∀

series-tail : ∀ x t →
  (1ℚ - t) + (1ℚ - x) * t ≡ 1ℚ - x * t
series-tail = ℚRing.solve-∀

series-extend : ∀ x s t →
  (1ℚ - x) * s ≡ 1ℚ - t →
  (1ℚ - x) * (s + t) ≡ 1ℚ - x * t
series-extend x s t ih =
  trans (series-distribute x s t)
    (trans (cong (λ y → y + (1ℚ - x) * t) ih) (series-tail x t))

open Coarse using (DefectControlledSquare; neutralResidualImpliesExactAt) public
