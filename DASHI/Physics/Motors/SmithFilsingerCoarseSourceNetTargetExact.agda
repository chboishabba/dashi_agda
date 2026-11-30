module DASHI.Physics.Motors.SmithFilsingerCoarseSourceNetTargetExact where

-- Reuse the existing restored-cycle energy cap. Quantized nonnegative
-- work only. A target after paying controller cannot exceed admitted
-- natural work; no physical source or orbit is inhabited by this theorem.

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Relation.Binary.PropositionalEquality using (subst)
import DASHI.Physics.Motors.Circuit36927RecoveryEnergyBoundExact as Bound
import DASHI.Physics.Motors.SmithFilsingerReplenishedCycleCapExact as Cycle

cancelLeftOrder : (c : Nat) {a b : Nat} →
  Bound._≤_ (c + a) (c + b) → Bound._≤_ a b
cancelLeftOrder zero p = p
cancelLeftOrder (suc c) (Bound.s≤s p) = cancelLeftOrder c p

cancelRightOrder : (c : Nat) {a b : Nat} →
  Bound._≤_ (a + c) (b + c) → Bound._≤_ a b
cancelRightOrder c {a} {b} p =
  cancelLeftOrder c
    (Bound.transportUpper (Cycle.+-comm b c)
      (subst (λ x → Bound._≤_ x (b + c)) (Cycle.+-comm a c) p))

netTargetBelowAdmittedSource :
  (r : Cycle.AdmittedSourceCapCycle) (target : Nat) →
  Bound._≤_ (target + Cycle.RepeatableSourceCycle.controllerWork
    (Cycle.AdmittedSourceCapCycle.repeatable r))
    (Cycle.RepeatableSourceCycle.usefulLoadWork
    (Cycle.AdmittedSourceCapCycle.repeatable r)) →
  Bound._≤_ target (Cycle.AdmittedSourceCapCycle.independentlyAdmittedNaturalCap r)
netTargetBelowAdmittedSource r target p =
  cancelRightOrder (Cycle.RepeatableSourceCycle.controllerWork
    (Cycle.AdmittedSourceCapCycle.repeatable r))
    (Cycle.≤-trans p (Cycle.replenishedLoadBelowNaturalCapPlusController r))

-- Separate orbit/spin/plasma work only after external physical proof that
-- they are disjoint crossings of the SAME boundary. This equality is
-- arithmetic accounting, not a proof of independent source mechanisms.
record SelectedDisjointFunding (r : Cycle.AdmittedSourceCapCycle) : Set where
  field
    plasma orbital spin other : Nat
    fundingSum : Cycle.AdmittedSourceCapCycle.independentlyAdmittedNaturalCap r
      ≡ plasma + (orbital + (spin + other))

targetBelowSelectedFunding :
  (r : Cycle.AdmittedSourceCapCycle) (f : SelectedDisjointFunding r) (target : Nat) →
  Bound._≤_ (target + Cycle.RepeatableSourceCycle.controllerWork
    (Cycle.AdmittedSourceCapCycle.repeatable r))
    (Cycle.RepeatableSourceCycle.usefulLoadWork
    (Cycle.AdmittedSourceCapCycle.repeatable r)) →
  Bound._≤_ target (SelectedDisjointFunding.plasma f +
    (SelectedDisjointFunding.orbital f +
    (SelectedDisjointFunding.spin f + SelectedDisjointFunding.other f)))
targetBelowSelectedFunding r f target p =
  Bound.transportUpper (SelectedDisjointFunding.fundingSum f)
    (netTargetBelowAdmittedSource r target p)
