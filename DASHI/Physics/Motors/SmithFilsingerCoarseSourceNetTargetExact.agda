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

-- Whole P0 cut: loss-inclusive reverse target, signed source/terminal
-- equivalence and active/passive contrast. Reuse original owners; no
-- physical state, source amplitude, continuum discretization or control
-- policy is postulated. Quantized work is NOT exact real work in general.
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:=_)
import DASHI.Physics.Motors.SmithFilsingerMidpointPhaseWorkExact as Port
import DASHI.Physics.Motors.SmithFilsingerSignedBoundaryGroupCompletionExact as Signed
import DASHI.Physics.Motors.SmithFilsingerSourceMaxwellBoundaryWeldExact as Weld

transportLower : {a b c : Nat} → a ≡ b → Bound._≤_ b c → Bound._≤_ a c
transportLower refl p = p

swapTail : (a b c : Nat) → (a + b) + c ≡ (a + c) + b
swapTail a b c = solve 3 (λ x y z → ((x :+ y) :+ z) := ((x :+ z) :+ y)) refl a b c

-- Necessary AND sufficient target condition on the already admitted
-- same restored cycle: controller cancels, unavoidable losses do not.
targetRequiresNaturalAndLoss :
  (r : Cycle.RepeatableSourceCycle) (t : Nat) →
  Bound._≤_ (t + Cycle.RepeatableSourceCycle.controllerWork r)
    (Cycle.RepeatableSourceCycle.usefulLoadWork r) →
  Bound._≤_ (t + Cycle.RepeatableSourceCycle.allHeatAndOutgoing r)
    (Cycle.RepeatableSourceCycle.naturalSourceWork r)
targetRequiresNaturalAndLoss r t p =
  cancelRightOrder c
    (transportLower (swapTail t h c)
      (Bound.transportUpper (Bound.sym (Cycle.workPaidAfterStorageReturns r))
        (Cycle.+-monotoneRight h p)))
  where
    open Cycle.RepeatableSourceCycle r renaming
      (controllerWork to c; allHeatAndOutgoing to h)

naturalAndLossSufficeForTarget :
  (r : Cycle.RepeatableSourceCycle) (t : Nat) →
  Bound._≤_ (t + Cycle.RepeatableSourceCycle.allHeatAndOutgoing r)
    (Cycle.RepeatableSourceCycle.naturalSourceWork r) →
  Bound._≤_ (t + Cycle.RepeatableSourceCycle.controllerWork r)
    (Cycle.RepeatableSourceCycle.usefulLoadWork r)
naturalAndLossSufficeForTarget r t p =
  cancelRightOrder h
    (transportLower (swapTail t c h)
      (Bound.transportUpper (Cycle.workPaidAfterStorageReturns r)
        (Cycle.+-monotoneRight c p)))
  where
    open Cycle.RepeatableSourceCycle r renaming
      (controllerWork to c; allHeatAndOutgoing to h)

targetAndLossBelowIndependentCap :
  (r : Cycle.AdmittedSourceCapCycle) (t : Nat) →
  Bound._≤_ (t + Cycle.RepeatableSourceCycle.controllerWork
    (Cycle.AdmittedSourceCapCycle.repeatable r))
    (Cycle.RepeatableSourceCycle.usefulLoadWork
      (Cycle.AdmittedSourceCapCycle.repeatable r)) →
  Bound._≤_ (t + Cycle.RepeatableSourceCycle.allHeatAndOutgoing
    (Cycle.AdmittedSourceCapCycle.repeatable r))
    (Cycle.AdmittedSourceCapCycle.independentlyAdmittedNaturalCap r)
targetAndLossBelowIndependentCap r t p =
  Cycle.≤-trans
    (targetRequiresNaturalAndLoss (Cycle.AdmittedSourceCapCycle.repeatable r) t p)
    (Cycle.naturalInputUnderAdmittedCap r)

-- Do not truncate environmental or controller net work at zero.
-- Net useful export after NET controller work; any upstream parasitic,
-- gross-supply inefficiency or recovery loss must be included separately
-- at the chosen actual system boundary before a physical net claim.
terminalNet : Port.MidpointTwoPortWorkWindow → Signed.DirectedSignedWork
terminalNet p = Signed.directedSignedWork
  (Port.MidpointTwoPortWorkWindow.usefulWork p +
    Port.MidpointTwoPortWorkWindow.controllerOutgoing p)
  (Port.MidpointTwoPortWorkWindow.controllerIncident p)

naturalLessLoss : Port.MidpointTwoPortWorkWindow → Signed.DirectedSignedWork
naturalLessLoss p = Signed.directedSignedWork
  (Port.MidpointTwoPortWorkWindow.naturalIncident p)
  (Port.MidpointTwoPortWorkWindow.naturalOutgoing p +
    Port.MidpointTwoPortWorkWindow.internalLoss p)

-- Same port theorem, including reversed flow: load - controller net
-- = natural net - heat. No independent global ledger assumed.
terminalNetIsNaturalLessLoss :
  (p : Port.MidpointTwoPortWorkWindow) →
  Port.MidpointTwoPortWorkWindow.initialStored p ≡
    Port.MidpointTwoPortWorkWindow.finalStored p →
  Signed.sameSignedWork (terminalNet p) (naturalLessLoss p)
terminalNetIsNaturalLessLoss p restored =
  Cycle.trans
    (solve 4
      (λ l c n h → ((l :+ c) :+ (n :+ h)) := ((l :+ h) :+ (n :+ c)))
      refl l co no h)
    (Cycle.trans
      (Bound.sym (Signed.originalTwoPortSignedWorkConservation p restored))
      (Cycle.+-zeroRight (ni + ci)))
  where
    open Port.MidpointTwoPortWorkWindow p renaming
      (usefulWork to l; controllerOutgoing to co; naturalOutgoing to no;
       internalLoss to h; naturalIncident to ni; controllerIncident to ci)

-- A selected original port uses the same historical provenance and same
-- port restoration proof. This is not a second source admission.
selectedTerminalNetIsNaturalLessLoss :
  (b : Weld.SelectedBoundary) (f : Weld.FormalFieldToPort b)
  (w : Weld.SignedSourceCycleWeld b f) →
  Signed.sameSignedWork (terminalNet (Weld.FormalFieldToPort.portWindow f))
    (naturalLessLoss (Weld.FormalFieldToPort.portWindow f))
selectedTerminalNetIsNaturalLessLoss b f w =
  terminalNetIsNaturalLessLoss (Weld.FormalFieldToPort.portWindow f)
    (Weld.SignedSourceCycleWeld.sameOriginalStoreReturns w)

-- Two actual restored windows: exact signed advantage identity.
-- The physical comparison ALSO requires independently common exterior
-- source history, resource domain, clock and calibration. These are not
-- inferred from the algebra or from shared original provenance.
signedAdvantage : Port.MidpointTwoPortWorkWindow →
  Port.MidpointTwoPortWorkWindow → Signed.DirectedSignedWork
signedAdvantage a p =
  Signed.combinedPorts (terminalNet a) (Signed.negativeSignedWork (terminalNet p))

negativeCongruence :
  (a b : Signed.DirectedSignedWork) → Signed.sameSignedWork a b →
  Signed.sameSignedWork (Signed.negativeSignedWork a) (Signed.negativeSignedWork b)
negativeCongruence a b eq =
  Cycle.trans (Cycle.+-comm ao bi)
    (Cycle.trans (Bound.sym eq) (Cycle.+-comm ai bo))
  where
    open Signed.DirectedSignedWork a renaming (incoming to ai; outgoing to ao)
    open Signed.DirectedSignedWork b renaming (incoming to bi; outgoing to bo)

-- Left addition congruence follows by commuting each Nat component.
addCongruenceLeft :
  (a b c : Signed.DirectedSignedWork) → Signed.sameSignedWork a b →
  Signed.sameSignedWork (Signed.combinedPorts c a) (Signed.combinedPorts c b)
addCongruenceLeft a b c eq =
  Cycle.trans
    (solve 4
      (λ ai ao bi bo → ((ci :+ ai) :+ (co :+ bo)) := ((ai :+ ci) :+ (bo :+ co)))
      refl ai ao bi bo)
    (Cycle.trans (Signed.sameSignedAddCongruenceRight a b c eq)
      (solve 4
        (λ ai ao bi bo → ((bi :+ ci) :+ (ao :+ co)) := ((ci :+ bi) :+ (co :+ ao)))
        refl ai ao bi bo))
  where
    open Signed.DirectedSignedWork a renaming (incoming to ai; outgoing to ao)
    open Signed.DirectedSignedWork b renaming (incoming to bi; outgoing to bo)
    open Signed.DirectedSignedWork c renaming (incoming to ci; outgoing to co)

advantageIsNaturalPartitionDifference :
  (a p : Port.MidpointTwoPortWorkWindow) →
  Port.MidpointTwoPortWorkWindow.initialStored a ≡
    Port.MidpointTwoPortWorkWindow.finalStored a →
  Port.MidpointTwoPortWorkWindow.initialStored p ≡
    Port.MidpointTwoPortWorkWindow.finalStored p →
  Signed.sameSignedWork (signedAdvantage a p)
    (Signed.combinedPorts (naturalLessLoss a)
      (Signed.negativeSignedWork (naturalLessLoss p)))
advantageIsNaturalPartitionDifference a p ar pr =
  Signed.sameSignedTransitive _ _ _
    (Signed.sameSignedAddCongruenceRight (terminalNet a) (naturalLessLoss a)
      (Signed.negativeSignedWork (terminalNet p))
      (terminalNetIsNaturalLessLoss a ar))
    (addCongruenceLeft (Signed.negativeSignedWork (terminalNet p))
      (Signed.negativeSignedWork (naturalLessLoss p)) (naturalLessLoss a)
      (negativeCongruence (terminalNet p) (naturalLessLoss p)
        (terminalNetIsNaturalLessLoss p pr)))

-- Reuse existing original negative control: net output is minus one,
-- represented without illegal Nat subtraction.
driverOnlyNetNegative :
  Signed.sameSignedWork (terminalNet Port.driverOnlyCanRadiateIntoEnvironment)
    (Signed.directedSignedWork 0 1)
driverOnlyNetNegative = refl
