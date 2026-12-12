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

-- Consume an independently derived same-window conservation proof.
terminalNetFromSignedBalance :
  (p : Port.MidpointTwoPortWorkWindow) →
  Signed.sameSignedWork
    (Signed.combinedPorts (Signed.netNaturalPort p) (Signed.netControllerPort p))
    (Signed.paidLoadAndLoss p) →
  Signed.sameSignedWork (terminalNet p) (naturalLessLoss p)
terminalNetFromSignedBalance p balance =
  Cycle.trans
    (solve 4
      (λ l c n h → ((l :+ c) :+ (n :+ h)) := ((l :+ h) :+ (n :+ c)))
      refl l co no h)
    (Cycle.trans
      (Bound.sym (balance))
      (Cycle.+-zeroRight (ni + ci)))
  where
    open Port.MidpointTwoPortWorkWindow p renaming
      (usefulWork to l; controllerOutgoing to co; naturalOutgoing to no;
       internalLoss to h; naturalIncident to ni; controllerIncident to ci)

-- Same port theorem, including reversed flow: load - controller net
-- = natural net - heat. No independent global ledger assumed.
terminalNetIsNaturalLessLoss :
  (p : Port.MidpointTwoPortWorkWindow) →
  Port.MidpointTwoPortWorkWindow.initialStored p ≡
    Port.MidpointTwoPortWorkWindow.finalStored p →
  Signed.sameSignedWork (terminalNet p) (naturalLessLoss p)
terminalNetIsNaturalLessLoss p restored =
  terminalNetFromSignedBalance p
    (Signed.originalTwoPortSignedWorkConservation p restored)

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
    (solve 6
      (λ ai ao bi bo ci co → ((ci :+ ai) :+ (co :+ bo)) := ((ai :+ ci) :+ (bo :+ co)))
      refl ai ao bi bo ci co)
    (Cycle.trans (Signed.sameSignedAddCongruenceRight a b c eq)
      (solve 6
        (λ ai ao bi bo ci co → ((bi :+ ci) :+ (ao :+ co)) := ((ci :+ bi) :+ (co :+ ao)))
        refl ai ao bi bo ci co))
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

-- A target is an ordered cross-sum, not an unsigned truncation.
-- It descends to the existing signed work equivalence.
MeetsTarget : Nat → Signed.DirectedSignedWork → Set
MeetsTarget t a =
  Bound._≤_ (t + Signed.DirectedSignedWork.outgoing a)
    (Signed.DirectedSignedWork.incoming a)

targetTransport :
  (t : Nat) (a b : Signed.DirectedSignedWork) →
  Signed.sameSignedWork a b → MeetsTarget t a → MeetsTarget t b
targetTransport t a b eq p =
  cancelRightOrder ao
    (transportLower (swapTail t bo ao)
      (Bound.transportUpper eq (Cycle.+-monotoneRight bo p)))
  where
    open Signed.DirectedSignedWork a renaming (incoming to ai; outgoing to ao)
    open Signed.DirectedSignedWork b renaming (incoming to bi; outgoing to bo)

-- Forward and reverse directions on the actual signed work carrier.
-- This also holds for net-negative natural source or controller ports.
signedTerminalTargetRequiresNaturalPartition :
  (p : Port.MidpointTwoPortWorkWindow) (t : Nat) →
  Port.MidpointTwoPortWorkWindow.initialStored p ≡
    Port.MidpointTwoPortWorkWindow.finalStored p →
  MeetsTarget t (terminalNet p) → MeetsTarget t (naturalLessLoss p)
signedTerminalTargetRequiresNaturalPartition p t restored =
  targetTransport t (terminalNet p) (naturalLessLoss p)
    (terminalNetIsNaturalLessLoss p restored)

signedNaturalPartitionSuffices :
  (p : Port.MidpointTwoPortWorkWindow) (t : Nat) →
  Port.MidpointTwoPortWorkWindow.initialStored p ≡
    Port.MidpointTwoPortWorkWindow.finalStored p →
  MeetsTarget t (naturalLessLoss p) → MeetsTarget t (terminalNet p)
signedNaturalPartitionSuffices p t restored =
  targetTransport t (naturalLessLoss p) (terminalNet p)
    (Signed.sameSignedSymmetric _ _ (terminalNetIsNaturalLessLoss p restored))

-- Endpoint reverse solve for any strictly positive improvement threshold.
-- Passing it for every admissible world and EVERY same-resource passive
-- alternative is a sufficient robust advantage certificate for ONE
-- fixed admissible active policy. Do not swap the quantifier order.
advantageTargetRequiresPartition :
  (a p : Port.MidpointTwoPortWorkWindow) (t : Nat) →
  Port.MidpointTwoPortWorkWindow.initialStored a ≡
    Port.MidpointTwoPortWorkWindow.finalStored a →
  Port.MidpointTwoPortWorkWindow.initialStored p ≡
    Port.MidpointTwoPortWorkWindow.finalStored p →
  MeetsTarget t (signedAdvantage a p) →
  MeetsTarget t (Signed.combinedPorts (naturalLessLoss a)
    (Signed.negativeSignedWork (naturalLessLoss p)))
advantageTargetRequiresPartition a p t ar pr =
  targetTransport t _ _ (advantageIsNaturalPartitionDifference a p ar pr)

partitionSufficesForAdvantageTarget :
  (a p : Port.MidpointTwoPortWorkWindow) (t : Nat) →
  Port.MidpointTwoPortWorkWindow.initialStored a ≡
    Port.MidpointTwoPortWorkWindow.finalStored a →
  Port.MidpointTwoPortWorkWindow.initialStored p ≡
    Port.MidpointTwoPortWorkWindow.finalStored p →
  MeetsTarget t (Signed.combinedPorts (naturalLessLoss a)
    (Signed.negativeSignedWork (naturalLessLoss p))) →
  MeetsTarget t (signedAdvantage a p)
partitionSufficesForAdvantageTarget a p t ar pr =
  targetTransport t _ _
    (Signed.sameSignedSymmetric _ _ (advantageIsNaturalPartitionDifference a p ar pr))

-- Whole-domain conditional proof; the active policy is selected outside
-- the world/passive quantifiers, not supplied per hidden world. Inputs
-- are actual evaluation maps, with physical scope and causality external.
robustFixedPolicyPartitionSuffices :
  {World Passive : Set} →
  (active : World → Port.MidpointTwoPortWorkWindow) →
  (passive : World → Passive → Port.MidpointTwoPortWorkWindow) →
  (t : Nat) →
  (∀ w → Port.MidpointTwoPortWorkWindow.initialStored (active w) ≡
    Port.MidpointTwoPortWorkWindow.finalStored (active w)) →
  (∀ w p → Port.MidpointTwoPortWorkWindow.initialStored (passive w p) ≡
    Port.MidpointTwoPortWorkWindow.finalStored (passive w p)) →
  (∀ w p → MeetsTarget t
    (Signed.combinedPorts (naturalLessLoss (active w))
      (Signed.negativeSignedWork (naturalLessLoss (passive w p))))) →
  ∀ w p → MeetsTarget t (signedAdvantage (active w) (passive w p))
robustFixedPolicyPartitionSuffices active passive t ar pr evidence w p =
  partitionSufficesForAdvantageTarget (active w) (passive w p) t
    (ar w) (pr w p) (evidence w p)

-- Direct indexed finite-volume route: consume the actual mesh
-- cancellation proof, not the duplicate completeBoundaryBalance field.
import DASHI.Physics.Motors.SmithFilsingerIndexedFaceSourceWeldExact as Indexed

indexedTerminalNetIsNaturalLessLoss :
  (b : Weld.SelectedBoundary) (f : Weld.FormalFieldToPort b) →
  Indexed.SameOriginalIndexedFaceAdmission b f →
  Port.MidpointTwoPortWorkWindow.initialStored
    (Weld.FormalFieldToPort.portWindow f) ≡
    Port.MidpointTwoPortWorkWindow.finalStored
      (Weld.FormalFieldToPort.portWindow f) →
  Signed.sameSignedWork (terminalNet (Weld.FormalFieldToPort.portWindow f))
    (naturalLessLoss (Weld.FormalFieldToPort.portWindow f))
indexedTerminalNetIsNaturalLessLoss b f mesh restored =
  terminalNetFromSignedBalance p
    (Signed.signedRawPortBalance ni ci no co i z l h restored
      (Cycle.trans (Indexed.indexedFaceClosesSelectedOriginalPort b f mesh)
        (solve 5
          (λ no co l h z →
            ((no :+ co) :+ (l :+ (h :+ z)))
              := (l :+ (h :+ (no :+ (co :+ z)))))
          refl no co l h z)))
  where
    p = Weld.FormalFieldToPort.portWindow f
    open Port.MidpointTwoPortWorkWindow p renaming
      (naturalIncident to ni; controllerIncident to ci;
       naturalOutgoing to no; controllerOutgoing to co;
       initialStored to i; finalStored to z; usefulWork to l; internalLoss to h)
