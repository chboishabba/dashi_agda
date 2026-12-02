module DASHI.Biology.OODAConsumerLearningWeldExact where

open import DASHI.Core.Prelude
import DASHI.Core.HistoryIndexedProofExperimentActionLoopExact as Loop
import DASHI.Core.ConsumerDescentMinimalObserverExact as Descent
import DASHI.Core.ConsumerFibreRepairExact as Repair
import DASHI.Core.ObserverRefinementLatticeExact as Observer
import DASHI.Core.SequentialRelationalExperimentPlannerExact as Experiment
import DASHI.Core.ResidualSalienceSchedulerBidiExact as Scheduler

-- The existing step and route are the address. A route admission is not a
-- proof of the addressed proposition. Timeout is not its negation.
data CheckingResult (P : Set) : Set where
  verified : P → CheckingResult P
  contradicted : (P → ⊥) → CheckingResult P
  inconclusive : CheckingResult P

record AddressedFeedback (step : Loop.CyberneticStep) (P : Set) : Set₁ where
  constructor addressed-feedback
  field
    receipt : Loop.ProofMoveReceipt (Loop.before step)
    sameCandidate : Loop.ProofMoveReceipt.candidate receipt ≡ Loop.move step
    statementReference : String
    result : CheckingResult P

-- The output is a training label, never an authority token.
data LearningLabel : Set where
  positive negative unknown : LearningLabel

label : ∀ {P} → CheckingResult P → LearningLabel
label (verified p) = positive
label (contradicted notP) = negative
label inconclusive = unknown

positiveRequiresProof : ∀ {P} (r : CheckingResult P) → label r ≡ positive → P
positiveRequiresProof (verified p) refl = p
positiveRequiresProof (contradicted notP) ()
positiveRequiresProof inconclusive ()

negativeRequiresRefutation :
  ∀ {P} (r : CheckingResult P) → label r ≡ negative → P → ⊥
negativeRequiresRefutation (verified p) ()
negativeRequiresRefutation (contradicted notP) refl = notP
negativeRequiresRefutation inconclusive ()

-- A successful observation narrows the old live fibre. The evidence must
-- include an actual surviving hypothesis; an empty fibre cannot close a goal.
retainPrior :
  ∀ {H E O : Set} (sys : Experiment.RelationalExperimentSystem H E O)
    (live : H → Set) (e : E) (o : O) (h : H) →
  Experiment.RefineByOutcome sys live e o h → live h
retainPrior sys live e o h = proj₁

retainWitness :
  ∀ {H E O : Set} (sys : Experiment.RelationalExperimentSystem H E O)
    (live : H → Set) (e : E) (o : O) (h : H) →
  live h → Experiment.predicts sys h e o →
  Experiment.RelationalOutcomePossible sys live e o
retainWitness sys live e o h wasLive matches = h , (wasLive , matches)

-- Reverse solve the learning target from the consumer, not from the
-- number of hypotheses. Every sufficient repair must split this witness.
requiredDiscriminator :
  ∀ {H S R C : Set} {observe : H → S} {probe : H → R}
    {consumer : H → C} →
  (w : Descent.ConsumerNonDescentWitness observe consumer) →
  Repair.RefinementRepairs observe probe consumer →
  probe (Descent.left w) ≡ probe (Descent.right w) → ⊥
requiredDiscriminator = Repair.refinementRepairSeparatesWitness

-- All consumer-changing pairs must be separated, not just one example.
separatesAllConflicts :
  ∀ {H R C : Set} {probe : H → R} {consumer : H → C} →
  Descent.ConsumerSufficient probe consumer →
  (x y : H) → (consumer x ≡ consumer y → ⊥) →
  probe x ≡ probe y → ⊥
separatesAllConflicts sufficient x y differs same = differs (sufficient x y same)

-- Finite visual specimen: blockage determines the requested action class;
-- colour is retained as a private residual. Neither class authorises motion.
World : Set
World = Bool × Bool

coarse : World → ⊤
coarse w = tt

clearance : World → Bool
clearance = proj₁

colour : World → Bool
colour = proj₂

collision : Descent.ConsumerNonDescentWitness coarse clearance
collision =
  Descent.consumerNonDescentWitness (false , false) (true , false) refl (λ ())

colourCannotRepair : Repair.RefinementRepairs coarse colour clearance → ⊥
colourCannotRepair repaired = requiredDiscriminator collision repaired refl

clearanceRepairs : Repair.RefinementRepairs coarse clearance clearance
clearanceRepairs = Observer.pairRefinesRight coarse clearance

colourRemainsPrivate : colour (false , false) ≡ colour (false , true) → ⊥
colourRemainsPrivate ()

sameDecisionDifferentWorlds : clearance (false , false) ≡ clearance (false , true)
sameDecisionDifferentWorlds = refl

data Probe : Set where
  colourProbe clearanceProbe : Probe

readProbe : World → Probe → Bool
readProbe w colourProbe = colour w
readProbe w clearanceProbe = clearance w

system : Experiment.RelationalExperimentSystem World Probe Bool
system = Experiment.relationalExperimentSystem
  (λ w p observed → readProbe w p ≡ observed)
  (λ p → 1)
  (λ { colourProbe → "colour"; clearanceProbe → "clearance" })
  (λ { false → "false"; true → "true" })

allLive : World → Set
allLive w = ⊤

clearanceClosure :
  (observed : Bool) (left right : World) →
  Experiment.RefineByOutcome system allLive clearanceProbe observed left →
  Experiment.RefineByOutcome system allLive clearanceProbe observed right →
  clearance left ≡ clearance right
clearanceClosure observed left right l r =
  trans (proj₂ l) (sym (proj₂ r))

clearancePlan : Experiment.SequentialRelationalPlan system clearance allLive
clearancePlan =
  Experiment.runThen clearanceProbe
    (λ observed possible → Experiment.closeRelationalConsumer (clearanceClosure observed))

-- Both colour outcomes retain a pair with opposite consumer values.
colourFalseConflict :
  (Experiment.RefineByOutcome system allLive colourProbe false (false , false)) ×
  (Experiment.RefineByOutcome system allLive colourProbe false (true , false))
colourFalseConflict = (tt , refl) , (tt , refl)

colourTrueConflict :
  (Experiment.RefineByOutcome system allLive colourProbe true (false , true)) ×
  (Experiment.RefineByOutcome system allLive colourProbe true (true , true))
colourTrueConflict = (tt , refl) , (tt , refl)
