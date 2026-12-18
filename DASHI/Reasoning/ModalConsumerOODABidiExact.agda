module DASHI.Reasoning.ModalConsumerOODABidiExact where

-- Actual typed endpoint calibration on the two existing modal collision
-- fixtures. Observing a context valuation (not the consumer itself) separates
-- the prior. Both possible outcomes close the consumer; no runtime claim.
open import Agda.Builtin.Bool using (Bool)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (_,_)
open import Data.Empty using (⊥)
import DASHI.Algebra.TetralemmaBridge as T
import DASHI.Algebra.DisagreementFourViewBoundary as Four
open import Agda.Builtin.Bool using (true)
import DASHI.Reasoning.ModalCatuskotiMaskExact as M
import DASHI.Core.BidiResidualApproximationExact as Bidi
import DASHI.Core.FibreRefinementExperimentSelectionBidiExact as Fibre
import DASHI.Core.CostedFibreEliminationChoiceBidiExact as Costed
import DASHI.Core.ActionabilityCostedExperimentChoiceExact as Cost
import DASHI.Core.LeastCostConsumerClosingExperimentBidiExact as Closing
import DASHI.Core.CostedMixedConsumerClosingObservationSearchBidiExact as Mixed
import DASHI.Core.DeliberativeCyberneticLoopBidiExact as Delib
import DASHI.Core.HistoryIndexedProofExperimentActionLoopExact as Loop

readContextOne : M.Fixture → T.TetralemmaPosition
readContextOne M.split = T.affirmation
readContextOne M.conflictEverywhere = T.both

prior : Bidi.ResidualFibre M.Fixture
prior h = M.pool h ≡ Four.assess true true

posterior : T.TetralemmaPosition → Bidi.ResidualFibre M.Fixture
posterior x = Bidi.MeasuredFibre prior readContextOne x

positiveCloses : Bidi.PointIdentifies (posterior T.affirmation) M.modalConsumer
positiveCloses M.split M.split _ _ = refl
positiveCloses M.split M.conflictEverywhere _ (_ , ())
positiveCloses M.conflictEverywhere right (_ , ()) _

negativeCloses : Bidi.PointIdentifies (posterior T.both) M.modalConsumer
negativeCloses M.conflictEverywhere M.conflictEverywhere _ _ = refl
negativeCloses M.conflictEverywhere M.split _ (_ , ())
negativeCloses M.split right (_ , ()) _

data Observation : Set where
  inspectContextOne : Observation

positiveReceipt : Fibre.ExperimentRefinementReceipt {M.Fixture} {Observation} prior
positiveReceipt = Fibre.experiment-refinement-receipt
  inspectContextOne (posterior T.affirmation)
  (Bidi.measurementAlwaysRefinesPrior prior readContextOne T.affirmation)
  Fibre.strictRefinement
  (λ _ → M.conflictEverywhere , refl , λ { (_ , ()) })
  "context one returned affirmation" "synthetic complete two-hypothesis fixture"

negativeReceipt : Fibre.ExperimentRefinementReceipt {M.Fixture} {Observation} prior
negativeReceipt = Fibre.experiment-refinement-receipt
  inspectContextOne (posterior T.both)
  (Bidi.measurementAlwaysRefinesPrior prior readContextOne T.both)
  Fibre.strictRefinement
  (λ _ → M.split , refl , λ { (_ , ()) })
  "context one returned both" "synthetic complete two-hypothesis fixture"

move : Cost.InformationMove
move = Cost.informationMove Cost.takeMeasurement 1
  "read the first indexed context" "unit synthetic cost"
  "calibration only: not external source admission"

positiveCandidate : Closing.ConsumerClosingCandidate {M.Fixture} {Observation} prior M.modalConsumer
positiveCandidate = Closing.consumer-closing-candidate
  (Costed.costed-refinement-candidate positiveReceipt move
    "same coordinate" "synthetic fixture admission") positiveCloses
  "positive posterior closes the modal consumer"

negativeCandidate : Closing.ConsumerClosingCandidate {M.Fixture} {Observation} prior M.modalConsumer
negativeCandidate = Closing.consumer-closing-candidate
  (Costed.costed-refinement-candidate negativeReceipt move
    "same coordinate" "synthetic fixture admission") negativeCloses
  "negative posterior closes the modal consumer"

positiveMixed : Mixed.MixedClosingCandidate {M.Fixture} {Observation} prior M.modalConsumer
positiveMixed = Mixed.instrumentalClosingCandidate positiveCandidate
  (Delib.baseMove Loop.lookMove) 1 "synthetic context observation"

negativeMixed : Mixed.MixedClosingCandidate {M.Fixture} {Observation} prior M.modalConsumer
negativeMixed = Mixed.instrumentalClosingCandidate negativeCandidate
  (Delib.baseMove Loop.lookMove) 1 "synthetic context observation"

livePrior : Loop.LiveResidualFibre
livePrior = Loop.live-residual-fibre M.Fixture prior
  "pooled evidence collision" "modal valuation variability"

lookCandidate : Loop.CandidateMove livePrior
lookCandidate = Loop.candidate-move Loop.lookMove refl
  "inspect context one" "separates both candidate models" "unit synthetic cost"

continueFromPool : Loop.NextControlDecision livePrior
continueFromPool = Loop.continueWith lookCandidate

livePositive : Loop.LiveResidualFibre
livePositive = Loop.live-residual-fibre M.Fixture (posterior T.affirmation)
  "context-one affirmation" "modal valuation variability"

liveNegative : Loop.LiveResidualFibre
liveNegative = Loop.live-residual-fibre M.Fixture (posterior T.both)
  "context-one conflict" "modal valuation variability"

closeAfterPositive : Loop.NextControlDecision livePositive
closeAfterPositive = Loop.closeNow
  (Loop.consumer-closed-at Bool M.modalConsumer positiveCloses "typed positive closure")

closeAfterNegative : Loop.NextControlDecision liveNegative
closeAfterNegative = Loop.closeNow
  (Loop.consumer-closed-at Bool M.modalConsumer negativeCloses "typed negative closure")
