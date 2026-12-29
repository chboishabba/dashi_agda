module DASHI.Biology.EmbodiedOODALearningExact where

open import DASHI.Core.Prelude using (_≡_; refl; cong; ⊥)
open import Agda.Builtin.List using (List; []; _∷_)
import DASHI.Core.HistoryIndexedProofExperimentActionLoopExact as OODA
import DASHI.Biology.EmbodiedProofSideStreamExact as Side

-- Johl Brown: learn the checking trajectory, not permanent prover dependence.
-- DASHI: dependent weld of existing OODA and situated proof owners.
-- New learner states cannot manufacture a CheckedAction.

record AddressedStep : Set₂ where
  field
    spine : OODA.HistoryIndexedCyberneticLoop
    fibre : OODA.LiveResidualFibre
    candidate : OODA.CandidateMove fibre
    receipt : OODA.CyberneticStep
    receiptExact : receipt ≡ OODA.step spine fibre candidate
    beforeExact : OODA.before receipt ≡ fibre

data Feedback {W O A : Set} (m : Side.SituatedAction W O A)
    (o : O) (a : A) : Set where
  verified : Side.CheckedAction m o a → Feedback m o a
  refuted : (w : W) → Side.SituatedAction.observe m w ≡ o →
    (Side.SituatedAction.safe m w a → ⊥) → Feedback m o a
  unresolved : Feedback m o a

data Target : Set where
  predictSafe predictUnsafe seekEvidence : Target

targetOf : {W O A : Set} {m : Side.SituatedAction W O A}
  {o : O} {a : A} → Feedback m o a → Target
targetOf (verified _) = predictSafe
targetOf (refuted _ _ _) = predictUnsafe
targetOf unresolved = seekEvidence

-- Feedback contains the real witness; the learning target is a lossy
-- projection. An action can only be paid by a separate situated check.
record Experience {W O A Z : Set} (m : Side.SituatedAction W O A) : Set₂ where
  field
    address : AddressedStep
    orientation : Z
    observed : O
    intended : A
    predicted : Target
    feedback : Feedback m observed intended

refutedCannotExecute : {W O A : Set} {m : Side.SituatedAction W O A}
  {o : O} {a : A} (w : W) →
  Side.SituatedAction.observe m w ≡ o →
  (Side.SituatedAction.safe m w a → ⊥) →
  Side.CheckedAction m o a → ⊥
refutedCannotExecute = Side.counterexampleBlocks

-- A residual asks a real question only when two compatible witnesses
-- differ on the proposed discriminator.
record InquiryWitness {W O R : Set} (observe : W → O)
    (o : O) (discriminate : W → R) : Set where
  field
    left right : W
    leftLive : observe left ≡ o
    rightLive : observe right ≡ o
    separates : discriminate left ≡ discriminate right → ⊥

inquiryCannotFactor : {W O R : Set} {observe : W → O} {o : O}
    {discriminate : W → R} →
    InquiryWitness observe o discriminate →
    (f : O → R) → ((w : W) → discriminate w ≡ f (observe w)) → ⊥
inquiryCannotFactor q f factor =
  InquiryWitness.separates q
    (chain (factor (InquiryWitness.left q))
      (chain (cong f (InquiryWitness.leftLive q))
        (chain (reverse (cong f (InquiryWitness.rightLive q)))
          (reverse (factor (InquiryWitness.right q))))))
  where
  chain : {X : Set} {x y z : X} → x ≡ y → y ≡ z → x ≡ z
  chain refl p = p
  reverse : {X : Set} {x y : X} → x ≡ y → y ≡ x
  reverse refl = refl

-- Native learner implementation must inhabit update with the old
-- evidence still recoverable. The historical log is newest-first.
record RetainedLearning {E S : Set} (update : S → E → S) : Set where
  field
    history : S → List E
    appendExact : (s : S) (e : E) → history (update s e) ≡ e ∷ history s

-- Generalization and actual learning remain empirical obligations.
-- Candidate generation has no authority: an independent held-out
-- evaluator must assess prediction, inquiry and action separately.
record DonorAbsentEvaluation (Input Prediction Outcome : Set) : Set₁ where
  field
    frozenPredict : Input → Prediction
    independentlyObserve : Input → Outcome
    score : Prediction → Outcome → Set
    heldOut : Input → Set
    paid : (i : Input) → heldOut i → score (frozenPredict i) (independentlyObserve i)
