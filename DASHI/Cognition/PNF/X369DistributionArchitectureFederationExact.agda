module DASHI.Cognition.PNF.X369DistributionArchitectureFederationExact where

-- Original Leech-LILA: Anatolii Kornienko, DOI 10.5281/zenodo.18784424.
-- DASHI categorical architecture federation. This is a structural
-- composition result, not fitted neural or GPU semantic equivalence.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥)
import DASHI.Cognition.PNF.X369InputIndexedFutureConsumerExact as F

-- One retained consumer exposes both readouts and their gate.
-- Neither output equality nor a shared code number implies that
-- the gate or the successor state factors through the same code.
module Federation (Input State Code Target : Set)
  (step : Input → State → State)
  (encode : State → Code)
  (old new : Input → State → Target)
  (enabled : Input → State → Bool)
  where

  select : Bool → Target → Target → Target
  select true a b = b
  select false a b = a

  observe : Input → State → Target
  observe u s = select (enabled u s) (old u s) (new u s)

  preserveOld : (u : Input) (s : State) →
    enabled u s ≡ false → observe u s ≡ old u s
  preserveOld u s eq rewrite eq = refl

  chosenStable :
    ((u : Input) (a b : State) → encode a ≡ encode b →
      enabled u a ≡ enabled u b) →
    ((u : Input) (a b : State) → encode a ≡ encode b →
      old u a ≡ old u b) →
    ((u : Input) (a b : State) → encode a ≡ encode b →
      new u a ≡ new u b) →
    (u : Input) (a b : State) → encode a ≡ encode b →
    observe u a ≡ observe u b
  chosenStable gateStable oldStable newStable u a b same
    rewrite gateStable u a b same | oldStable u a b same |
            newStable u a b same = refl

  -- BIDI receipt: the forward update and each backward readout,
  -- including the routing decision, must descend on the SAME code.
  futureFederation :
    ((u : Input) (a b : State) → encode a ≡ encode b →
      enabled u a ≡ enabled u b) →
    ((u : Input) (a b : State) → encode a ≡ encode b →
      old u a ≡ old u b) →
    ((u : Input) (a b : State) → encode a ≡ encode b →
      new u a ≡ new u b) →
    ((u : Input) (a b : State) → encode a ≡ encode b →
      encode (step u a) ≡ encode (step u b)) →
    (inputs : List Input) (a b : State) → encode a ≡ encode b →
    F.trace step observe inputs a ≡ F.trace step observe inputs b
  futureFederation g o n t =
    F.inputIndexedTraceDescent step observe encode (chosenStable g o n) t

-- Finite witness: equal pooled observation does not establish equal
-- addressed memory or equal future output. Existing future-separation
-- theorem is reused, not replaced by a claim about model quality.
data Bit : Set where
  low high : Bit

data Unit : Set where
  tick : Unit

pooled : Bit → Unit
pooled _ = tick

readSlot : Unit → Bit → Bit
readSlot _ b = b

stepSlot : Unit → Bit → Bit
stepSlot _ b = b

distinct : low ≡ high → ⊥
distinct ()

collision : pooled low ≡ pooled high
collision = refl

separation : F.trace stepSlot readSlot (tick ∷ []) low ≡
             F.trace stepSlot readSlot (tick ∷ []) high → ⊥
separation equal = distinct (F.consHead equal)

pooledNotFutureSufficient :
  ((a b : Bit) → pooled a ≡ pooled b →
    F.TraceEquivalent stepSlot readSlot a b) → ⊥
pooledNotFutureSufficient =
  F.futureSeparationRefutesCodec stepSlot readSlot pooled low high
    collision (tick ∷ []) separation

------------------------------------------------------------------------
-- Autoregressive continuation: explicit committed/speculative reuse.
-- This is a finite transition identity, not a claim of semantic coherence.
------------------------------------------------------------------------
open import Agda.Builtin.Nat using (Nat; zero; suc)
import DASHI.Cognition.PNF.PNFEvidenceHyperformalism as PNF
import DASHI.Reasoning.TypedHyperfabricCore as HF

module Trajectory (State Token : Set)
  (advance : State → Token → State)
  (readout : State → Token) where

  replay : State → List Token → State
  replay s [] = s
  replay s (y ∷ ys) = replay (advance s y) ys

  future : Nat → State → List Token
  future zero s = []
  future (suc n) s = readout s ∷ future n (advance s (readout s))

  endpoint : Nat → State → State
  endpoint zero s = s
  endpoint (suc n) s = endpoint n (advance s (readout s))

  futureReplay : (n : Nat) (s : State) →
    replay s (future n s) ≡ endpoint n s
  futureReplay zero s = refl
  futureReplay (suc n) s = futureReplay n (advance s (readout s))

  candidatePath : Nat → State → Token → List Token
  candidatePath n s y = y ∷ future n (advance s y)

  candidateEndpoint : (n : Nat) (s : State) (y : Token) →
    replay s (candidatePath n s y) ≡ endpoint n (advance s y)
  candidateEndpoint n s y = futureReplay n (advance s y)

-- A structural support observation is not a refutation of an unobserved
-- candidate. A semantic promotion requires a compatible section of the
-- canonical PNF fabric rather than equality of lexical support scores.
data StructuralEvidence (Witness : Set) : Set where
  unresolved : StructuralEvidence Witness
  observed : Witness → StructuralEvidence Witness

import DASHI.Core.PossibilityAccessibilitySupport as Axes

-- The original source owner supplies the candidate's vertex and stalk
-- realization. A compatible section alone cannot choose an unrelated
-- candidate. These obligations are deliberately not inferred from counts,
-- MP outliers or existence of an arbitrary global section.
record SemanticSectionAttachment
  {Vertex Edge Candidate : Set}
  (carrier : PNF.PNFEvidenceHyperformalism Vertex Edge Candidate)
  (candidateVertex : Candidate → Vertex)
  (candidateValue : (c : Candidate) →
    HF.vertexStalk (PNF.fabric carrier) (candidateVertex c)) : Set₁ where
  field
    section : HF.GlobalSection (PNF.fabric carrier)
    selectedCandidate : Candidate
    sourceCandidateRealization :
      HF.vertexValue section (candidateVertex selectedCandidate)
      ≡ candidateValue selectedCandidate
    candidateAxes :
      Axes.CandidateAxisWitness (PNF.accessibility carrier) selectedCandidate

-- The witness is only as authoritative as the producer-owned candidate
-- coordinates and axes. It does not grant world identity or H9 authority.
-- Every incident edge must agree with the selected candidate realization.
module CandidateAgreement
  {Vertex Edge Candidate : Set}
  {carrier : PNF.PNFEvidenceHyperformalism Vertex Edge Candidate}
  {candidateVertex : Candidate → Vertex}
  {candidateValue : (c : Candidate) →
    HF.vertexStalk (PNF.fabric carrier) (candidateVertex c)}
  (attachment : SemanticSectionAttachment carrier candidateVertex candidateValue)
  where

  open SemanticSectionAttachment attachment

  transportAgreement : {A B : Set} (f : A → B) {x y : A} {z : B} →
    x ≡ y → f x ≡ z → f y ≡ z
  transportAgreement f refl proof = proof

  candidateEdgeAgreement : (edge : Edge) →
    (membership : HF.incidence (PNF.fabric carrier)
      (candidateVertex selectedCandidate) edge) →
    HF.restrict (PNF.fabric carrier) membership (candidateValue selectedCandidate)
    ≡ HF.edgeValue section edge
  candidateEdgeAgreement edge membership =
    transportAgreement (HF.restrict (PNF.fabric carrier) membership)
      sourceCandidateRealization (HF.compatible section membership)

------------------------------------------------------------------------
-- Exact adaptive-read restriction for a single fixed executable consumer.
-- Unlike static linear tail bounds, this also covers nonlinear branching:
-- an unchanged read on the OLD adaptive path forces the same continuation.
-- A changed base model/program is NOT admitted by this certificate.
------------------------------------------------------------------------
module FixedConsumerTrial (Key Value Result : Set) where

  data QueryProgram : Nat → Set where
    finish : ∀ {n} → Result → QueryProgram n
    read : ∀ {n} → Key → (Value → QueryProgram n) → QueryProgram (suc n)

  evaluate : ∀ {n} → (Key → Value) → QueryProgram n → Result
  evaluate env (finish result) = result
  evaluate env (read k next) = evaluate env (next (env k))

  ReadsAgree : ∀ {n} → (Key → Value) → (Key → Value) →
    QueryProgram n → Set
  ReadsAgree old new (finish _) = Unit
  ReadsAgree old new (read k next) =
    (old k ≡ new k) × ReadsAgree old new (next (old k))

  -- No equality of unopened coordinates is required. The query program,
  -- original prompt, policy mode and all non-rank dependencies are fixed.
  adaptiveReadSufficiency : ∀ {n} (old new : Key → Value)
    (program : QueryProgram n) →
    ReadsAgree old new program →
    evaluate old program ≡ evaluate new program
  adaptiveReadSufficiency old new (finish _) agreement = refl
  adaptiveReadSufficiency old new (read k next) (same , tail)
    rewrite same = adaptiveReadSufficiency old new (next (new k)) tail

  -- The persisted receipt retains the values on the whole adaptive
  -- path, not merely the result. A successful reuse preserves the
  -- dependency trace itself, so the new receipt can be reopened again.
  observations : ∀ {n} → (Key → Value) → QueryProgram n → List (Key × Value)
  observations env (finish _) = []
  observations env (read k next) =
    (k , env k) ∷ observations env (next (env k))

  adaptiveTraceSufficiency : ∀ {n} (old new : Key → Value)
    (program : QueryProgram n) →
    ReadsAgree old new program →
    observations old program ≡ observations new program
  adaptiveTraceSufficiency old new (finish _) agreement = refl
  adaptiveTraceSufficiency old new (read k next) (same , tail)
    rewrite same | adaptiveTraceSufficiency old new (next (new k)) tail = refl

  generationReuse : ∀ {n} (old middle new : Key → Value)
    (program : QueryProgram n) →
    ReadsAgree old middle program →
    ReadsAgree middle new program →
    evaluate old program ≡ evaluate new program
  generationReuse old middle new program first second
    rewrite adaptiveReadSufficiency old middle program first =
      adaptiveReadSufficiency middle new program second

module RankReadExample where
  open FixedConsumerTrial Bit Bit Bit

  oldRank newRank : Bit → Bit
  oldRank low = low
  oldRank high = low
  newRank low = low
  newRank high = high

  selectedTrial : QueryProgram (suc zero)
  selectedTrial = read low (λ v → finish v)

  retainedAgreement : ReadsAgree oldRank newRank selectedTrial
  retainedAgreement = refl , tick

  unchangedTrialDespiteUnopenedChange :
    evaluate oldRank selectedTrial ≡ evaluate newRank selectedTrial
  unchangedTrialDespiteUnopenedChange =
    adaptiveReadSufficiency oldRank newRank selectedTrial retainedAgreement

------------------------------------------------------------------------
-- Causal source attachment: entire parser region, not merely a selected
-- token span, must precede the target on the original coordinate carrier.
------------------------------------------------------------------------
open import Data.Nat using (_≤_)
open import Data.Nat.Properties using (≤-trans)

record CausalSourceCut (supportEnd regionEnd consumedEnd targetStart : Nat) : Set where
  field
    supportInRegion : supportEnd ≤ regionEnd
    regionConsumed : regionEnd ≤ consumedEnd
    consumedBeforeTarget : consumedEnd ≤ targetStart

supportPrecedesTarget : ∀ {s r c t} → CausalSourceCut s r c t → s ≤ t
supportPrecedesTarget cut =
  ≤-trans (CausalSourceCut.supportInRegion cut)
    (≤-trans (CausalSourceCut.regionConsumed cut)
      (CausalSourceCut.consumedBeforeTarget cut))
