module DASHI.Education.IntersectionalEmergentRadixTransportExact where

-- External conceptual motivation: adrienne maree brown, Emergent Strategy:
-- Shaping Change, Changing Worlds, AK Press, 2017, ISBN 9781849352604,
-- chapters Fractals and Creating More Possibilities; six-element contents
-- verified via Smithsonian Libraries and Archives record siris_sil_1156686.
-- brown, An Emergent Strategy Primer--For Funders!, Third Wave Fund,
-- 21 May 2019 (fractal scaling, trust and funding).
-- Johl Brown / DASHI: mathematical reconstruction and new scale witnesses.
-- No empirical self-similarity, political authority, or educational effect.
open import DASHI.Core.Prelude
import DASHI.Core.AttributedSourceCore as Attr
import DASHI.Foundations.RecursiveRadixHypervoxel as H
import DASHI.Core.TwinPickoverHypervoxelAdmissibleJoinExact as Join
import DASHI.Governance.RelationalMandateFibre as Mandate
import DASHI.Core.ConsentTemporalExternalityExact as Consent
import DASHI.Governance.BoloBoloNonDominationObserverSufficiencyExact as Control
import DASHI.Core.ConsumerDescentMinimalObserverExact as D
import DASHI.Core.ObserverFactorizedRefinementExact as FR
import DASHI.Core.IntersectionalNonFactorability as F
import DASHI.Core.ConsumerIndexedResidualRefinementExact as R
import DASHI.Core.GovernedDiagramCore as G
import DASHI.Core.TypedDependencyCore as Dep
import DASHI.Core.AdmissibleReachability as Reach
import DASHI.Core.FutureObservationLanguageQuotientExact as Future
import DASHI.Core.FutureLanguageProjectionDefectExact as Defect
import DASHI.Education.IntersectionalPrincipleFutureLanguageExact as Principles

book : Attr.AttributedSource
book = Attr.mkNoDOISource "adrienne maree brown"
  "Emergent Strategy: Shaping Change, Changing Worlds"
  "AK Press; ISBN 9781849352604; Fractals / Creating More Possibilities" "2017"
  "https://openlibrary.org/books/OL27235821M/Emergent_strategy"
  Attr.academicBookSource
  "Conceptual calibration for relational scaling; no mathematical proof imported"
  Attr.publicAttribution

funders : Attr.AttributedSource
funders = Attr.mkNoDOISource "adrienne maree brown"
  "An Emergent Strategy Primer--For Funders!"
  "Third Wave Fund, 21 May 2019" "2019"
  "https://www.thirdwavefund.org/blog/an-emergent-strategy-primer-for-funders"
  Attr.practitionerSource
  "Application to philanthropic scaling and trust; not evidence for a universal aggregation law"
  Attr.publicAttribution

sourceAtlas : Attr.AttributedSourceAtlas
sourceAtlas = Attr.mkSourceAtlas "Emergent Strategy scale transport"
  "Johl Brown / DASHI" (book ∷ funders ∷ [])
  "Conceptual source calibration distinct from DASHI scale descent, synthetic examples and empirical acceptance"

-- Use the original address and sibling aggregation owners at arbitrary rank.
-- No fixed number of social axes or mandatory three-person groups.
Field : Nat → Nat → Set → Set
Field rank depth Value = H.TernaryAddress rank depth → Value

up : ∀ {rank depth Value} → H.SiblingAggregation rank Value →
  Field rank (suc depth) Value → Field rank depth Value
up agg f p = H.SiblingAggregation.aggregate agg (λ b → f (H.address-refine p b))

down : ∀ {rank depth Value} → Field rank depth Value →
  Field rank (suc depth) Value
down f x = f (H.coarsen x)

-- Down is chart pullback only: not a grant of authority.
upDown : ∀ {rank depth Value} (agg : H.SiblingAggregation rank Value) →
  ((v : Value) → H.SiblingAggregation.aggregate agg (λ _ → v) ≡ v) →
  (f : Field rank depth Value) (p : H.TernaryAddress rank depth) →
  up agg (down f) p ≡ f p
upDown agg constant f p = constant (f p)

foldRoot : ∀ {rank Value} → H.SiblingAggregation rank Value →
  (depth : Nat) → Field rank depth Value → Value
foldRoot agg zero f = f H.address-root
foldRoot agg (suc d) f = foldRoot agg d (up agg f)

ExtensionalAggregation : ∀ {rank Value} → H.SiblingAggregation rank Value → Set
ExtensionalAggregation {rank} {Value} agg =
  (f g : H.SiblingField rank Value) →
  ((b : H.AxisBlock rank) → f b ≡ g b) →
  H.SiblingAggregation.aggregate agg f ≡ H.SiblingAggregation.aggregate agg g

foldCong : ∀ {rank Value} (agg : H.SiblingAggregation rank Value) →
  ExtensionalAggregation agg → (d : Nat) →
  (f g : Field rank d Value) →
  ((p : H.TernaryAddress rank d) → f p ≡ g p) →
  foldRoot agg d f ≡ foldRoot agg d g
foldCong agg ext zero f g eq = eq H.address-root
foldCong agg ext (suc d) f g eq =
  foldCong agg ext d (up agg f) (up agg g)
    (λ p → ext _ _ (λ b → eq (H.address-refine p b)))

-- Genuine scale coherence: an application must pay a local naturality law.
-- Extensionality is a property of the aggregation, not function extensionality.
foldTransport : ∀ {rank A B}
  (aggA : H.SiblingAggregation rank A) (aggB : H.SiblingAggregation rank B) →
  ExtensionalAggregation aggB →
  (t : A → B) →
  ((f : H.SiblingField rank A) →
    H.SiblingAggregation.aggregate aggB (λ b → t (f b)) ≡
    t (H.SiblingAggregation.aggregate aggA f)) →
  (d : Nat) (f : Field rank d A) →
  foldRoot aggB d (λ p → t (f p)) ≡ t (foldRoot aggA d f)
foldTransport aggA aggB ext t law zero f = refl
foldTransport aggA aggB ext t law (suc d) f =
  trans
    (foldCong aggB ext d (up aggB (λ p → t (f p)))
      (λ p → t (up aggA f p)) (λ p → law (λ b → f (H.address-refine p b))))
    (foldTransport aggA aggB ext t law d (up aggA f))

-- Generic governed scale square using existing core.
scaleSquare : ∀ {Fine Coarse : Set} →
  (project : Fine → Coarse) → (fineStep : Fine → Fine) →
  (coarseStep : Coarse → Coarse) → G.GovernedSquare
scaleSquare {Fine} {Coarse} project fineStep coarseStep =
  G.governedSquare Fine Fine Coarse Coarse fineStep project project coarseStep
    (λ x → project (fineStep x) ≡ coarseStep (project x))
    (λ _ → Coarse × Coarse) true false

scaleResidual : ∀ {Fine Coarse : Set}
  (project : Fine → Coarse) (fineStep : Fine → Fine) (coarseStep : Coarse → Coarse) →
  G.ResidualSquareWitness (scaleSquare project fineStep coarseStep)
scaleResidual project fineStep coarseStep =
  G.residualSquareWitness (λ x → project (fineStep x) , coarseStep (project x))

scaleFactor : ∀ {Fine Coarse : Set}
  (project : Fine → Coarse) (fineStep : Fine → Fine) →
  D.FactorsThrough project (λ x → project (fineStep x)) →
  Σ (Coarse → Coarse)
    (λ coarseStep → G.CommutingSquareWitness (scaleSquare project fineStep coarseStep))
scaleFactor project fineStep factor =
  factorMap , G.commutingSquareWitness factorLaw
  where
    factorMap = FR.factor factor
    factorLaw = FR.factorizes factor

-- The dual transport seam is explicit rather than inferred from aggregate
-- approval. The child remains address-indexed, with its own mandate witness.
record LocalAuthority
  {rank depth : Nat} (p : H.TernaryAddress rank depth) (b : H.AxisBlock rank)
  (scope : Consent.ActionScope) (state : Consent.ScopedConsentState) : Set₁ where
  field
    childConsent : Consent.ConsentFor state scope
    mandate : Mandate.TriadicMandateDetail
    -- Application must supply this independent, address/time/action-specific
    -- proposition below; the label alone does NOT establish legitimacy.
    LocalMandateValid : Set
    localMandateEvidence : LocalMandateValid

-- Above record is an interface, not a proof of real-world permission.
-- Future preservation is ordinary inclusion of the SAME declared trace
-- language, under the same system and observation semantics.
module RequiredFutures {State Action Observation : Set}
  (system : Dep.DependentActionSystem State Action)
  (observe : State → Observation)
  (Required : List Action → Observation → Set) where

  Preserves : State → State → Set
  Preserves x y = ∀ actions o → Required actions o →
    Future.FutureObservation system observe x actions o →
    Future.FutureObservation system observe y actions o

  compose : ∀ {x y z} → Preserves x y → Preserves y z → Preserves x z
  compose f g actions o required witness =
    g actions o required (f actions o required witness)

  fromEquivalence : ∀ {x y} →
    Future.FutureObservationEquivalent system observe x y → Preserves x y
  fromEquivalence eq actions o required witness =
    Future.forward (Future.sameFutureLanguage eq actions o) witness

-- Synthetic rank-one fixture. Three slots are chart addresses, NOT a
-- prescribed social group size or a representation of actual participants.
record Slots : Set where
  constructor slots
  field low mid high : Bool
open Slots public

block : H.Axis3 → H.AxisBlock 1
block a = H.block-cons a H.block-root

address : H.Axis3 → H.TernaryAddress 1 1
address a = H.address-refine H.address-root (block a)

slot : Slots → H.Axis3 → Bool
slot s H.axis-low = low s
slot s H.axis-mid = mid s
slot s H.axis-high = high s

fieldAt : Slots → Field 1 1 Bool
fieldAt s (H.address-refine H.address-root (H.block-cons a H.block-root)) = slot s a

bit : Bool → Nat
bit true = 1
bit false = 0

count : Slots → Nat
count s = bit (low s) + bit (mid s) + bit (high s)

majority : Bool → Bool → Bool → Bool
majority true true _ = true
majority true false c = c
majority false true c = c
majority false false _ = false

majorityAgg : H.SiblingAggregation 1 Bool
majorityAgg = record
  { aggregate = λ f → majority (f (block H.axis-low)) (f (block H.axis-mid)) (f (block H.axis-high))
  ; aggregationLabel = "synthetic ternary majority"
  }

majorityView : Slots → Bool
majorityView s = foldRoot majorityAgg 1 (fieldAt s)

left right : Slots
left = slots true false false
right = slots false true false

lowDifferent : low left ≡ low right → ⊥
lowDifferent ()

countCollision : D.ConsumerNonDescentWitness count low
countCollision = D.consumerNonDescentWitness left right refl lowDifferent

countNotSufficient : D.ConsumerSufficient count low → ⊥
countNotSufficient = D.nonDescentWitnessBlocksSufficiency countCollision

countNoFactors : D.FactorsThrough count low → ⊥
countNoFactors = D.nonDescentWitnessBlocksFactorization countCollision

-- Same group majority and count, but targeting a named child changes
-- majority differently. No autonomous majority-scale operation exists.
enableLow : Slots → Slots
enableLow s = slots true (mid s) (high s)

majorityStepCollision :
  D.ConsumerNonDescentWitness majorityView (λ s → majorityView (enableLow s))
majorityStepCollision = D.consumerNonDescentWitness left right refl (λ ())

noCoarseMajorityStep : (t : Bool → Bool) →
  G.CommutingSquareWitness (scaleSquare majorityView enableLow t) → ⊥
noCoarseMajorityStep t w =
  D.nonDescentWitnessBlocksFactorization majorityStepCollision
    (FR.factorizedRefinement t (G.commutes w))

-- A local capability is a trace at a named address. The toy transition
-- is a self loop, so repeating it is allowed iff that address is enabled.
capSystem : Dep.DependentActionSystem Slots H.Axis3
capSystem = record
  { Precondition = λ s a → slot s a ≡ true
  ; Postcondition = λ s a t → t ≡ s
  ; actionLabel = λ _ → "synthetic named capability"
  }

present : Slots → ⊤
present _ = tt

available : (s : Slots) (a : H.Axis3) → slot s a ≡ true →
  Future.FutureObservation capSystem present s (a ∷ []) tt
available s a proof = Future.futureObservation s
  (Reach.executesCons
    (record { precondition = proof ; after = s ; postcondition = refl
            ; dependencyReceipt = "synthetic trace, no real permission" })
    Reach.executesNil) refl

unavailable : ∀ {s a} → (slot s a ≡ true → ⊥) →
  Future.FutureObservation capSystem present s (a ∷ []) tt → ⊥
unavailable no (Future.futureObservation end (Reach.executesCons w rest) eq) =
  no (Dep.precondition w)

capabilityDefect : Defect.FutureLanguageProjectionDefect capSystem present count
capabilityDefect = Defect.futureLanguageProjectionDefect
  right left refl (H.axis-low ∷ []) tt
  (available left H.axis-low refl) (unavailable (λ ()))

countNotFutureSafe : Future.FutureLanguageSafeProjection capSystem present count → ⊥
countNotFutureSafe safe = Defect.futureLanguageDefectContradictsSafety safe capabilityDefect

-- Independent per-address grants cannot be replaced by equal aggregate
-- capability counts. These two states have equal counts and different
-- capability at BOTH affected addresses.
transferLosesLow :
  Future.FutureObservation capSystem present right (H.axis-low ∷ []) tt → ⊥
transferLosesLow = unavailable (λ ())

transferGainsMid : Future.FutureObservation capSystem present right (H.axis-mid ∷ []) tt
transferGainsMid = available right H.axis-mid refl

-- Downward policy meets an independently supplied local condition;
-- this toy Boolean operator cannot grant a missing local condition.
meet : Bool → Bool → Bool
meet true b = b
meet false _ = false

downwardGate : Bool → Slots → Slots
downwardGate p s = slots (meet p (low s)) (meet p (mid s)) (meet p (high s))

localNecessary : (p : Bool) (s : Slots) (a : H.Axis3) →
  slot (downwardGate p s) a ≡ true → slot s a ≡ true
localNecessary true s H.axis-low h = h
localNecessary true s H.axis-mid h = h
localNecessary true s H.axis-high h = h
localNecessary false s H.axis-low ()
localNecessary false s H.axis-mid ()
localNecessary false s H.axis-high ()

-- Upward existential evidence is only a proposal/availability summary.
any : Bool → Bool → Bool → Bool
any true _ _ = true
any false true _ = true
any false false c = c

proposal : Slots → Bool
proposal s = any (low s) (mid s) (high s)

proposalCollision : D.ConsumerNonDescentWitness proposal low
proposalCollision = D.consumerNonDescentWitness left right refl lowDifferent

proposalNotLocalAuthority : D.ConsumerSufficient proposal low → ⊥
proposalNotLocalAuthority = D.nonDescentWitnessBlocksSufficiency proposalCollision
