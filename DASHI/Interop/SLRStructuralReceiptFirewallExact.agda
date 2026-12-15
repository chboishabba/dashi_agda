{-# OPTIONS --safe #-}
module DASHI.Interop.SLRStructuralReceiptFirewallExact where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Data.List.Base using (_++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (cong)
open import Data.Empty using (⊥)

import DASHI.Interop.SLRPostgresWorldPersistenceExact as PG
import DASHI.Interop.SLRProtectedPNFFleetReductionExact as Fleet
import DASHI.Interop.SLRActorCriticPromotionExact as Critic
import DASHI.Interop.SLRSharedEvidenceReducerExact as Evidence
import DASHI.Interop.SLRProductionRoadmapParityExact as Roadmap

data StoreKind : Set where
  postgresCanonicalDSN : StoreKind
  sqliteLocal : StoreKind
  jsonLedger : StoreKind
  slrwStream : StoreKind
  unconfiguredPG : StoreKind

record StorageReceipt : Set where
  constructor storageReceipt
  field
    storeKind : StoreKind
    dsnConfigured : Bool

record StorageAdmissible (r : StorageReceipt) : Set where
  constructor storageAdmissible
  field
    canonical : StorageReceipt.storeKind r ≡ postgresCanonicalDSN
    configured : StorageReceipt.dsnConfigured r ≡ true

data ExtractorKind : Set where
  sensiblawSharedReducerOrSLRCompiler : ExtractorKind
  rawRegex : ExtractorKind
  regexAgdaDeclarationScrape : ExtractorKind

record ExtractionReceipt : Set where
  constructor extractionReceipt
  field extractorKind : ExtractorKind

record ExtractionAdmissible (r : ExtractionReceipt) : Set where
  constructor extractionAdmissible
  field checked : ExtractionReceipt.extractorKind r ≡ sensiblawSharedReducerOrSLRCompiler

data MatcherKind : Set where
  astExactSymbolAndType : MatcherKind
  sqlLikeProseSubstring : MatcherKind

record SymbolLinkReceipt : Set where
  constructor symbolLinkReceipt
  field matcherKind : MatcherKind

record SymbolLinkAdmissible (r : SymbolLinkReceipt) : Set where
  constructor symbolLinkAdmissible
  field checked : SymbolLinkReceipt.matcherKind r ≡ astExactSymbolAndType

data RouterKind : Set where
  pgPNFCostedParetoConductor : RouterKind
  hardcodedSlotTable : RouterKind
  alphabeticalFileSlice : RouterKind
  positionalRosterZip : RouterKind

record RoutingReceipt : Set where
  constructor routingReceipt
  field routerKind : RouterKind

record RoutingAdmissible (r : RoutingReceipt) : Set where
  constructor routingAdmissible
  field checked : RoutingReceipt.routerKind r ≡ pgPNFCostedParetoConductor

record CrossDomainJoinReceipt : Set where
  constructor crossDomainJoinReceipt
  field
    hasExplicitASTBridge : Bool
    hasCoboundaryNoTypedMeetWitness : Bool

record CrossDomainJoinAdmissible (r : CrossDomainJoinReceipt) : Set where
  constructor crossDomainJoinAdmissible
  field
    astBridge : CrossDomainJoinReceipt.hasExplicitASTBridge r ≡ true
    coboundary : CrossDomainJoinReceipt.hasCoboundaryNoTypedMeetWitness r ≡ true

record CoherenceGateReceipt : Set where
  constructor coherenceGateReceipt
  field
    noiseDetected : Bool
    dispatchPermitted : Bool

record CoherenceAdmissible (r : CoherenceGateReceipt) : Set where
  constructor coherenceAdmissible
  field
    noiseBlocksDispatch : CoherenceGateReceipt.noiseDetected r ≡ true →
                          CoherenceGateReceipt.dispatchPermitted r ≡ false

sqliteNoPath : (dsn : Bool) → StorageAdmissible (storageReceipt sqliteLocal dsn) → ⊥
sqliteNoPath dsn (storageAdmissible () _)

jsonNoPath : (dsn : Bool) → StorageAdmissible (storageReceipt jsonLedger dsn) → ⊥
jsonNoPath dsn (storageAdmissible () _)

slrwNoPath : (dsn : Bool) → StorageAdmissible (storageReceipt slrwStream dsn) → ⊥
slrwNoPath dsn (storageAdmissible () _)

unconfiguredPGNoPath : StorageAdmissible (storageReceipt unconfiguredPG false) → ⊥
unconfiguredPGNoPath (storageAdmissible () _)

canonicalPGNeedsDSN : StorageAdmissible (storageReceipt postgresCanonicalDSN false) → ⊥
canonicalPGNeedsDSN (storageAdmissible _ ())

rawRegexNoPath : ExtractionAdmissible (extractionReceipt rawRegex) → ⊥
rawRegexNoPath (extractionAdmissible ())

regexAgdaScrapeNoPath : ExtractionAdmissible (extractionReceipt regexAgdaDeclarationScrape) → ⊥
regexAgdaScrapeNoPath (extractionAdmissible ())

substringLikeNoPath : SymbolLinkAdmissible (symbolLinkReceipt sqlLikeProseSubstring) → ⊥
substringLikeNoPath (symbolLinkAdmissible ())

hardcodedSlotNoPath : RoutingAdmissible (routingReceipt hardcodedSlotTable) → ⊥
hardcodedSlotNoPath (routingAdmissible ())

alphabeticalSliceNoPath : RoutingAdmissible (routingReceipt alphabeticalFileSlice) → ⊥
alphabeticalSliceNoPath (routingAdmissible ())

positionalRosterNoPath : RoutingAdmissible (routingReceipt positionalRosterZip) → ⊥
positionalRosterNoPath (routingAdmissible ())

missingASTBridgeNoPath : (c : Bool) →
  CrossDomainJoinAdmissible (crossDomainJoinReceipt false c) → ⊥
missingASTBridgeNoPath c (crossDomainJoinAdmissible () _)

missingCoboundaryNoPath : (a : Bool) →
  CrossDomainJoinAdmissible (crossDomainJoinReceipt a false) → ⊥
missingCoboundaryNoPath a (crossDomainJoinAdmissible _ ())

passiveCoherenceNoPath :
  CoherenceAdmissible (coherenceGateReceipt true true) → ⊥
passiveCoherenceNoPath (coherenceAdmissible blocks) with blocks refl
... | ()


-- These are links to the original mathematical owners, not new models.
postgresOwner : PG.PostgresWorldPersistenceBoundary
postgresOwner = PG.canonicalPostgresWorldPersistenceBoundary

fleetOwner : Set
fleetOwner = Fleet.SlotPartition

productionOwner : Roadmap.ProductionGoldenSplit
productionOwner = Roadmap.canonicalProductionGoldenSplit

-- Feature-set receipt gates. Each rejection is a constructor mismatch.
record SourceStoreDeliberationReceipt : Set where
  constructor sourceStoreDeliberationReceipt
  field
    ingest1CanonicalWikiSource : Bool
    atomicS29DeliberationSidecar : Bool
    k14ToK17ClosurePolicyWitness : Bool

record SourceStoreDeliberationAdmissible (r : SourceStoreDeliberationReceipt) : Set where
  constructor sourceStoreDeliberationAdmissible
  field
    ingest : SourceStoreDeliberationReceipt.ingest1CanonicalWikiSource r ≡ true
    sidecar : SourceStoreDeliberationReceipt.atomicS29DeliberationSidecar r ≡ true
    closure : SourceStoreDeliberationReceipt.k14ToK17ClosurePolicyWitness r ≡ true

missingIngest1NoPath : (s k : Bool) →
  SourceStoreDeliberationAdmissible (sourceStoreDeliberationReceipt false s k) → ⊥
missingIngest1NoPath s k (sourceStoreDeliberationAdmissible () _ _)

missingS29SidecarNoPath : (i k : Bool) →
  SourceStoreDeliberationAdmissible (sourceStoreDeliberationReceipt i false k) → ⊥
missingS29SidecarNoPath i k (sourceStoreDeliberationAdmissible _ () _)

missingK14K17WitnessNoPath : (i s : Bool) →
  SourceStoreDeliberationAdmissible (sourceStoreDeliberationReceipt i s false) → ⊥
missingK14K17WitnessNoPath i s (sourceStoreDeliberationAdmissible _ _ ())

record CFFISessionLifecycleReceipt : Set where
  constructor cffiSessionLifecycleReceipt
  field
    browserUsedInRefreshOrPrecommit : Bool
    staleCookieFailsClosed : Bool
    healthStoreClosedCleanly : Bool

record CFFISessionLifecycleAdmissible (r : CFFISessionLifecycleReceipt) : Set where
  constructor cffiSessionLifecycleAdmissible
  field
    headless : CFFISessionLifecycleReceipt.browserUsedInRefreshOrPrecommit r ≡ false
    stale : CFFISessionLifecycleReceipt.staleCookieFailsClosed r ≡ true
    closed : CFFISessionLifecycleReceipt.healthStoreClosedCleanly r ≡ true

browserRefreshFallbackNoPath : (s c : Bool) →
  CFFISessionLifecycleAdmissible (cffiSessionLifecycleReceipt true s c) → ⊥
browserRefreshFallbackNoPath s c (cffiSessionLifecycleAdmissible () _ _)

silentStaleSessionNoPath : (b c : Bool) →
  CFFISessionLifecycleAdmissible (cffiSessionLifecycleReceipt b false c) → ⊥
silentStaleSessionNoPath b c (cffiSessionLifecycleAdmissible _ () _)

unclosedAdapterHealthStoreNoPath : (b s : Bool) →
  CFFISessionLifecycleAdmissible (cffiSessionLifecycleReceipt b s false) → ⊥
unclosedAdapterHealthStoreNoPath b s (cffiSessionLifecycleAdmissible _ _ ())

record MultiParentRevivalReceipt : Set where
  constructor multiParentRevivalReceipt
  field
    parentCountInRange2To10 : Bool
    trimmedParentsDistinctAndNonEmpty : Bool
    requestIdAtMost128 : Bool
    validatedBeforeAdapterAndFilesystem : Bool
    retriedOnUncertainCommit : Bool

record MultiParentRevivalAdmissible (r : MultiParentRevivalReceipt) : Set where
  constructor multiParentRevivalAdmissible
  field
    count : MultiParentRevivalReceipt.parentCountInRange2To10 r ≡ true
    distinct : MultiParentRevivalReceipt.trimmedParentsDistinctAndNonEmpty r ≡ true
    request : MultiParentRevivalReceipt.requestIdAtMost128 r ≡ true
    early : MultiParentRevivalReceipt.validatedBeforeAdapterAndFilesystem r ≡ true
    noRetry : MultiParentRevivalReceipt.retriedOnUncertainCommit r ≡ false

invalidParentCountNoPath : (d r v u : Bool) →
  MultiParentRevivalAdmissible (multiParentRevivalReceipt false d r v u) → ⊥
invalidParentCountNoPath d r v u (multiParentRevivalAdmissible () _ _ _ _)

duplicateOrEmptyParentNoPath : (c r v u : Bool) →
  MultiParentRevivalAdmissible (multiParentRevivalReceipt c false r v u) → ⊥
duplicateOrEmptyParentNoPath c r v u (multiParentRevivalAdmissible _ () _ _ _)

oversizedRequestIdNoPath : (c d v u : Bool) →
  MultiParentRevivalAdmissible (multiParentRevivalReceipt c d false v u) → ⊥
oversizedRequestIdNoPath c d v u (multiParentRevivalAdmissible _ _ () _ _)

preGateAdapterTouchNoPath : (c d r u : Bool) →
  MultiParentRevivalAdmissible (multiParentRevivalReceipt c d r false u) → ⊥
preGateAdapterTouchNoPath c d r u (multiParentRevivalAdmissible _ _ _ () _)

uncertainCommitRetryNoPath : (c d r v : Bool) →
  MultiParentRevivalAdmissible (multiParentRevivalReceipt c d r v true) → ⊥
uncertainCommitRetryNoPath c d r v (multiParentRevivalAdmissible _ _ _ _ ())

record MacroPresetExpansionReceipt : Set where
  constructor macroPresetExpansionReceipt
  field
    hyphenNormalizedToUnderscore : Bool
    multiMacroLineFullyExpanded : Bool
    literalMacroTokenLeaked : Bool

record MacroPresetExpansionAdmissible (r : MacroPresetExpansionReceipt) : Set where
  constructor macroPresetExpansionAdmissible
  field
    normalized : MacroPresetExpansionReceipt.hyphenNormalizedToUnderscore r ≡ true
    expanded : MacroPresetExpansionReceipt.multiMacroLineFullyExpanded r ≡ true
    noLeak : MacroPresetExpansionReceipt.literalMacroTokenLeaked r ≡ false

unnormalizedHyphenMacroNoPath : (e l : Bool) →
  MacroPresetExpansionAdmissible (macroPresetExpansionReceipt false e l) → ⊥
unnormalizedHyphenMacroNoPath e l (macroPresetExpansionAdmissible () _ _)

incompleteMacroChainNoPath : (n l : Bool) →
  MacroPresetExpansionAdmissible (macroPresetExpansionReceipt n false l) → ⊥
incompleteMacroChainNoPath n l (macroPresetExpansionAdmissible _ () _)

leakedLiteralMacroTokenNoPath : (n e : Bool) →
  MacroPresetExpansionAdmissible (macroPresetExpansionReceipt n e true) → ⊥
leakedLiteralMacroTokenNoPath n e (macroPresetExpansionAdmissible _ _ ())


------------------------------------------------------------------------
-- SLR #85 scoped retained-work catalogue and current qualification.
-- JMD computational reuse: retain an original checked artifact; DASHI
-- consumer geometry: only the current scoped observation can pay a demand.
-- This is an exact finite-list model of the query order, not SQL execution,
-- caller authorization, timing noninterference, or a proof of Rust code.
------------------------------------------------------------------------

-- The actual Rust query filters consumer AND statement route before LIMIT,
-- ORDER BY and the cursor. The already ordered row list is the carrier.
scopedCatalogueRows : ∀ {A : Set} → (A → Bool) → List A → List A
scopedCatalogueRows visible [] = []
scopedCatalogueRows visible (x ∷ xs) with visible x
... | true = x ∷ scopedCatalogueRows visible xs
... | false = scopedCatalogueRows visible xs

-- Inserting any invisible row anywhere in the original ordered list cannot
-- change its visible projection. No bound on prefix or suffix length.
foreignCatalogueInsertionInvisible :
  ∀ {A : Set} (visible : A → Bool) (before after : List A) (foreign : A) →
  visible foreign ≡ false →
  scopedCatalogueRows visible (before ++ (foreign ∷ after)) ≡
  scopedCatalogueRows visible (before ++ after)
foreignCatalogueInsertionInvisible visible [] after foreign hidden
  rewrite hidden = refl
foreignCatalogueInsertionInvisible visible (x ∷ xs) after foreign hidden
  with visible x
... | true = cong (λ rest → x ∷ rest)
  (foreignCatalogueInsertionInvisible visible xs after foreign hidden)
... | false = foreignCatalogueInsertionInvisible visible xs after foreign hidden

-- This covers the logical page, examined count, refusal IDs and next cursor
-- whenever all of them are computed exclusively from the scoped projection.
-- The runtime must independently establish that factorisation.
foreignCatalogueInsertionPreservesPage :
  ∀ {A Page : Set} (visible : A → Bool) (page : List A → Page)
    (before after : List A) (foreign : A) →
  visible foreign ≡ false →
  page (scopedCatalogueRows visible (before ++ (foreign ∷ after))) ≡
  page (scopedCatalogueRows visible (before ++ after))
foreignCatalogueInsertionPreservesPage visible page before after foreign hidden =
  cong page (foreignCatalogueInsertionInvisible visible before after foreign hidden)

-- Actual orientation/admission topology: two absent rows may be admitted
-- only on fresh orientation; two present rows reopen; a torn pair is held.
-- The final Bool is the conjunction of current snapshot, independent receipt,
-- exact domain/locator/identity, route and transaction success. It is not
-- supplied by a historical donor.
data QualificationPlan : Set where
  qualificationHold qualificationReopen qualificationAdmit : QualificationPlan

qualificationPlan : Bool → Bool → Bool → Bool → QualificationPlan
qualificationPlan false false true true = qualificationAdmit
qualificationPlan false false false _ = qualificationHold
qualificationPlan false false true false = qualificationHold
qualificationPlan false true _ _ = qualificationHold
qualificationPlan true false _ _ = qualificationHold
qualificationPlan true true _ true = qualificationReopen
qualificationPlan true true _ false = qualificationHold

qualificationWriteNeedsFreshOrientation :
  ∀ (evidence payment fresh valid : Bool) →
  qualificationPlan evidence payment fresh valid ≡ qualificationAdmit →
  fresh ≡ true
qualificationWriteNeedsFreshOrientation false false true true refl = refl
qualificationWriteNeedsFreshOrientation false false false false ()
qualificationWriteNeedsFreshOrientation false false false true ()
qualificationWriteNeedsFreshOrientation false false true false ()
qualificationWriteNeedsFreshOrientation false true fresh valid ()
qualificationWriteNeedsFreshOrientation true false fresh valid ()
qualificationWriteNeedsFreshOrientation true true fresh false ()
qualificationWriteNeedsFreshOrientation true true fresh true ()

qualificationTornEvidenceHeld :
  ∀ (fresh valid : Bool) → qualificationPlan true false fresh valid ≡ qualificationHold
qualificationTornEvidenceHeld fresh valid = refl

qualificationTornPaymentHeld :
  ∀ (fresh valid : Bool) → qualificationPlan false true fresh valid ≡ qualificationHold
qualificationTornPaymentHeld fresh valid = refl

qualificationAdmitNeedsAbsentEvidence :
  ∀ (evidence payment fresh valid : Bool) →
  qualificationPlan evidence payment fresh valid ≡ qualificationAdmit →
  evidence ≡ false
qualificationAdmitNeedsAbsentEvidence false payment fresh valid proof = refl
qualificationAdmitNeedsAbsentEvidence true false fresh valid ()
qualificationAdmitNeedsAbsentEvidence true true fresh false ()
qualificationAdmitNeedsAbsentEvidence true true fresh true ()


-- Concrete negative control for the previous wrong order: a hidden first
-- row consumes the single page slot if the limit is applied before scope.
firstCatalogueRow : ∀ {A : Set} → List A → List A
firstCatalogueRow [] = []
firstCatalogueRow (x ∷ xs) = x ∷ []

scopeBeforeFirstRetainsVisible :
  firstCatalogueRow (scopedCatalogueRows (λ x → x) (false ∷ true ∷ []))
  ≡ true ∷ []
scopeBeforeFirstRetainsVisible = refl

firstBeforeScopeErasesVisible :
  scopedCatalogueRows (λ x → x) (firstCatalogueRow (false ∷ true ∷ []))
  ≡ []
firstBeforeScopeErasesVisible = refl


------------------------------------------------------------------------
-- Integrated registered-work / factory boundary (SLR 0cd757fa ...).
-- Retain the original indexed work and exact paired residual/proposition
-- relation. Membership is the backward condition, not the product of
-- independent marginal observations.
------------------------------------------------------------------------

scopedMembershipSound :
  ∀ {A : Set} {x : A} (visible : A → Bool) (xs : List A) →
  x ∈ scopedCatalogueRows visible xs →
  (x ∈ xs) × (visible x ≡ true)
scopedMembershipSound visible [] ()
scopedMembershipSound visible (y ∷ ys) member with visible y in seen
... | false =
  there (proj₁ (scopedMembershipSound visible ys member)) ,
  proj₂ (scopedMembershipSound visible ys member)
... | true with member
...   | here refl = here refl , seen
...   | there rest =
  there (proj₁ (scopedMembershipSound visible ys rest)) ,
  proj₂ (scopedMembershipSound visible ys rest)

scopedMembershipComplete :
  ∀ {A : Set} {x : A} {xs : List A} (visible : A → Bool) →
  x ∈ xs → visible x ≡ true →
  x ∈ scopedCatalogueRows visible xs
scopedMembershipComplete {xs = []} visible () yes
scopedMembershipComplete {xs = y ∷ ys} visible (here refl) yes
  rewrite yes = here refl
scopedMembershipComplete {xs = y ∷ ys} visible (there rest) yes
  with visible y
... | true = there (scopedMembershipComplete visible rest yes)
... | false = scopedMembershipComplete visible rest yes

-- A two-row diagonal is an exact finite counterexample to replacing the
-- target relation by the Cartesian product of its two projections.
pairedTarget : Bool × Bool → Bool
pairedTarget (false , false) = true
pairedTarget (true , true) = true
pairedTarget (false , true) = false
pairedTarget (true , false) = false

crossedPairExcluded :
  scopedCatalogueRows pairedTarget
    ((false , false) ∷ (false , true) ∷ (true , false) ∷ (true , true) ∷ [])
  ≡ (false , false) ∷ (true , true) ∷ []
crossedPairExcluded = refl

-- Mathematical product identity does not identify an application.
record SelectedApplication (Coordinate : Set) : Set where
  constructor selectedApplication
  field
    checkedProduct candidateProduct workRef readsetRef demandRef : Coordinate

changedWorkCannotReplay :
  ∀ {C : Set} {a b : SelectedApplication C} →
  (SelectedApplication.workRef a ≡ SelectedApplication.workRef b → ⊥) →
  a ≡ b → ⊥
changedWorkCannotReplay different same = different (cong SelectedApplication.workRef same)

changedReadsetCannotReplay :
  ∀ {C : Set} {a b : SelectedApplication C} →
  (SelectedApplication.readsetRef a ≡ SelectedApplication.readsetRef b → ⊥) →
  a ≡ b → ⊥
changedReadsetCannotReplay different same =
  different (cong SelectedApplication.readsetRef same)

sameProductDifferentWork :
  SelectedApplication.checkedProduct (selectedApplication false false false false false)
  ≡ SelectedApplication.checkedProduct (selectedApplication false false true false false)
sameProductDifferentWork = refl

sameProductDoesNotPayForeignWork :
  selectedApplication false false false false false ≡
  selectedApplication false false true false false → ⊥
sameProductDoesNotPayForeignWork =
  changedWorkCannotReplay (λ ())

-- Ready is an orientation/admission state, never the dispatch state. The
-- existing journal owns the Pending attempt, proposal and admission match.
data FactoryPhase : Set where
  factoryReady factoryPending factoryOther : FactoryPhase

data RegisteredDispatch : FactoryPhase → Bool → Bool → Bool → Set where
  registeredDispatchExact : RegisteredDispatch factoryPending true true true

readyDispatchNoPath :
  ∀ (k p a : Bool) → RegisteredDispatch factoryReady k p a → ⊥
readyDispatchNoPath k p a ()

dispatchRequiresExactAdmission :
  ∀ {phase k p a} → RegisteredDispatch phase k p a → a ≡ true
dispatchRequiresExactAdmission registeredDispatchExact = refl

dispatchRequiresExactPending :
  ∀ {phase k p a} → RegisteredDispatch phase k p a → phase ≡ factoryPending
dispatchRequiresExactPending registeredDispatchExact = refl


------------------------------------------------------------------------
-- SLR #93: recurrent incidence, independent acquisition, strict selection.
-- A mathematical product can be retained while a specific application and
-- its context become inadmissible. No theorem or output history is erased.
------------------------------------------------------------------------

data SelectionObservation : Set where
  ownerUnavailable revisionUntracked headAbsent reviewNotCurrent
    revisionReplaced selectionCurrent : SelectionObservation

selectionEligible : SelectionObservation → Bool
selectionEligible selectionCurrent = true
selectionEligible _ = false

selectionEligibleExact :
  ∀ {s} → selectionEligible s ≡ true → s ≡ selectionCurrent
selectionEligibleExact {ownerUnavailable} ()
selectionEligibleExact {revisionUntracked} ()
selectionEligibleExact {headAbsent} ()
selectionEligibleExact {reviewNotCurrent} ()
selectionEligibleExact {revisionReplaced} ()
selectionEligibleExact {selectionCurrent} refl = refl

allSelected : List SelectionObservation → Bool
allSelected [] = true
allSelected (s ∷ ss) with selectionEligible s
... | false = false
... | true = allSelected ss

allSelectedMember :
  ∀ {s ss} → s ∈ ss → allSelected ss ≡ true → s ≡ selectionCurrent
allSelectedMember {ss = []} ()
allSelectedMember {ss = ownerUnavailable ∷ ys} member ()
allSelectedMember {ss = revisionUntracked ∷ ys} member ()
allSelectedMember {ss = headAbsent ∷ ys} member ()
allSelectedMember {ss = reviewNotCurrent ∷ ys} member ()
allSelectedMember {ss = revisionReplaced ∷ ys} member ()
allSelectedMember {ss = selectionCurrent ∷ ys} (here refl) paid = refl
allSelectedMember {ss = selectionCurrent ∷ ys} (there rest) paid =
  allSelectedMember rest paid

-- The operation/work carrier is not quotiented by demand lookup.
record WorkIncidence (Operation Work Demand : Set) : Set where
  constructor workIncidence
  field
    operation : Operation
    work : Work
    demand : Demand

sameDemandDistinctIncidence :
  WorkIncidence.demand (workIncidence false false true)
  ≡ WorkIncidence.demand (workIncidence true true true)
sameDemandDistinctIncidence = refl

demandLookupDoesNotIdentifyWork :
  workIncidence false false true ≡ workIncidence true true true → ⊥
demandLookupDoesNotIdentifyWork ()

-- Strict review history and work-local preparation are distinct from product
-- identity. Returning to the same selected revision need not replay a prior
-- preparation when the original reviewed transition changed.
record SelectionContext (C : Set) : Set where
  constructor selectionContext
  field
    selectedRevision selectedTransition checkedReadset : C

changedSelectionTransitionCannotReplay :
  ∀ {C : Set} {a b : SelectionContext C} →
  (SelectionContext.selectedTransition a ≡ SelectionContext.selectedTransition b → ⊥) →
  a ≡ b → ⊥
changedSelectionTransitionCannotReplay different same =
  different (cong SelectionContext.selectedTransition same)

-- Product discovery, artifact restoration and protected fence must factor
-- through the live consumer projection before returning any donor.
-- This is logical filtering, not timing or database access-control proof.
sameConsumerProductProjection :
  ∀ {A : Set} (sameConsumer : A → Bool) (before after : List A) (foreign : A) →
  sameConsumer foreign ≡ false →
  scopedCatalogueRows sameConsumer (before ++ (foreign ∷ after)) ≡
  scopedCatalogueRows sameConsumer (before ++ after)
sameConsumerProductProjection = foreignCatalogueInsertionInvisible

-- A successful pinned Git query may establish absence of the canonical
-- architecture document. Presence is not a proof of validity.
data ArchitectureTreeObservation : Set where
  architectureAbsent architecturePresent architectureQueryFailed : ArchitectureTreeObservation

data ArchitectureMissingEvidence : ArchitectureTreeObservation → Set where
  exactAbsentPath : ArchitectureMissingEvidence architectureAbsent

presentNotMissingEvidence :
  ArchitectureMissingEvidence architecturePresent → ⊥
presentNotMissingEvidence ()

failedQueryNotMissingEvidence :
  ArchitectureMissingEvidence architectureQueryFailed → ⊥
failedQueryNotMissingEvidence ()

-- Evidence-independent requests are candidates; they cannot enter the
-- existing strict qualification gate before independent issuance.
data IssuanceState : Set where
  unissued uniqueIssued ambiguousIssued : IssuanceState

data CurrentIssuanceAdmissible : IssuanceState → Bool → Set where
  issuedCurrentExact : CurrentIssuanceAdmissible uniqueIssued true

unissuedNoPayment :
  ∀ exact → CurrentIssuanceAdmissible unissued exact → ⊥
unissuedNoPayment exact ()

ambiguousIssuanceNoPayment :
  ∀ exact → CurrentIssuanceAdmissible ambiguousIssued exact → ⊥
ambiguousIssuanceNoPayment exact ()
