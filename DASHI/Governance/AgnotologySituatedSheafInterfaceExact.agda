module DASHI.Governance.AgnotologySituatedSheafInterfaceExact where

open import DASHI.Core.Prelude
import DASHI.Core.ConsumerDescentMinimalObserverExact as D
import DASHI.Core.ObserverFactorizedRefinementExact as F
import DASHI.Core.ObserverRefinementLatticeExact as O
import DASHI.Core.FutureObservationLanguageQuotientExact as Future
import DASHI.Core.StablePartitionCanonicalFutureBridgeExact as Bridge
import DASHI.Core.GenericFuturePartitionRefinementExact as Trace
import DASHI.Core.AffectedDependencyClosureExact as Dep
import DASHI.Sheaf.FiniteTemporalClopenSheaf as Sheaf
import DASHI.Sheaf.GlobalAmbiguityBoundary as Ambiguity
import DASHI.Governance.FederatedSubsidiarityGovernanceExact as Federation
import DASHI.Education.DigitalESDReviewedTemporalWorldJoinExact as ESD
import DASHI.Governance.AgnotologyRecursiveSubsidiarityExact as Recursive

-- Original DASHI integration, 2026-12-08, ChatGPT assistance.
-- No new source attribution, empirical authority, or universal sheaf axiom.
-- Two independent local carriers L and R need a supplied common interface I.
-- Exact compatibility checks apply only to the declared restriction maps.

-- If both local summaries preserve the relevant overlap, checking equality
-- on decoded overlap values is equivalent to checking the original overlap.
-- No joint world, proof irrelevance, or surjectivity assumption is needed.
overlapCheckSound :
  ∀ {L R I SL SR : Set}
    {ol : L → I} {orr : R → I}
    {sl : L → SL} {sr : R → SR} →
  (dl : D.FactorsThrough sl ol) →
  (dr : D.FactorsThrough sr orr) →
  (l : L) (r : R) →
  F.factor dl (sl l) ≡ F.factor dr (sr r) → ol l ≡ orr r
overlapCheckSound dl dr l r same =
  trans (F.factorizes dl l) (trans same (sym (F.factorizes dr r)))

overlapCheckComplete :
  ∀ {L R I SL SR : Set}
    {ol : L → I} {orr : R → I}
    {sl : L → SL} {sr : R → SR} →
  (dl : D.FactorsThrough sl ol) →
  (dr : D.FactorsThrough sr orr) →
  (l : L) (r : R) →
  ol l ≡ orr r → F.factor dl (sl l) ≡ F.factor dr (sr r)
overlapCheckComplete dl dr l r same =
  trans (sym (F.factorizes dl l)) (trans same (F.factorizes dr r))

-- Existing two-chart gluing owner: equality of the actual overlap, not
-- equality of arbitrary summary labels, yields compatibility.
overlapEqualityCompatible :
  (l : Sheaf.LeftSection) (r : Sheaf.RightSection) →
  Sheaf.restrictUVFromU l ≡ Sheaf.restrictUVFromV r →
  Sheaf.Compatible l r
overlapEqualityCompatible (Sheaf.leftSection p o) (Sheaf.rightSection .o f) refl =
  Sheaf.compatible p o f

glueFromDecodedOverlap :
  ∀ {SL SR : Set} {sl : Sheaf.LeftSection → SL} {sr : Sheaf.RightSection → SR} →
  (dl : D.FactorsThrough sl Sheaf.restrictUVFromU) →
  (dr : D.FactorsThrough sr Sheaf.restrictUVFromV) →
  (l : Sheaf.LeftSection) (r : Sheaf.RightSection) →
  F.factor dl (sl l) ≡ F.factor dr (sr r) →
  Σ Sheaf.GlobalSection (λ g → Sheaf.Glues g l r)
glueFromDecodedOverlap dl dr l r same =
  Sheaf.glue (overlapEqualityCompatible l r (overlapCheckSound dl dr l r same))

-- This compatibility test does not recover the fine sections from their
-- summaries. Gluing still consumes the supplied local sections.
-- Existing uniqueness is for fixed fine sections, not for public reports.
coarseGluedAmbiguity :
  Ambiguity.GlobalAmbiguity Ambiguity.observeOverlap
coarseGluedAmbiguity = Ambiguity.temporalGlobalAmbiguity

-- A fully accurate local past/future report can erase the overlap conflict.
LocalPair : Set
LocalPair = Sheaf.LeftSection × Sheaf.RightSection

outerReport : LocalPair → Sheaf.PNFValue × Sheaf.PNFValue
outerReport (l , r) = Sheaf.pastValue l , Sheaf.futureValue r

sameValue : Sheaf.PNFValue → Sheaf.PNFValue → Bool
sameValue Sheaf.absent Sheaf.absent = true
sameValue Sheaf.present Sheaf.present = true
sameValue _ _ = false

overlapAgreement : LocalPair → Bool
overlapAgreement (l , r) =
  sameValue (Sheaf.restrictUVFromU l) (Sheaf.restrictUVFromV r)

compatiblePair conflictingPair : LocalPair
compatiblePair = Sheaf.leftSection Sheaf.absent Sheaf.present ,
                 Sheaf.rightSection Sheaf.present Sheaf.absent
conflictingPair = Sheaf.leftSection Sheaf.absent Sheaf.present ,
                  Sheaf.rightSection Sheaf.absent Sheaf.absent

outerReportNotCompatibility :
  D.FactorsThrough outerReport overlapAgreement → ⊥
outerReportNotCompatibility =
  D.nonDescentWitnessBlocksFactorization
    (D.consumerNonDescentWitness compatiblePair conflictingPair refl (λ ()))

compatibleFineWitness : Sheaf.Compatible (proj₁ compatiblePair) (proj₂ compatiblePair)
compatibleFineWitness = Sheaf.compatible Sheaf.absent Sheaf.present Sheaf.absent

conflictingFineNotCompatible :
  Sheaf.Compatible (proj₁ conflictingPair) (proj₂ conflictingPair) → ⊥
conflictingFineNotCompatible =
  Sheaf.mereViolBlocksGluing (Sheaf.presentAbsentConflict Sheaf.absent Sheaf.absent)

overlapCoordinates : LocalPair → Sheaf.PNFValue × Sheaf.PNFValue
overlapCoordinates (l , r) =
  Sheaf.restrictUVFromU l , Sheaf.restrictUVFromV r

overlapRepair :
  D.FactorsThrough (O.pairObserver outerReport overlapCoordinates) overlapAgreement
overlapRepair = F.factorizedRefinement
  (λ v → sameValue (proj₁ (proj₂ v)) (proj₂ (proj₂ v))) (λ w → refl)

-- Deterministic toy feedback on the already-glued finite temporal carrier.
-- All toy actions are admitted by the existing deterministic bridge.
-- This is not a real-world permission or the general nondeterministic case.
data Action : Set where hold publishFuture : Action

step : Action → Sheaf.GlobalSection → Sheaf.GlobalSection
step hold w = w
step publishFuture (Sheaf.globalSection p o f) = Sheaf.globalSection p f f

label : Action → String
label hold = "hold"
label publishFuture = "publish retained future"

futureCode : Sheaf.GlobalSection → Sheaf.PNFValue × Sheaf.PNFValue
futureCode w = Sheaf.globalOverlap w , Sheaf.globalFuture w

futureCodeStep : Action → Sheaf.GlobalSection → (Sheaf.PNFValue × Sheaf.PNFValue)
futureCodeStep a w = futureCode (step a w)

advanceCode : Action → (Sheaf.PNFValue × Sheaf.PNFValue) →
  (Sheaf.PNFValue × Sheaf.PNFValue)
advanceCode hold c = c
advanceCode publishFuture (o , f) = f , f

codeCommutes : (a : Action) (w : Sheaf.GlobalSection) →
  futureCode (step a w) ≡ advanceCode a (futureCode w)
codeCommutes hold w = refl
codeCommutes publishFuture (Sheaf.globalSection p o f) = refl

traceCodeEqual :
  (actions : List Action) (l r : Sheaf.GlobalSection) →
  futureCode l ≡ futureCode r →
  futureCode (Trace.run step actions l) ≡ futureCode (Trace.run step actions r)
traceCodeEqual [] l r same = same
traceCodeEqual (a ∷ rest) l r same =
  traceCodeEqual rest (step a l) (step a r)
    (trans (codeCommutes a l)
      (trans (cong (advanceCode a) same) (sym (codeCommutes a r))))

futureCodeSafe :
  Future.FutureLanguageSafeProjection
    (Bridge.deterministicSystem step label) Sheaf.globalOverlap futureCode
futureCodeSafe = Future.futureLanguageSafeProjection λ {left} {right} same →
  Bridge.traceEquivalentImpliesCanonicalFutureEquivalent
    {observe = Sheaf.globalOverlap} {step = step} {label = label}
    (λ actions → cong proj₁ (traceCodeEqual actions left right same))

overlapOnlyNotFutureSafe :
  Future.FutureLanguageSafeProjection
    (Bridge.deterministicSystem step label) Sheaf.globalOverlap Sheaf.globalOverlap → ⊥
overlapOnlyNotFutureSafe safe =
  different (Bridge.canonicalFutureEquivalentImpliesTraceEquivalent
    {observe = Sheaf.globalOverlap} {step = step} {label = label}
    (Future.kernelContainedInFutureEquivalence safe
      {left = Ambiguity.firstGlobal} {right = Ambiguity.secondGlobal} refl)
    (publishFuture ∷ []))
  where
    different : Sheaf.absent ≡ Sheaf.present → ⊥
    different ()

-- Scope changes reopen a declared dependency closure, not every local item.
data Artifact : Set where
  overlapRestriction interfaceCompatibility parentConsumer unrelatedLocal : Artifact

data Depends : Artifact → Artifact → Set where
  checkOverlap : Depends overlapRestriction interfaceCompatibility
  checkParent : Depends interfaceCompatibility parentConsumer

scopeChangeReopensParent : Dep.ReopeningObligation Depends overlapRestriction parentConsumer
scopeChangeReopensParent =
  Dep.obligationsCompose (Dep.oneEdgeCreatesReopeningObligation checkOverlap)
    (Dep.oneEdgeCreatesReopeningObligation checkParent)

noParentOutgoing : ∀ {a} → Depends parentConsumer a → ⊥
noParentOutgoing ()

noParentToUnrelated : Dep.AffectedClosure Depends parentConsumer unrelatedLocal → ⊥
noParentToUnrelated (Dep.affectedStep edge rest) = noParentOutgoing edge

noCompatibilityToUnrelated :
  Dep.AffectedClosure Depends interfaceCompatibility unrelatedLocal → ⊥
noCompatibilityToUnrelated (Dep.affectedStep checkParent rest) = noParentToUnrelated rest

noOverlapToUnrelated :
  Dep.AffectedClosure Depends overlapRestriction unrelatedLocal → ⊥
noOverlapToUnrelated (Dep.affectedStep checkOverlap rest) = noCompatibilityToUnrelated rest

-- This negative path is exact only for the declared synthetic graph.
-- Actual ESD source joins still require same-source membership and reviewed
-- evidence; authority and consent are not manufactured by compatibility.
