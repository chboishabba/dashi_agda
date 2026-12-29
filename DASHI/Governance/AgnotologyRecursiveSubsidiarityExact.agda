module DASHI.Governance.AgnotologyRecursiveSubsidiarityExact where

open import DASHI.Core.Prelude
import DASHI.Core.ConsumerDescentMinimalObserverExact as D
import DASHI.Core.ObserverFactorizedRefinementExact as F
import DASHI.Core.ObserverRefinementLatticeExact as O
import DASHI.Core.ConsumerFibreRepairExact as Repair
import DASHI.Core.GovernedObservationProvenanceExact as Provenance
import DASHI.Governance.FederatedSubsidiarityGovernanceExact as Federation
import DASHI.Governance.BoloBoloSubsidiarityIncidenceBridgeExact as Bolo
import DASHI.Governance.AgnotologyCyberneticSubsidiarityFeedbackExact as Cyber
import DASHI.Governance.AgnotologyConsumerRelativeCoarseGrainingBidiExact as A
import DASHI.Governance.AgnotologyDistributedEpistemicAuditExact as Distributed

-- Original DASHI application, 2026-12-08, ChatGPT assistance.
-- Beer/Cybersyn and p.m./bolo'bolo motivate recursive coordination.
-- The theorem uses the canonical factorisation owner and requires a
-- shared world carrier, real supplied interface observations, and a
-- decoder at each merge. No global authority or empirical locality follows.

-- A certificate tree is indexed by the actual summary at its root.
-- A branch must exhibit a decoder from both child summaries AND its
-- interface observation; compatibility is not inferred from locality.
data SummaryTree (W : Set) : {S : Set} → (W → S) → Set₁ where
  leaf : ∀ {S : Set} (o : W → S) → SummaryTree W o
  branch : ∀ {L R I S : Set}
    {left : W → L} {right : W → R} {parent : W → S}
    (seam : W → I) →
    SummaryTree W left → SummaryTree W right →
    D.FactorsThrough (O.pairObserver (O.pairObserver left right) seam) parent →
    SummaryTree W parent

-- Keep precisely the declared leaf observations and interfaces.
TreeSurface :
  ∀ {W S : Set} {o : W → S} → SummaryTree W o → Set
TreeSurface (leaf {S} _) = S
TreeSurface (branch {I = I} _ l r _) =
  (TreeSurface l × TreeSurface r) × I

treeObserve :
  ∀ {W S : Set} {o : W → S} (tree : SummaryTree W o) →
  W → TreeSurface tree
treeObserve (leaf o) w = o w
treeObserve (branch seam l r _) w =
  (treeObserve l w , treeObserve r w) , seam w

-- Structural induction over arbitrary finite binary federation trees.
-- Each step composes the original factorised refinement; no independent
-- premise about global sufficiency is smuggled into the recursion.
treeDecoder :
  ∀ {W S : Set} {o : W → S} (tree : SummaryTree W o) →
  D.FactorsThrough (treeObserve tree) o
treeDecoder (leaf o) = F.identityFactorizedRefinement o
treeDecoder (branch seam l r merge) =
  F.composeFactorizedRefinement merge
    (F.factorizedRefinement
      (λ v →
        (F.factor (treeDecoder l) (proj₁ (proj₁ v)) ,
         F.factor (treeDecoder r) (proj₂ (proj₁ v))) , proj₂ v)
      (λ w → cong₂ _,_
        (cong₂ _,_ (F.factorizes (treeDecoder l) w)
                  (F.factorizes (treeDecoder r) w)) refl))

-- Any further declared consumer of the root is preserved, not arbitrary
-- future questions, permissions, or epistemic status.
rootConsumerPreserved :
  ∀ {W S Q : Set} {o : W → S} {q : W → Q}
    (tree : SummaryTree W o) →
  D.FactorsThrough o q → D.FactorsThrough (treeObserve tree) q
rootConsumerPreserved tree consumer =
  F.composeFactorizedRefinement consumer (treeDecoder tree)

-- Two local communities each have one unit of demand in one of two slots.
-- Their local workload counts are identical. Their recorded local dissent
-- bits are retained. A shared-resource condition and temporal alignment
-- determine the narrowly declared concurrent-demand conflict.
record InterfaceWorld : Set where
  constructor interfaceWorld
  field
    leftSlot rightSlot sharedResource leftDissent rightDissent : Bool

open InterfaceWorld public

both : Bool → Bool → Bool
both true b = b
both false _ = false

sameSlot : Bool → Bool → Bool
sameSlot false false = true
sameSlot true true = true
sameSlot _ _ = false

leftLocal rightLocal : InterfaceWorld → Nat × Bool
leftLocal w = 1 , leftDissent w
rightLocal w = 1 , rightDissent w

localJoin : InterfaceWorld → (Nat × Bool) × (Nat × Bool)
localJoin = O.pairObserver leftLocal rightLocal

coarse : InterfaceWorld → ((Nat × Bool) × (Nat × Bool)) × Bool
coarse = O.pairObserver localJoin sharedResource

alignment : InterfaceWorld → Bool
alignment w = sameSlot (leftSlot w) (rightSlot w)

conflict : InterfaceWorld → Bool
conflict w = both (sharedResource w) (alignment w)

alignedShared staggeredShared : InterfaceWorld
alignedShared = interfaceWorld false false true false true
staggeredShared = interfaceWorld false true true false true

crossScaleCollision : D.ConsumerNonDescentWitness coarse conflict
crossScaleCollision = D.consumerNonDescentWitness
  alignedShared staggeredShared refl (λ ())

localSummariesNotExternality :
  D.FactorsThrough coarse conflict → ⊥
localSummariesNotExternality =
  D.nonDescentWitnessBlocksFactorization crossScaleCollision

-- The independent relative timing coordinate is not the conflict label.
-- It is reusable even when there is currently no shared resource.
seamObserver : InterfaceWorld → Bool × Bool
seamObserver = O.pairObserver sharedResource alignment

mergeSummary :
  D.FactorsThrough (O.pairObserver localJoin seamObserver) conflict
mergeSummary = F.factorizedRefinement
  (λ v → both (proj₁ (proj₂ v)) (proj₂ (proj₂ v)))
  (λ w → refl)

localTree : SummaryTree InterfaceWorld conflict
localTree = branch seamObserver (leaf leftLocal) (leaf rightLocal) mergeSummary

externalityRecovered :
  D.FactorsThrough (treeObserve localTree) conflict
externalityRecovered = treeDecoder localTree

everySufficientRepairSeparatesAlignmentWitness :
  ∀ {Residual : Set} {residual : InterfaceWorld → Residual} →
  D.ConsumerSufficient (O.pairObserver coarse residual) conflict →
  residual alignedShared ≡ residual staggeredShared → ⊥
everySufficientRepairSeparatesAlignmentWitness =
  Repair.refinementRepairSeparatesWitness crossScaleCollision

-- A current conflict-free report can hide a live future interface debt.
-- The synthetic transition changes a resource-sharing flag; it is not
-- a real intervention, nor a claim of permission or viability.
activateSharing : InterfaceWorld → InterfaceWorld
activateSharing (interfaceWorld l r _ dl dr) = interfaceWorld l r true dl dr

alignedSeparate staggeredSeparate : InterfaceWorld
alignedSeparate = interfaceWorld false false false false true
staggeredSeparate = interfaceWorld false true false false true

currentReport : InterfaceWorld →
  (((Nat × Bool) × (Nat × Bool)) × Bool) × Bool
currentReport = O.pairObserver coarse conflict

currentReportNotFutureConflict :
  A.TemporalSquare currentReport activateSharing conflict → ⊥
currentReportNotFutureConflict =
  D.nonDescentWitnessBlocksFactorization
    (D.consumerNonDescentWitness alignedSeparate staggeredSeparate refl (λ ()))

alignmentPreservesFutureConflict :
  A.TemporalSquare (O.pairObserver currentReport alignment) activateSharing conflict
alignmentPreservesFutureConflict = F.factorizedRefinement proj₂ proof
  where
    proof : (w : InterfaceWorld) → conflict (activateSharing w) ≡ alignment w
    proof (interfaceWorld l r shared dl dr) = refl

-- Keep existing governed-provenance and federation/action gate owners.
-- No equality of value summaries alone establishes authority, permission,
-- source lineage, or safe downstream use.
federatedBoundary : Federation.FederatedGovernanceBoundary
federatedBoundary = Federation.canonicalFederatedGovernanceBoundary
