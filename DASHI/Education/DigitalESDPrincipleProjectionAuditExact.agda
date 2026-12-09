module DASHI.Education.DigitalESDPrincipleProjectionAuditExact where

-- Johl Brown / DASHI. Finite audit of the EXISTING authored source-support
-- and scaling/constraint incidences. No empirical mechanism or minimal
-- pedagogical basis follows from distinguishing seven authored labels.
-- Original scholarship, actual source membership and review remain owned
-- by the canonical registries and evidence-bearing world.

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.String using (String; primStringEquality)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (cong)

import DASHI.Biology.EducationCorpusSourceRegistry as S
import DASHI.Education.DigitalESDTransferablePedagogicalPrinciplesExact as P
import DASHI.Education.DigitalESDTransformativePrincipleMatrixExact as M
import DASHI.Education.DigitalInnovationESDTransformationExact as T
import DASHI.Education.DigitalESDAllSourceSupportHyperedgesExact as G
import DASHI.Education.DigitalESDWorldSourceCoverageCensusExact as L
import DASHI.Education.DigitalESDJointHyperfabricConsumerExact as J
import DASHI.Education.DigitalESDEfSIndependentChallengeExact as E
import DASHI.Core.IntersectionalNonFactorability as INF
import DASHI.Core.ConsumerIndexedResidualRefinementExact as R
import DASHI.Core.ObserverRefinementLatticeExact as O

Principle : Set
Principle = P.TransferablePedagogicalPrinciple

p1 p2 p3 p4 p5 p6 p7 : Principle
p1 = P.situatedRelationalEngagement
p2 = P.feedbackAsRevisableSignal
p3 = P.constitutiveLearnerAgency
p4 = P.adaptiveSupportWithLocalChoice
p5 = P.pluralSituatedObservers
p6 = P.contextualCustodianship
p7 = P.iterativeEvidenceReturnAndRecharting

matrixRow : Principle → M.PrincipleConstraintRow
matrixRow P.situatedRelationalEngagement = M.situatedRelationalEngagementConstraintRow
matrixRow P.feedbackAsRevisableSignal = M.feedbackAsRevisableSignalConstraintRow
matrixRow P.constitutiveLearnerAgency = M.constitutiveLearnerAgencyConstraintRow
matrixRow P.adaptiveSupportWithLocalChoice = M.adaptiveSupportWithLocalChoiceConstraintRow
matrixRow P.pluralSituatedObservers = M.pluralSituatedObserversConstraintRow
matrixRow P.contextualCustodianship = M.contextualCustodianshipConstraintRow
matrixRow P.iterativeEvidenceReturnAndRecharting = M.iterativeEvidenceReturnAndRechartingConstraintRow

supportKeys : Principle → List String
supportKeys p = L.map S.paperKey (P.sourceSupports (G.canonicalRowFor p))

sourceKeys : List String
sourceKeys = L.map S.paperKey S.canonicalEducationCorpusPapers

scalingView : Principle → List T.ScalingCondition
scalingView p = M.scalingConditions (matrixRow p)

constraintKeys : Principle → List String
constraintKeys p = L.map M.constraintName (M.constraints (matrixRow p))

allConstraintKeys : List String
allConstraintKeys = L.map M.constraintName
  (M.socialEquityAndInclusion ∷ M.epistemicAgencyAndPublicGovernance ∷
   M.environmentalLifecycleAndCircularity ∷ M.economicTCOAndProcurement ∷
   M.infrastructureOpennessAndInteroperability ∷
   M.institutionalDurabilityAndMonitoring ∷
   M.intergenerationalOptionPreservation ∷ [])

contains : String → List String → Bool
contains key [] = false
contains key (x ∷ xs) with primStringEquality key x
... | true = true
... | false = contains key xs

signature : (Principle → List String) → List String → Principle → List Bool
signature view axes p = L.map (λ key → contains key (view p)) axes

eqBits : List Bool → List Bool → Bool
eqBits [] [] = true
eqBits (true ∷ xs) (true ∷ ys) = eqBits xs ys
eqBits (false ∷ xs) (false ∷ ys) = eqBits xs ys
eqBits _ _ = false

hasBits : List Bool → List (List Bool) → Bool
hasBits x [] = false
hasBits x (y ∷ ys) with eqBits x y
... | true = true
... | false = hasBits x ys

distinct : List (List Bool) → Bool
distinct [] = true
distinct (x ∷ xs) with hasBits x xs
... | true = false
... | false = distinct xs

separatesLabels : (Principle → List String) → List String → Bool
separatesLabels view axes =
  distinct (L.map (signature view axes) P.canonicalTransferablePrinciples)

subsets : {A : Set} → List A → List (List A)
subsets [] = [] ∷ []
subsets (x ∷ xs) =
  L._++_ (subsets xs) (L.map (λ ys → x ∷ ys) (subsets xs))

atSize : Nat → Nat → Bool
atSize zero zero = true
atSize (suc n) (suc m) = atSize n m
atSize _ _ = false

countAtSize :
  (Principle → List String) → Nat → List (List String) → Nat
countAtSize view n [] = zero
countAtSize view n (xs ∷ xss) with atSize n (L.length xs)
... | false = countAtSize view n xss
... | true with separatesLabels view xs
...   | false = countAtSize view n xss
...   | true = suc (countAtSize view n xss)

sourceSeparationCounts : List Nat
sourceSeparationCounts =
  L.map (λ n → countAtSize supportKeys n (subsets sourceKeys))
    (0 ∷ 1 ∷ 2 ∷ 3 ∷ 4 ∷ [])

constraintSeparationCounts : List Nat
constraintSeparationCounts =
  L.map (λ n → countAtSize constraintKeys n (subsets allConstraintKeys))
    (0 ∷ 1 ∷ 2 ∷ 3 ∷ 4 ∷ [])

-- Exact finite authored-incidence tests, source-written pending kernel run.
sourceSubsetsCount : L.length (subsets sourceKeys) ≡ 512
sourceSubsetsCount = refl

constraintSubsetsCount : L.length (subsets allConstraintKeys) ≡ 128
constraintSubsetsCount = refl

sourceMinimumWithinDeclaredColumns :
  sourceSeparationCounts ≡ (0 ∷ 0 ∷ 0 ∷ 0 ∷ 6 ∷ [])
sourceMinimumWithinDeclaredColumns = refl

constraintMinimumWithinDeclaredColumns :
  constraintSeparationCounts ≡ (0 ∷ 0 ∷ 0 ∷ 0 ∷ 1 ∷ [])
constraintMinimumWithinDeclaredColumns = refl

fourConstraintFingerprint : List String
fourConstraintFingerprint = L.map M.constraintName
  (M.institutionalDurabilityAndMonitoring ∷ M.epistemicAgencyAndPublicGovernance ∷
   M.intergenerationalOptionPreservation ∷ M.economicTCOAndProcurement ∷ [])

fourConstraintFingerprintSeparates :
  separatesLabels constraintKeys fourConstraintFingerprint ≡ true
fourConstraintFingerprintSeparates = refl

-- Three equivalence classes of the actual scaling view (list order retained).
sameScaling14 : scalingView p1 ≡ scalingView p4
sameScaling14 = refl
sameScaling25 : scalingView p2 ≡ scalingView p5
sameScaling25 = refl
sameScaling26 : scalingView p2 ≡ scalingView p6
sameScaling26 = refl
sameScaling27 : scalingView p2 ≡ scalingView p7
sameScaling27 = refl

scaling13Different : scalingView p1 ≡ scalingView p3 → ⊥
scaling13Different ()
scaling12Different : scalingView p1 ≡ scalingView p2 → ⊥
scaling12Different ()
scaling23Different : scalingView p2 ≡ scalingView p3 → ⊥
scaling23Different ()

-- P7's declared support includes all three P2 source keys, plus online support.
allIncluded : List String → List String → Bool
allIncluded [] ys = true
allIncluded (x ∷ xs) ys with contains x ys
... | false = false
... | true = allIncluded xs ys

feedbackSupportIncludedInRevision :
  allIncluded (supportKeys p2) (supportKeys p7) ≡ true
feedbackSupportIncludedInRevision = refl

-- Concrete repair of authored metadata for declared consumers; no observed
-- ecological effect, burden, or pedagogy is inferred from these flags.
constraintConsumer : M.SustainabilityConstraint → Principle → Bool
constraintConsumer c p = contains (M.constraintName c) (constraintKeys p)

ecologicalConsumer : Principle → Bool
ecologicalConsumer = constraintConsumer M.environmentalLifecycleAndCircularity

temporalConsumer : Principle → Bool
temporalConsumer = constraintConsumer M.intergenerationalOptionPreservation

costConsumer : Principle → Bool
costConsumer = constraintConsumer M.economicTCOAndProcurement

ecologicalCollision : R.ConsumerRelevantCollision scalingView ecologicalConsumer
ecologicalCollision = R.consumer-relevant-collision p2 p5 sameScaling25 (λ ())

temporalCollision : R.ConsumerRelevantCollision scalingView temporalConsumer
temporalCollision = R.consumer-relevant-collision p2 p7 sameScaling27 (λ ())

costCollision : R.ConsumerRelevantCollision scalingView costConsumer
costCollision = R.consumer-relevant-collision p1 p4 sameScaling14 (λ ())

constraintRepair :
  (c : M.SustainabilityConstraint) →
  R.ResidualRepair scalingView constraintKeys (constraintConsumer c)
constraintRepair c = R.residual-repair
  (λ x y same →
    cong (contains (M.constraintName c))
      (O.pairRefinesRight scalingView constraintKeys x y same))

ecologicalStrictRefinement :
  O.StrictRefinement scalingView (O.pairObserver scalingView constraintKeys)
ecologicalStrictRefinement =
  R.consumerRelevantResidualGivesStrictRefinement ecologicalCollision
    (constraintRepair M.environmentalLifecycleAndCircularity)

temporalResidualNecessary :
  {Surface : Set} {observe : Principle → Surface} →
  R.ConsumerSufficient observe temporalConsumer →
  observe p2 ≡ observe p7 → ⊥
temporalResidualNecessary =
  R.everySufficientObserverSeparatesRelevantCollision temporalCollision

-- Same seven readouts, IF they are all derived from the pairwise shadow,
-- cannot recover the existing three-way interaction. Conditional only:
-- the actual seven principles have not been proved to be such a shadow.
pairwiseReadoutsCannotRecoverTriple :
  (readouts : J.PairwiseSummary → List Bool) →
  INF.FactorsThrough (λ pop → readouts (J.pairwiseSummary pop))
    J.threeWayPattern → ⊥
pairwiseReadoutsCannotRecoverTriple =
  J.relabelledPairwiseTablesCannotRecoverThirdOrder

ecologicalRequirementUnmatched :
  E.ComparisonReceipt.outcome E.ecologicalComparison ≡ E.unmatchedEfSRequirement
ecologicalRequirementUnmatched = refl
