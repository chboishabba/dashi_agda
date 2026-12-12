module DASHI.Education.IntersectionalPublishedAggregateObstructionExact where

-- Johl Brown / DASHI. Synthetic completions of Getenet et al. (2026)
-- Table 2, not reconstructed participant records. Only the aggregate
-- constraints are held fixed; individual narrative evidence is not imputed.
-- DOI 10.1080/01587919.2026.2669288, Results, Table 2.
open import Agda.Builtin.Nat using (Nat; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Empty using (⊥)
import DASHI.Core.IntersectionalNonFactorability as F
import DASHI.Education.DigitalESDGetenetSourcePartCandidateExact as G

data Completion : Set where
  disjoint overlap : Completion

-- Only nonzero double-coded pairs in these two constructions:
-- A = autonomy, B = resources, C = interaction, D = scaffolding.
record Counts : Set where
  constructor counts
  field
    a b c d e f g ad bc : Nat

open Counts public

completion : Completion → Counts
completion disjoint = counts 56 126 146 55 115 26 15 45 0
completion overlap  = counts 101 81 101 100 115 26 15 0 45

record Report : Set where
  constructor report
  field
    aTotal bTotal cTotal dTotal eTotal fTotal gTotal rows doubles : Nat

observe : Completion → Report
observe x = report
  (a t + ad t) (b t + bc t) (c t + bc t) (d t + ad t)
  (e t) (f t) (g t)
  (a t + b t + c t + d t + e t + f t + g t + ad t + bc t)
  (ad t + bc t)
  where
  t = completion x

publishedTable : Report
publishedTable = report 101 126 146 100 115 26 15 584 45

leftMatches : observe disjoint ≡ publishedTable
leftMatches = refl

rightMatches : observe overlap ≡ publishedTable
rightMatches = refl

reportedAssignmentReconciliation :
  G.reportedCategoryAssignmentCount ≡ G.reportedResponseAssignmentCount
reportedAssignmentReconciliation = G.reportedThemeAccountingReconciles

jointResourceCommunityCount : Completion → Nat
jointResourceCommunityCount x = bc (completion x)

differentJoint : jointResourceCommunityCount disjoint ≡ jointResourceCommunityCount overlap → ⊥
differentJoint ()

publishedTableCollision :
  F.NonFactorabilityWitness observe jointResourceCommunityCount
publishedTableCollision = F.nonFactorabilityWitness disjoint overlap refl differentJoint

publishedTableInsufficient :
  F.FactorsThrough observe jointResourceCommunityCount → ⊥
publishedTableInsufficient = F.witnessRulesOutEveryFlatFactorisation publishedTableCollision

-- Instrument design control, not an official IBQ.2 scoring instruction
-- or a claim about its validated factor membership. Two independently
-- retained coordinates stand for prevention and disclosure response.
-- Smith/Freyd (2017), DOI 10.1080/10926771.2017.1322654;
-- Reffi/Pinciotti/Orcutt (2021), DOI 10.1177/0886260518805771.
data Profile : Set where
  preventionOnly responseOnly : Profile

totalEndorsements : Profile → Nat
totalEndorsements _ = 1

data ResponseNeed : Set where
  preventionReview disclosureReview : ResponseNeed

responseQuestion : Profile → ResponseNeed
responseQuestion preventionOnly = preventionReview
responseQuestion responseOnly = disclosureReview

differentNeed : preventionReview ≡ disclosureReview → ⊥
differentNeed ()

instrumentCollision :
  F.NonFactorabilityWitness totalEndorsements responseQuestion
instrumentCollision = F.nonFactorabilityWitness preventionOnly responseOnly refl differentNeed

totalInsufficient :
  F.FactorsThrough totalEndorsements responseQuestion → ⊥
totalInsufficient = F.witnessRulesOutEveryFlatFactorisation instrumentCollision


-- Synthetic subgroup allocation of 100 positive labels, 42 recognised
-- in both cases (the scale is chosen only to illustrate reported 42%).
-- Group membership is not inferred from text or actual OEF data.
data Allocation : Set where
  groupMissed groupRecognised : Allocation

record SubgroupAllocation : Set where
  constructor allocation
  field
    groupTruePositive groupFalseNegative otherTruePositive otherFalseNegative : Nat

open SubgroupAllocation public

allocate : Allocation → SubgroupAllocation
allocate groupMissed = allocation 0 20 42 38
allocate groupRecognised = allocation 20 0 22 58

record PositiveMarginal : Set where
  constructor marginal
  field
    recognised missed : Nat

positiveMarginal : Allocation → PositiveMarginal
positiveMarginal x = marginal
  (groupTruePositive (allocate x) + otherTruePositive (allocate x))
  (groupFalseNegative (allocate x) + otherFalseNegative (allocate x))

groupRecognition : Allocation → Nat
groupRecognition x = groupTruePositive (allocate x)

differentGroupRecognition : groupRecognition groupMissed ≡ groupRecognition groupRecognised → ⊥
differentGroupRecognition ()

marginalRecallCollision :
  F.NonFactorabilityWitness positiveMarginal groupRecognition
marginalRecallCollision =
  F.nonFactorabilityWitness groupMissed groupRecognised refl differentGroupRecognition

marginalRecallInsufficient :
  F.FactorsThrough positiveMarginal groupRecognition → ⊥
marginalRecallInsufficient =
  F.witnessRulesOutEveryFlatFactorisation marginalRecallCollision

-- MSPSS-inspired analytical control: retain source of perceived support.
-- Not official scoring, psychometric evidence, or a claim that one
-- source of support is inherently safer than another.
data SupportAllocation : Set where
  familyOnly friendsOnly : SupportAllocation

supportTotal : SupportAllocation → Nat
supportTotal _ = 3

familyCoordinate : SupportAllocation → Nat
familyCoordinate familyOnly = 3
familyCoordinate friendsOnly = 0

differentFamilySupport : familyCoordinate familyOnly ≡ familyCoordinate friendsOnly → ⊥
differentFamilySupport ()

supportSourceCollision : F.NonFactorabilityWitness supportTotal familyCoordinate
supportSourceCollision =
  F.nonFactorabilityWitness familyOnly friendsOnly refl differentFamilySupport

supportTotalInsufficient :
  F.FactorsThrough supportTotal familyCoordinate → ⊥
supportTotalInsufficient =
  F.witnessRulesOutEveryFlatFactorisation supportSourceCollision
