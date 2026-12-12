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
