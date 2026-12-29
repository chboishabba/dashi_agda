module DASHI.Biology.AliceBrownTranche8RemainingArtefactsExact where

open import Agda.Builtin.Bool using (Bool; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.String using (String)

import DASHI.Biology.AliceBrownTranche1TenSourcesExact as T
import DASHI.Biology.CrossPaperDialecticalDevelopment as Development

data OutputKind : Set where
  thesis : OutputKind
  researchReport : OutputKind
  practiceResource : OutputKind
  audiovisualResource : OutputKind

record Tranche8Source : Set₁ where
  constructor tranche8-source
  field
    sourceKey : String
    sourceTitle : String
    sourceAuthors : List String
    sourceVenue : String
    sourceYear : Nat
    sourceIdentifier : String
    outputKind : OutputKind
    sourceContribution : String
    sourceBoundary : String
    priorArtAnchor : T.PriorArtAnchor
    claimRegister : Development.ClaimRegister
    sourceRecordIsNotCrossPaperInference : Bool
    sourceRecordIsNotCrossPaperInferenceIsTrue :
      sourceRecordIsNotCrossPaperInference ≡ true

open Tranche8Source public

phdThesis2012 : Tranche8Source
phdThesis2012 = tranche8-source
  "phd-new-frontier-2012"
  "The new frontier: A social ecological exploration of factors impacting on parental support for the active play of young children within the micro-environment of the family home"
  ("Alice Brown" ∷ [])
  "University of Southern Queensland"
  2012
  ""
  thesis
  "Develops a social-ecological account of factors shaping parental support for young children’s active play."
  "The thesis is a bounded doctoral study; its conceptual and empirical claims retain their population, setting, design and timeframe."
  T.ecologyOfDataAnchor
  Development.sourcePaperClaim
  true refl

transitionRetentionReport2006 : Tranche8Source
transitionRetentionReport2006 = tranche8-source
  "transition-retention-undergraduate-report-2006"
  "Investigating transition to and retention in undergraduate studies at the University of Southern Queensland"
  ("J. Taylor" ∷ "Jill Lawrence" ∷ "A. Plank" ∷ "D. Dowling" ∷ "P. McIlveen" ∷ "M. Baass" ∷ "Alice Brown" ∷ "G. Betros" ∷ "W. Kyle" ∷ "S. Milroy" ∷ "K. Stapleton" ∷ "L. Parker" ∷ [])
  "University of Southern Queensland"
  2006
  "http://www.usq.edu.au/resources/transretfinalreporttoltec2006.pdf"
  researchReport
  "Reports factors associated with transition to and retention in undergraduate study."
  "The report is an institutional study and does not by itself establish general retention laws or effects outside its design."
  T.engagementObservationAnchor
  Development.sourcePaperClaim
  true refl

connectingWithKidsCards2009 : Tranche8Source
connectingWithKidsCards2009 = tranche8-source
  "connecting-with-kids-cards-2009"
  "Connecting with Kids Cards"
  ("Alice Brown" ∷ [])
  "University of Southern Queensland"
  2009
  ""
  practiceResource
  "Develops a resource to support active play and bonding opportunities with parents, primary carers and support staff."
  "A resource encodes a practice possibility; it is not itself evidence of universal bonding or developmental efficacy."
  T.ecologyOfDataAnchor
  Development.sourcePaperClaim
  true refl

infantMassageNappyAerobics2007 : Tranche8Source
infantMassageNappyAerobics2007 = tranche8-source
  "infant-massage-nappy-aerobics-2007"
  "Infant Massage and Nappy Aerobics DVD"
  ("Alice Brown" ∷ [])
  "University of Southern Queensland"
  2007
  ""
  audiovisualResource
  "Uses audiovisual communication to support infant massage and nappy-aerobics practice."
  "Audiovisual delivery is preserved as an artefact type; it does not establish uptake, safety or outcome without separate evidence."
  T.ecologyOfDataAnchor
  Development.sourcePaperClaim
  true refl

quality-care-early-childhood-2006 : Tranche8Source
quality-care-early-childhood-2006 = tranche8-source
  "quality-care-early-childhood-dvd-2006"
  "Perspectives on quality care and early childhood"
  ("Alice Brown" ∷ [])
  "Marcom Projects, Eight Mile Plains, Queensland"
  2006
  ""
  audiovisualResource
  "Provides an audiovisual account of perspectives on quality care and early childhood."
  "The artefact records a perspective and communicative intervention; it is not equivalent to a measured quality-care outcome."
  T.ecologyOfDataAnchor
  Development.sourcePaperClaim
  true refl

tranche8Sources : List Tranche8Source
tranche8Sources =
  phdThesis2012
  ∷ transitionRetentionReport2006
  ∷ connectingWithKidsCards2009
  ∷ infantMassageNappyAerobics2007
  ∷ quality-care-early-childhood-2006
  ∷ []

tranche8SourceCount : Nat
tranche8SourceCount = 5

tranche8SourceCountIsFive : tranche8SourceCount ≡ 5
tranche8SourceCountIsFive = refl

allTranche8RowsRejectCrossPaperPromotion : Bool
allTranche8RowsRejectCrossPaperPromotion = true

allTranche8RowsRejectCrossPaperPromotionIsTrue :
  allTranche8RowsRejectCrossPaperPromotion ≡ true
allTranche8RowsRejectCrossPaperPromotionIsTrue = refl

tranche8Boundary : String
tranche8Boundary =
  "These records preserve thesis, report, practice-resource and audiovisual-resource types. They do not infer efficacy from artefact existence or collapse doctoral research into later outputs."
