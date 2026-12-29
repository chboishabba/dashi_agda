module DASHI.Biology.AliceBrownTranche9PresentationsExact where

open import Agda.Builtin.Bool using (Bool; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.String using (String)

import DASHI.Biology.AliceBrownTranche1TenSourcesExact as T
import DASHI.Biology.CrossPaperDialecticalDevelopment as Development

data PresentationKind : Set where
  keynote : PresentationKind
  webinar : PresentationKind
  guestPresentation : PresentationKind
  professionalDevelopment : PresentationKind
  conferencePresentation : PresentationKind
  workshopAndKeynote : PresentationKind

record PresentationSource : Set₁ where
  constructor presentation-source
  field
    sourceKey : String
    sourceTitle : String
    sourceAuthors : List String
    sourceVenue : String
    sourceYear : Nat
    sourceIdentifier : String
    presentationKind : PresentationKind
    sourceContribution : String
    sourceBoundary : String
    priorArtAnchor : T.PriorArtAnchor
    claimRegister : Development.ClaimRegister
    sourceRecordIsNotCrossPaperInference : Bool
    sourceRecordIsNotCrossPaperInferenceIsTrue :
      sourceRecordIsNotCrossPaperInference ≡ true

open PresentationSource public

peerEngagedLearning2026 : PresentationSource
peerEngagedLearning2026 = presentation-source
  "peer-engaged-learning-2026"
  "Precursors and strategies for supporting successful peer engaged learning"
  ("Alice Brown" ∷ [])
  "Southern Cross University Learning and Teaching Week"
  2026
  ""
  keynote
  "Records a keynote translating research-informed strategies for peer engaged learning."
  "The keynote is evidence of invited dissemination, not a standalone outcome evaluation."
  T.oerFrameworkAnchor
  Development.sourcePaperClaim
  true refl

sotLPlaceLegacy2025 : PresentationSource
sotLPlaceLegacy2025 = presentation-source
  "sotl-place-legacy-2025"
  "SoTL – Finding your place and leaving your legacy"
  ("Alice Brown" ∷ [])
  "TAFE Learning and Teaching Conference"
  2025
  ""
  keynote
  "Records a keynote on locating and sustaining a SoTL identity."
  "The keynote supports esteem and translation claims but does not replace evidence of participant outcomes."
  T.oerFrameworkAnchor
  Development.sourcePaperClaim
  true refl

fiveCsResearch2025 : PresentationSource
fiveCsResearch2025 = presentation-source
  "five-cs-research-2025"
  "The 5C’s for an impactful research project"
  ("Alice Brown" ∷ "Olga Kozar" ∷ [])
  "National HERDSA webinar"
  2025
  ""
  webinar
  "Records a national webinar on research-project design."
  "A webinar is an influence and dissemination artefact; attendance or reception requires separate evidence."
  T.oerFrameworkAnchor
  Development.sourcePaperClaim
  true refl

traumaToxicStress2023 : PresentationSource
traumaToxicStress2023 = presentation-source
  "trauma-toxic-stress-2023"
  "Bumps and roadblocks: The impact of trauma and toxic stress on children’s brain, development and learning"
  ("Alice Brown" ∷ [])
  "Western Australia Early Childhood Conference"
  2023
  ""
  guestPresentation
  "Translates research on trauma and toxic stress into early-childhood professional learning."
  "The presentation does not itself establish a clinical or developmental intervention effect."
  T.ecologyOfDataAnchor
  Development.sourcePaperClaim
  true refl

traumaBrain2021 : PresentationSource
traumaBrain2021 = presentation-source
  "trauma-brain-2021"
  "The impact of trauma on children’s brain development, health, and wellbeing"
  ("Alice Brown" ∷ [])
  "Healthy Kids PD Initiative / QLD Health"
  2021
  ""
  professionalDevelopment
  "Records professional development reaching 538 early-childhood educators."
  "The recorded attendance supports reach, not automatic learning, practice or child-outcome claims."
  T.ecologyOfDataAnchor
  Development.sourcePaperClaim
  true refl

connectingKidsTownsville2018 : PresentationSource
connectingKidsTownsville2018 = presentation-source
  "connecting-kids-townsville-2018"
  "Connecting with kids – Brain development, its potential, our responsibility"
  ("Alice Brown" ∷ [])
  "Townsville C & K Conference"
  2018
  ""
  conferencePresentation
  "Translates brain-development scholarship into early-childhood professional dialogue."
  "The CV entry is a presentation record; it is not treated as independent evidence of audience outcomes."
  T.ecologyOfDataAnchor
  Development.sourcePaperClaim
  true refl

connectingKidsFirst5Forever2018 : PresentationSource
connectingKidsFirst5Forever2018 = presentation-source
  "connecting-kids-first5-forever-2018"
  "Connecting with Kids – Supporting learning and brain development one experience at a time"
  ("Alice Brown" ∷ [])
  "First5 Forever Language and Literacy Conference, Dalby"
  2018
  ""
  workshopAndKeynote
  "Records a workshop/keynote translating brain-development research into practice."
  "The presentation does not by itself establish professional or child-level outcomes."
  T.ecologyOfDataAnchor
  Development.sourcePaperClaim
  true refl

powerLunches2014 : PresentationSource
powerLunches2014 = presentation-source
  "power-lunches-2014"
  "Power lunches with leaders of the future"
  ("Alice Brown" ∷ [])
  "Townsville C & K Conference"
  2014
  ""
  guestPresentation
  "Records invited professional dialogue about leadership and children’s futures."
  "The presentation is an esteem and dissemination record, not a measured leadership intervention."
  T.ecologyOfDataAnchor
  Development.sourcePaperClaim
  true refl

gladwrappedTAFE2013 : PresentationSource
gladwrappedTAFE2013 = presentation-source
  "gladwrapped-tafe-2013"
  "Gladwrapped, containerised or free-ranged kids – the impact of our world on active play"
  ("Alice Brown" ∷ [])
  "Southern Queensland Institute of TAFE Annual Conference"
  2013
  ""
  conferencePresentation
  "Records a conference presentation on social context and children’s active play."
  "The presentation preserves its argument and setting but is not treated as a new empirical study."
  T.ecologyOfDataAnchor
  Development.sourcePaperClaim
  true refl

gladwrappedInvitationPlay2012 : PresentationSource
gladwrappedInvitationPlay2012 = presentation-source
  "gladwrapped-invitation-to-play-2012"
  "Glad-wrapped, containerised or free-ranged kids – the impact of our world on active play"
  ("Alice Brown" ∷ [])
  "Invitation to Play Conference, H & CS Workforce Council"
  2012
  ""
  keynote
  "Records an invited keynote translating the active-play research programme into workforce dialogue."
  "Invitation status supports esteem; the presentation does not itself prove downstream practice effects."
  T.ecologyOfDataAnchor
  Development.sourcePaperClaim
  true refl

powerLunchesMCSA2011 : PresentationSource
powerLunchesMCSA2011 = presentation-source
  "power-lunches-mcsa-2011"
  "Power Lunches with Leaders of Tomorrow"
  ("Alice Brown" ∷ [])
  "Mobile Children Services Association of NSW annual meeting"
  2011
  ""
  keynote
  "Records invited keynote dissemination on leadership and children’s futures."
  "The keynote is not treated as an independent impact study."
  T.ecologyOfDataAnchor
  Development.sourcePaperClaim
  true refl

floatingClouds2009 : PresentationSource
floatingClouds2009 = presentation-source
  "floating-clouds-2009"
  "Floating on Clouds – Alleviating stress in children and carers using movement and relaxation"
  ("Alice Brown" ∷ [])
  "Mt Isa Children’s Services Conference"
  2009
  ""
  conferencePresentation
  "Records professional dissemination on movement, relaxation and stress."
  "The presentation does not independently establish efficacy or generalisability."
  T.ecologyOfDataAnchor
  Development.sourcePaperClaim
  true refl

tranche9Presentations : List PresentationSource
tranche9Presentations =
  peerEngagedLearning2026 ∷ sotLPlaceLegacy2025 ∷ fiveCsResearch2025
  ∷ traumaToxicStress2023 ∷ traumaBrain2021 ∷ connectingKidsTownsville2018
  ∷ connectingKidsFirst5Forever2018 ∷ powerLunches2014 ∷ gladwrappedTAFE2013
  ∷ gladwrappedInvitationPlay2012 ∷ powerLunchesMCSA2011 ∷ floatingClouds2009 ∷ []

tranche9PresentationCount : Nat
tranche9PresentationCount = 12

tranche9PresentationCountIsTwelve : tranche9PresentationCount ≡ 12
tranche9PresentationCountIsTwelve = refl

allTranche9RowsRejectCrossPaperPromotion : Bool
allTranche9RowsRejectCrossPaperPromotion = true

allTranche9RowsRejectCrossPaperPromotionIsTrue :
  allTranche9RowsRejectCrossPaperPromotion ≡ true
allTranche9RowsRejectCrossPaperPromotionIsTrue = refl

tranche9Boundary : String
tranche9Boundary =
  "Presentation records support dissemination, invited esteem and translation claims. They do not silently become empirical studies or automatic evidence of audience, practice or child outcomes."
