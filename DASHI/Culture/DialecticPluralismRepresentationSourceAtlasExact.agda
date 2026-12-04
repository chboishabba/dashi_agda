module DASHI.Culture.DialecticPluralismRepresentationSourceAtlasExact where

open import DASHI.Core.Prelude
open import Agda.Builtin.String using (String)

import DASHI.Core.AttributedSourceCore as Source
import DASHI.Core.GenericReceipt as GenericReceipt

------------------------------------------------------------------------
-- DIALECTIC / PLURALISM / REPRESENTATION SOURCE ATLAS
--
-- Attribution discipline:
--   historical author / artist / presenter
--   != later interpreter
--   != museum/publisher/access carrier
--   != DASHI formal construction
--   != universal doctrine or empirical law.
--
-- Where exact primary-text passage recovery is incomplete, the atlas says so
-- instead of silently promoting secondary scholarship into primary authorship.
------------------------------------------------------------------------

hegelDialecticsSecondarySource : Source.AttributedSource
hegelDialecticsSecondarySource =
  Source.mkNoDOISource
    "Julie E. Maybee"
    "Hegel's Dialectics"
    "Stanford Encyclopedia of Philosophy"
    "2016; substantive revision 2020"
    "https://plato.stanford.edu/entries/hegel-dialectics/"
    Source.academicArticleSource
    "secondary source for Hegelian dialectic as a contradictory/oppositional process; DASHI does not attribute the textbook thesis-antithesis-synthesis formula to Hegel on this basis"
    Source.publicAttribution

hegelPrimaryWorkCarrier : Source.AttributedSource
hegelPrimaryWorkCarrier =
  Source.mkNoDOISource
    "G. W. F. Hegel"
    "Science of Logic"
    "primary philosophical work; original German publication 1812-1816"
    "1812-1816"
    "https://www.marxists.org/reference/archive/hegel/works/hl/hlconten.htm"
    Source.academicBookSource
    "primary-work carrier for dialectic/negation/contradiction investigation; exact passage-level promotion remains a separate source-recovery obligation"
    Source.publicAttribution

zizekDialecticalMaterialismSource : Source.AttributedSource
zizekDialecticalMaterialismSource =
  Source.mkNoDOISource
    "Slavoj Žižek"
    "Less Than Nothing: Hegel and the Shadow of Dialectical Materialism"
    "Verso"
    "2012 / paperback 2013"
    "https://www.versobooks.com/en-gb/products/2241-less-than-nothing"
    Source.academicBookSource
    "primary author/publisher carrier showing Žižek explicitly frames the project through Hegel and dialectical materialism; exact substantive theses require passage-level receipts"
    Source.publicAttribution

hoeMathLevelsSource : Source.AttributedSource
hoeMathLevelsSource =
  Source.mkNoDOISource
    "hoe_math"
    "LEVELS [1: INTRODUCTION]"
    "itishoemath.com"
    "2025-2026 web publication; model circulated earlier in video/chart form"
    "https://itishoemath.com/levels-1-introduction/"
    Source.practitionerSource
    "presenter-owned explanation and simplification of staged psychological-development material; the presenter explicitly describes the model as theoretical and based on multiple researchers"
    Source.publicAttribution

hoeMathLevelsChartSource : Source.AttributedSource
hoeMathLevelsChartSource =
  Source.mkNoDOISource
    "hoe_math"
    "FREE Levels Chart"
    "itishoemath.com"
    "2025-2026"
    "https://itishoemath.com/free-levels-chart/"
    Source.practitionerSource
    "assembled pedagogical chart with separately labelled Spiral Dynamics, developmental-level and AQAL components; underlying named traditions retain their own source authorship"
    Source.publicAttribution

magrittePipeSource : Source.AttributedSource
magrittePipeSource =
  Source.mkNoDOISource
    "René Magritte"
    "The Treachery of Images (This is Not a Pipe)"
    "Los Angeles County Museum of Art collection record"
    "1929"
    "https://collections.lacma.org/object/31931"
    Source.institutionalSource
    "museum carrier for Magritte's work; bounded relevance is separation of represented object, image and linguistic inscription; museum interpretation is not silently promoted to artist-authored prose"
    Source.publicAttribution

duchampFountainSource : Source.AttributedSource
duchampFountainSource =
  Source.mkNoDOISource
    "Marcel Duchamp"
    "Fountain"
    "1917 readymade; museum documentation via SFMOMA/MoMA"
    "1917"
    "https://www.sfmoma.org/artwork/98.291"
    Source.institutionalSource
    "museum carrier for Duchamp's readymade challenge to object/art-status and artist-selection relations; later replicas/reconstructions retain their own object dates without replacing the 1917 work's historical attribution"
    Source.publicAttribution

kosuthChairSource : Source.AttributedSource
kosuthChairSource =
  Source.mkNoDOISource
    "Joseph Kosuth"
    "One and Three Chairs"
    "The Museum of Modern Art collection record"
    "1965"
    "https://www.moma.org/collection/works/81435"
    Source.institutionalSource
    "museum carrier for one chair presented across object, photograph and dictionary-definition registers; DASHI uses this only as representation-layer calibration"
    Source.publicAttribution

rauschenbergErasureSource : Source.AttributedSource
rauschenbergErasureSource =
  Source.mkNoDOISource
    "Robert Rauschenberg; source drawing by Willem de Kooning; label devised with Jasper Johns"
    "Erased de Kooning Drawing"
    "San Francisco Museum of Modern Art collection record"
    "1953"
    "https://www.sfmoma.org/artwork/98.298/"
    Source.institutionalSource
    "museum carrier for an artwork whose meaning depends on provenance, erasure event and label/history; authorship of component acts remains distributed rather than collapsed into one name"
    Source.publicAttribution

foucaultPipeSource : Source.AttributedSource
foucaultPipeSource =
  Source.mkNoDOISource
    "Michel Foucault; illustrations and letters by René Magritte; trans./ed. James Harkness"
    "This Is Not a Pipe"
    "University of California Press; French original Ceci n'est pas une pipe, Fata Morgana 1973"
    "1973; English edition 1983; later UC Press editions"
    "https://www.ucpress.edu/books/this-is-not-a-pipe/paper"
    Source.academicBookSource
    "primary Foucault interpretive engagement with Magritte on pictorial reference/language; Foucault's interpretation does not become Magritte's own proposition"
    Source.publicAttribution

-- 2026-12-04 comparative additions; access/secondary carriers are not primary authors.
-- DOI for Nahata: 10.1007/s10781-024-09575-7 (see canonical resolver).
menoInquirySource : Source.AttributedSource
menoInquirySource =
  Source.mkNoDOISource
    "Plato"
    "Meno, 80d–86c and 97e–98a"
    "primary dialogue; English/Greek access transcription"
    "fourth century BCE"
    "https://adfonteslibrary.org/work-plato-meno"
    Source.academicArticleSource
    "Inquiry paradox, geometrical elicitation, true opinion and explanatory account; not complexity bounds."
    Source.publicAttribution

aristotleActualitySource : Source.AttributedSource
aristotleActualitySource =
  Source.mkNoDOISource
    "Aristotle"
    "Metaphysics IX (Theta), 9, 1051a21–33"
    "primary work; English translation access via MIT Classics"
    "fourth century BCE"
    "https://classics.mit.edu/Aristotle/metaphysics.9.ix.html"
    Source.academicArticleSource
    "Geometrical discovery through actualization and division; not a runtime theorem."
    Source.publicAttribution

pappusAnalysisSource : Source.AttributedSource
pappusAnalysisSource =
  Source.mkNoDOISource
    "Pappus of Alexandria"
    "Mathematical Collection, book VII, analysis and synthesis"
    "MacTutor translated passage"
    "late antiquity"
    "https://mathshistory.st-andrews.ac.uk/Extras/Pappus_analysis_synthesis/"
    Source.academicArticleSource
    "Backward analysis and forward synthesis; reverse implications need proof."
    Source.publicAttribution

archimedesMethodSource : Source.AttributedSource
archimedesMethodSource =
  Source.mkNoDOISource
    "Archimedes"
    "The Method, introduction"
    "MacTutor translated extract"
    "third century BCE"
    "https://mathshistory.st-andrews.ac.uk/Extras/Archimedes_The_Method/"
    Source.academicArticleSource
    "Mechanical discovery distinguished from geometrical demonstration."
    Source.publicAttribution

sulbaGeometrySource : Source.AttributedSource
sulbaGeometrySource =
  Source.mkNoDOISource
    "Śulbasūtra traditions; MacTutor historical account"
    "Indian Sulbasutras"
    "MacTutor History of Mathematics"
    "ancient texts; modern secondary account"
    "https://mathshistory.st-andrews.ac.uk/HistTopics/Indian_sulbasutras/"
    Source.academicArticleSource
    "Altar geometry, exact and approximate transformations; no modern theorem attribution."
    Source.publicAttribution

nyayaInferenceSource : Source.AttributedSource
nyayaInferenceSource =
  Source.mkNoDOISource
    "Stanford Encyclopedia of Philosophy entry authors"
    "Epistemology in Classical Indian Philosophy"
    "secondary scholarly encyclopedia"
    "modern"
    "https://seop.lovelace.illc.uva.nl/entries/epistemology-india/"
    Source.academicArticleSource
    "Nyaya inference, tarka and conditions of reliable inference; distinguish Jaina use of tarka."
    Source.publicAttribution

akalankaSynthesisStudy : Source.AttributedSource
akalankaSynthesisStudy =
  Source.mkNoDOISource
    "Shree Nahata"
    "In Some Ways: Syādvāda as the Synthesis of Anekāntavāda and Nayavāda in Akalaṅka’s Philosophical Treatises"
    "Journal of Indian Philosophy 54, 423–452"
    "online 2024; volume 2026"
    "https://doi.org/10.1007/s10781-024-09575-7"
    Source.academicArticleSource
    "Secondary passage-level study of Laghīyastraya 62 and Nyāyaviniścaya; whole description and partial viewpoints, not seven unqualified truth values."
    Source.publicAttribution

nasadiyaSource : Source.AttributedSource
nasadiyaSource =
  Source.mkNoDOISource
    "Rigveda tradition; transmitted hymn"
    "Rigveda 10.129, especially verse 7"
    "Sanskrit access and interpretation carrier"
    "ancient; dating not fixed here"
    "https://vedshala.org/rigveda/10/129"
    Source.academicArticleSource
    "Question of ultimate knowledge; no inference to undecidability or complexity."
    Source.publicAttribution

khwarizmiCompletionSource : Source.AttributedSource
khwarizmiCompletionSource =
  Source.mkNoDOISource
    "Muhammad ibn Musa al-Khwarizmi; MacTutor historical account"
    "Hisab al-jabr wa-l-muqabala"
    "MacTutor biography and geometric example"
    "ninth century"
    "https://mathshistory.st-andrews.ac.uk/Biographies/Al-Khwarizmi/"
    Source.academicArticleSource
    "Restoration, balancing and completing square; modern lift is separate."
    Source.publicAttribution

ibnSinaPossibilitySource : Source.AttributedSource
ibnSinaPossibilitySource =
  Source.mkNoDOISource
    "Ibn Sina; Stanford Encyclopedia entry authors"
    "Ibn Sina’s Metaphysics"
    "secondary scholarly account, Ilahiyyat I.6–7"
    "modern account of medieval work"
    "https://plato.stanford.edu/entries/ibn-sina-metaphysics/"
    Source.academicArticleSource
    "Possibility in itself and causal necessity; no computational sufficient condition inferred."
    Source.publicAttribution

haythamDoubtsSource : Source.AttributedSource
haythamDoubtsSource =
  Source.mkNoDOISource
    "Ibn al-Haytham"
    "al-Shukuk ala Batlamyus (Doubts concerning Ptolemy)"
    "Ptolemaeus Arabus et Latinus catalogue"
    "eleventh century"
    "https://ptolemaeus.badw.de/work/268"
    Source.academicArticleSource
    "Source work and criticism of inherited astronomy; passage-level quotation not imported."
    Source.publicAttribution

wantzelConstructibilitySource : Source.AttributedSource
wantzelConstructibilitySource =
  Source.mkNoDOISource
    "Pierre-Laurent Wantzel"
    "Recherches sur les moyens de reconnaître si un problème de géométrie peut se résoudre avec la règle et le compas"
    "Journal de Mathématiques Pures et Appliquées; historical Cambridge account"
    "1837"
    "https://www.cambridge.org/core/books/abs/field-extensions-and-galois-theory/historical-introduction/80850AC9DED77E605EB1F0BBF8726A13"
    Source.academicArticleSource
    "Model-specific constructibility necessity; not a time lower bound for arbitrary machines."
    Source.publicAttribution

aaronsonComplexityPhilosophySource : Source.AttributedSource
aaronsonComplexityPhilosophySource =
  Source.mkNoDOISource
    "Scott Aaronson"
    "Why Philosophers Should Care About Computational Complexity"
    "arXiv:1108.1791"
    "2011"
    "https://arxiv.org/abs/1108.1791"
    Source.academicArticleSource
    "Modern resource-sensitive epistemology; no Clay theorem."
    Source.publicAttribution

allSources : List Source.AttributedSource
allSources =
  hegelDialecticsSecondarySource
  ∷ hegelPrimaryWorkCarrier
  ∷ zizekDialecticalMaterialismSource
  ∷ hoeMathLevelsSource
  ∷ hoeMathLevelsChartSource
  ∷ magrittePipeSource
  ∷ duchampFountainSource
  ∷ kosuthChairSource
  ∷ rauschenbergErasureSource
  ∷ foucaultPipeSource
  ∷ menoInquirySource
  ∷ aristotleActualitySource
  ∷ pappusAnalysisSource
  ∷ archimedesMethodSource
  ∷ sulbaGeometrySource
  ∷ nyayaInferenceSource
  ∷ akalankaSynthesisStudy
  ∷ nasadiyaSource
  ∷ khwarizmiCompletionSource
  ∷ ibnSinaPossibilitySource
  ∷ haythamDoubtsSource
  ∷ wantzelConstructibilitySource
  ∷ aaronsonComplexityPhilosophySource
  ∷ []

sourceAtlas : Source.AttributedSourceAtlas
sourceAtlas =
  Source.mkSourceAtlas
    "dialectic / pluralism / representation source atlas"
    "DASHI.Culture.DialecticPluralismRepresentationSourceAtlasExact"
    allSources
    "bounded attribution for Hegel/dialectic, Žižek/dialectical materialism, hoe_math Levels, Magritte/Duchamp/Kosuth/Rauschenberg representation and Foucault's Magritte interpretation; comparative Greek, Indian, Islamic and modern resource epistemology sources, without authority promotion"

sourceAtlasReceipt : GenericReceipt.GenericReceipt
sourceAtlasReceipt =
  Source.attributedSourceAtlasReceipt
    sourceAtlas
    "agda -i . -l standard-library DASHI/Culture/DialecticPluralismRepresentationSourceAtlasExact.agda"

sourceAtlasReceiptNonPromoting :
  GenericReceipt.promotesClaim sourceAtlasReceipt ≡ false
sourceAtlasReceiptNonPromoting = refl

------------------------------------------------------------------------
-- Explicit attribution firewalls.
------------------------------------------------------------------------

data SecondaryHegelSummaryIsPrimaryHegelSentence : Set where
data ThesisAntithesisSynthesisIsAutomaticallyHegel : Set where
data ZizekBookTitleProvesAllDialecticalMaterialismClaims : Set where
data HoeMathChartIsOriginalResearchForEveryLevel : Set where
data SpiralDynamicsAQALAuthorsOwnHoeMathAssembly : Set where
data MuseumDescriptionCreatesArtistIntention : Set where
data FoucaultInterpretationBecomesMagritteIntention : Set where
data ReplicaDateReplacesDuchamp1917OriginalDate : Set where

secondaryHegelDoesNotBecomePrimarySentence :
  SecondaryHegelSummaryIsPrimaryHegelSentence → ⊥
secondaryHegelDoesNotBecomePrimarySentence ()

thesisAntithesisSynthesisNotAutoAttributedToHegel :
  ThesisAntithesisSynthesisIsAutomaticallyHegel → ⊥
thesisAntithesisSynthesisNotAutoAttributedToHegel ()

zizekTitleDoesNotProveAllMaterialistClaims :
  ZizekBookTitleProvesAllDialecticalMaterialismClaims → ⊥
zizekTitleDoesNotProveAllMaterialistClaims ()

hoeMathChartDoesNotOwnAllUnderlyingResearch :
  HoeMathChartIsOriginalResearchForEveryLevel → ⊥
hoeMathChartDoesNotOwnAllUnderlyingResearch ()

underlyingTraditionsDoNotOwnHoeMathAssembly :
  SpiralDynamicsAQALAuthorsOwnHoeMathAssembly → ⊥
underlyingTraditionsDoNotOwnHoeMathAssembly ()

museumDescriptionDoesNotCreateArtistIntention :
  MuseumDescriptionCreatesArtistIntention → ⊥
museumDescriptionDoesNotCreateArtistIntention ()

foucaultDoesNotBecomeMagritte :
  FoucaultInterpretationBecomesMagritteIntention → ⊥
foucaultDoesNotBecomeMagritte ()

replicaDateDoesNotReplaceOriginalFountainDate :
  ReplicaDateReplacesDuchamp1917OriginalDate → ⊥
replicaDateDoesNotReplaceOriginalFountainDate ()
