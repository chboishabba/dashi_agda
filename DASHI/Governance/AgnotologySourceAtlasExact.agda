module DASHI.Governance.AgnotologySourceAtlasExact where

open import DASHI.Core.Prelude
open import Agda.Builtin.String using (String)
import DASHI.Core.AttributedSourceCore as Attr
import DASHI.Culture.CohnInstitutionalIbrahimDeweyAcquisitionExtensionTwoExact as Cohn
import DASHI.Governance.EpistemicPowerSourceAtlasExact as Power

-- Source identities are reused, not reassigned. This tranche was prepared
-- by Johl Brown's DASHI programme with ChatGPT assistance, 2026-12-08.
-- No source imports a DASHI theorem, proves a campaign, or grants authority.
-- The Cambridge records for Tuana and Pohlhaus expose abstracts, not full text.

tuana : Attr.AttributedSource
tuana = Cohn.tuanaComingToUnderstand
pohlhaus : Attr.AttributedSource
pohlhaus = Cohn.pohlhausWillfulHermeneuticalIgnorance
satta : Attr.AttributedSource
satta = Power.satta2024

proctorSchiebinger : Attr.AttributedSource
proctorSchiebinger = Attr.mkNoDOISource
  "Robert N. Proctor and Londa Schiebinger (editors)"
  "Agnotology: The Making and Unmaking of Ignorance"
  "Stanford University Press" "2008"
  "https://history.stanford.edu/publications/agnotology-making-and-unmaking-ignorance"
  Attr.academicBookSource
  "Publisher/department description: social production of ignorance; not an imported mathematical theorem."
  Attr.publicAttribution

fazioEtAl : Attr.AttributedSource
fazioEtAl = Attr.mkDOISource
  "Lisa K. Fazio; Nadia M. Brashier; B. Keith Payne; Elizabeth J. Marsh"
  "Knowledge Does Not Protect Against Illusory Truth"
  "Journal of Experimental Psychology: General 144(5), 993-1002"
  "2015" "10.1037/xge0000098" "https://pubmed.ncbi.nlm.nih.gov/26301795/"
  Attr.academicArticleSource
  "Abstract-level experimental result: repetition can raise perceived truth despite prior knowledge; not a universal deterministic belief law."
  Attr.publicAttribution

pennycookEtAl : Attr.AttributedSource
pennycookEtAl = Attr.mkDOISource
  "Gordon Pennycook; Tyrone D. Cannon; David G. Rand"
  "Prior Exposure Increases Perceived Accuracy of Fake News"
  "Journal of Experimental Psychology: General"
  "2018" "10.1037/xge0000465" "https://pmc.ncbi.nlm.nih.gov/articles/PMC6279465/"
  Attr.academicArticleSource
  "Headline exposure experiments; perceived accuracy is distinct from truth, independent support, and intent."
  Attr.publicAttribution

paulMatthews : Attr.AttributedSource
paulMatthews = Attr.mkDOISource
  "Christopher Paul and Miriam Matthews"
  "The Russian Firehose of Falsehood Propaganda Model: Why It Might Work and Options to Counter It"
  "RAND Perspective PE-198" "2016" "10.7249/PE198"
  "https://www.rand.org/pubs/perspectives/PE198.html"
  Attr.institutionalSource
  "Named analytic report; volume, repetition, channels and inconsistency are distinct; not evidence that any new case has hostile origin."
  Attr.publicAttribution

sweet : Attr.AttributedSource
sweet = Attr.mkDOISource
  "Paige L. Sweet" "The Sociology of Gaslighting"
  "American Sociological Review" "2019" "10.1177/0003122419874843"
  "https://journals.sagepub.com/doi/full/10.1177/0003122419874843"
  Attr.academicArticleSource
  "Interpersonal domestic-violence case study motivates a relational power boundary; population-scale transfer is unproven."
  Attr.publicAttribution

hermanChomsky : Attr.AttributedSource
hermanChomsky = Attr.mkNoDOISource
  "Edward S. Herman and Noam Chomsky"
  "Manufacturing Consent: The Political Economy of the Mass Media"
  "Pantheon Books" "1988" "https://chomsky.info/consent01/"
  Attr.academicBookSource
  "Author-hosted propaganda-model excerpt; reuse ConsentDistrustDualityExact for DASHI algebra, not attribution of that algebra to the authors."
  Attr.publicAttribution

anderau : Attr.AttributedSource
anderau = Attr.mkDOISource
  "Glenn Anderau" "Fake news and epistemic flooding"
  "Synthese 202, article 106" "2023" "10.1007/s11229-023-04336-7"
  "https://link.springer.com/article/10.1007/s11229-023-04336-7"
  Attr.academicArticleSource
  "Publisher article: sustained excessive epistemic demands; no imported empirical law or DASHI theorem."
  Attr.publicAttribution

cotta : Attr.AttributedSource
cotta = Attr.mkDOISource
  "Marcel Cotta" "Epistemic Exhaustion: Denial of Service Against Democratic Deliberation"
  "Philosophy & Technology 39, article 231; version of record 18 November"
  "2026" "10.1007/s13347-026-01232-z"
  "https://link.springer.com/article/10.1007/s13347-026-01232-z"
  Attr.academicArticleSource
  "Conceptual article, sections 3 and 4: evaluation withdrawal differs from workload and Satta fatigue; no human-participant study, no new causal attribution."
  Attr.publicAttribution

agnotologySources : Attr.AttributedSourceAtlas
agnotologySources = Attr.mkSourceAtlas
  "Agnotology and consumer-relative epistemic accessibility"
  "DASHI.Governance.AgnotologySourceAtlasExact"
  (tuana ∷ pohlhaus ∷ satta ∷ proctorSchiebinger ∷ fazioEtAl ∷
   pennycookEtAl ∷ paulMatthews ∷ sweet ∷ hermanChomsky ∷ anderau ∷ cotta ∷ [])
  "Source records and scoped readings; no full-text claim for the Cambridge abstract pages, no byte-span or empirical campaign admission."

-- Original source and source-access ceiling are kept separately.
tuanaPublisherRecord : String
tuanaPublisherRecord = "https://www.cambridge.org/core/journals/hypatia/article/abs/coming-to-understand-orgasm-and-the-epistemology-of-ignorance/DC9017AEF3C4C770ED5F32FA41C2D055"
pohlhausPublisherRecord : String
pohlhausPublisherRecord = "https://www.cambridge.org/core/journals/hypatia/article/abs/relational-knowing-and-epistemic-injustice-toward-a-theory-of-willful-hermeneutical-ignorance/D397726D9B1AEFCE11438A6E7417FAF2"

data AccessCeiling : Set where
  abstractAndMetadata publisherDescription visibleArticleText authorExcerpt : AccessCeiling

tuanaAccess : AccessCeiling
tuanaAccess = abstractAndMetadata

pohlhausAccess : AccessCeiling
pohlhausAccess = abstractAndMetadata

atlasDoesNotGrantAuthority : Attr.atlasCreatesAuthority agnotologySources ≡ false
atlasDoesNotGrantAuthority = refl
