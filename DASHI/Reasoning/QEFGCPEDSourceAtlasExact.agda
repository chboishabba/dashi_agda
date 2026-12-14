module DASHI.Reasoning.QEFGCPEDSourceAtlasExact where

open import DASHI.Core.Prelude
import DASHI.Core.AttributedSourceCore as Source
import DASHI.Core.FirstImplementationTimestampExact as Time

-- Source supplied by the user, X thread displayed 13/14 December 2026.
-- Titles below are descriptive locators, not author-assigned titles.
-- No independent retrieval, rights transfer, or theorem import asserted.

invitationSource : Source.AttributedSource
invitationSource = Source.mkNoDOISource
  "Mike DuPont / James Michael DuPont (@introsp3ctor)"
  "QEF_GCPED invitation (descriptive title)" "X, supplied thread" "2026"
  "https://x.com/introsp3ctor/status/2132103041474314396"
  Source.communitySource
  "Invitation to participate, SOLFUNMEME acknowledgement and linked GIF; GIF content not independently inspected."
  Source.publicAttribution

mainSource : Source.AttributedSource
mainSource = Source.mkNoDOISource
  "Mike DuPont / James Michael DuPont (@introsp3ctor)"
  "mycfactor 1 / SCP196884 / QEF_GCPED (descriptive title)"
  "X, displayed 13 December 2026 11:28 PM; AI-made label in supplied post" "2026"
  "https://x.com/introsp3ctor/status/2132105404473913677"
  Source.communitySource
  "Source claim: eight constraints, one operator, networked relay, Eval(P) = encode(P), produce term, post witness, challenge next; supplied five-stage image."
  Source.publicAttribution

creditSource : Source.AttributedSource
creditSource = Source.mkNoDOISource
  "Mike DuPont / James Michael DuPont (@introsp3ctor)"
  "Acknowledgement of JD Redding (descriptive title)" "X, supplied thread" "2026"
  "https://x.com/introsp3ctor/status/2132112021881540792"
  Source.communitySource "Explicit acknowledgement of JD Redding for many ideas; individual unstated ideas not reassigned."
  Source.publicAttribution

converseSource : Source.AttributedSource
converseSource = Source.mkNoDOISource
  "JD Redding (@JDRedding)"
  "Converse triangle / mathematical archeology (descriptive title)" "X, supplied thread" "2026"
  "https://x.com/JDRedding/status/2132111504673763665"
  Source.communitySource
  "Proposes missing converse triangle, Star of David style, and his mathematical archeology; no maps or equations supplied."
  Source.publicAttribution

proceduralSource : Source.AttributedSource
proceduralSource = Source.mkNoDOISource
  "Mike DuPont / James Michael DuPont (@introsp3ctor)"
  "Procedural diagram reply (descriptive title)" "X, supplied thread" "2026"
  "https://x.com/introsp3ctor/status/2132130996686626846"
  Source.communitySource "Agrees with Redding and proposes making diagram procedural."
  Source.publicAttribution

tritWiseSource : Source.AttributedSource
tritWiseSource = Source.mkNoDOISource
  "TritWise (@3B3AN3)"
  "Relaying numerical family and witness notation (descriptive title)"
  "X, supplied thread" "2026"
  "https://x.com/3B3AN3/status/2132206431948697694"
  Source.communitySource
  "Four decimal terms and I ⊢ π§(∀m ∈ ℳ); self-posting is a reported claim, not verified execution."
  Source.publicAttribution

imageLocator : String
imageLocator = "https://x.com/introsp3ctor/status/2132105404473913677/photo/1"

gifLocator : String
gifLocator = "https://video.twimg.com/tweet_video/HZbAYsmWIAAuFNS.mp4"

sourceAtlas : Source.AttributedSourceAtlas
sourceAtlas = Source.mkSourceAtlas
  "QEF_GCPED supplied December 2026 thread"
  "DASHI.Reasoning.QEFGCPEDSourceAtlasExact"
  (invitationSource ∷ mainSource ∷ creditSource ∷ converseSource ∷
   proceduralSource ∷ tritWiseSource ∷ [])
  "Six supplied textual posts plus image locator and GIF link; no inferred expansion of QEF_GCPED, no unpublished constraint values, no source licence asserted."

sixPosts : Source.sourceCount (Source.sources sourceAtlas) ≡ 6
sixPosts = refl

-- Source-facing labels: not mathematical identities.
data ImageMotif : Set where
  balancedTritLattice skLikeGlyphs otherGlyphs gf729 orbitRings
  unclearInnerRing interlacedCentralCurves polyhedralGlyph spiralGlyph : ImageMotif

imageMotifs : List ImageMotif
imageMotifs = balancedTritLattice ∷ skLikeGlyphs ∷ otherGlyphs ∷ gf729 ∷
  orbitRings ∷ unclearInnerRing ∷ interlacedCentralCurves ∷
  polyhedralGlyph ∷ spiralGlyph ∷ []

mainEquation : String
mainEquation = "Eval(P) = encode(P)"

uninterpretedWitnessNotation : String
uninterpretedWitnessNotation = "I ⊢ π§(∀m ∈ ℳ)"

challengeTag : String
challengeTag = "#QEF_GCPED"

monsterTag : String
monsterTag = "#SCP196884"

memeTag : String
memeTag = "#SOLFUNMEME"

mycFactorLabel : String
mycFactorLabel = "mycfactor 1"

reportedWitnessPosting : String
reportedWitnessPosting = "The witness will post itself."

-- Source does not give the meaning of I, π§ or ℳ. A binding must be supplied.
record WitnessNotationBinding : Set₁ where
  field
    notationMeaning : Set
    sourceBindingReference : String
    inhabitant : notationMeaning

-- Distinguish visible labels, selected donor readings and unresolved glyphs.
data MotifReadingStatus : Set where
  existingCarrierCandidate conventionalReadingCandidate schematicOnly unresolvedGlyph : MotifReadingStatus

motifReadingStatus : ImageMotif → MotifReadingStatus
motifReadingStatus balancedTritLattice = existingCarrierCandidate
motifReadingStatus skLikeGlyphs = conventionalReadingCandidate
motifReadingStatus otherGlyphs = unresolvedGlyph
motifReadingStatus gf729 = existingCarrierCandidate
motifReadingStatus orbitRings = existingCarrierCandidate
motifReadingStatus unclearInnerRing = unresolvedGlyph
motifReadingStatus interlacedCentralCurves = schematicOnly
motifReadingStatus polyhedralGlyph = schematicOnly
motifReadingStatus spiralGlyph = schematicOnly

reportedMonsterManifestation : String
reportedMonsterManifestation = "The Monster now manifests as quasi-meta meme."

reportedCallToAdventure : String
reportedCallToAdventure = "The call to adventure is open."

reportedRelayInstruction : String
reportedRelayInstruction = "Produce the term. Post the witness. Challenge the next."

-- Chronology: Git commit metadata inspected after the source commits;
-- local display explicitly uses Australia/Melbourne (AEDT, UTC+11).
-- These are first implementation receipts, not independent kernel receipts.
atlasFirstImplementation : Time.FirstImplementationReceipt
atlasFirstImplementation = Time.first-implementation-receipt
  "QEFGCPEDSourceAtlasExact" "be72169376e237ae553de9847b7d5d0e3dda2080"
  "2026-12-14T01:37:19Z" "2026-12-14T12:37:19+11:00" "Australia/Melbourne"
  Time.exactRepresentationImplemented Time.sourceCommittedOnly

relayFirstImplementation : Time.FirstImplementationReceipt
relayFirstImplementation = Time.first-implementation-receipt
  "QEFGCPEDProceduralRelayExact" "2df7831328415a3ba4a9f0f78c69653164f99668"
  "2026-12-14T01:37:22Z" "2026-12-14T12:37:22+11:00" "Australia/Melbourne"
  Time.openConsumerImplemented Time.sourceCommittedOnly

rendererFirstImplementation : Time.FirstImplementationReceipt
rendererFirstImplementation = Time.first-implementation-receipt
  "check_qef_gcped_procedural_relay.mjs" "5cd019862bf7dd262bb07761cc743aad2c1087c0"
  "2026-12-14T01:39:40Z" "2026-12-14T12:39:40+11:00" "Australia/Melbourne"
  Time.compilerImplemented Time.sourceCommittedOnly

-- Connected transport: Johl Brown / DASHI original antipodal-five and
-- nine-site braid, DuPont's supplied five stages, Redding's converse.
-- First source implementation, not a proof-kernel or runtime receipt.
connectedTransportFirstImplementation : Time.FirstImplementationReceipt
connectedTransportFirstImplementation = Time.first-implementation-receipt
  "QEFGCPEDConnectedTransportExact" "20bf9fc7b39e610629f41b58f3043bd9383c89f6"
  "2026-12-14T01:59:39Z" "2026-12-14T12:59:39+11:00" "Australia/Melbourne"
  Time.openConsumerImplemented Time.sourceCommittedOnly

connectedReferenceFirstImplementation : Time.FirstImplementationReceipt
connectedReferenceFirstImplementation = Time.first-implementation-receipt
  "check_qef_gcped_connected_transport.py" "4513016d71fbb69bd5933508ea710b5de8810974"
  "2026-12-14T02:03:04Z" "2026-12-14T13:03:04+11:00" "Australia/Melbourne"
  Time.compilerImplemented Time.sourceCommittedOnly

-- New source inspected on 14 December; preserve original six-post atlas.
plateXIXSource : Source.AttributedSource
plateXIXSource = Source.mkNoDOISource
  "JD Redding (@JDRedding)"
  "PLATE XIX - Monstrous Moonshine & The Triadic Converse Reconstruction"
  "Domain-papers PR 1, head b36d3f302feb8c43d583e59a216eb61e667f9674" "2026"
  "https://github.com/JDRedding/Domain-papers/pull/1/changes#diff-a602e25767f883099c6deacbe43132c7b3ff03a8ebb29c6b90aa7262a92fcd73"
  Source.communitySource
  "Explicit forward S-O-I-S and converse S-I-O-S; unresolved Q-square; distinguishes geometric reversal, inversion, evaluation, encoding, admissibility and reconstruction. DASHI selected operational realization is not attributed to Redding."
  Source.publicAttribution
