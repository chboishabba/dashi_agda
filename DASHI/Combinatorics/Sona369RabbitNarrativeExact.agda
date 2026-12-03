module DASHI.Combinatorics.Sona369RabbitNarrativeExact where

open import DASHI.Core.Prelude
import DASHI.Foundations.SSPTritCarrier as SSP
import DASHI.Core.AttributedSourceCore as Source
import DASHI.Core.CoarseFineRelativeFibreExact as CF
import DASHI.Cognition.PNF.NarrativeConflictStateExact as Narrative

-- Source attribution does not transfer source ownership or confer authority.
-- Cokwe and Ngangela traditions are distinct; recorded and reconstructed
-- renditions remain distinct. Gerdes' historical transformation is conjectural.
gerdes : Source.AttributedSource
gerdes = Source.mkNoDOISource
  "Paulus Gerdes" "Geometria Sona de Angola, vol. 1"
  "Chapter 3, figures 30–34, printed pp. 48–51" "edition year not pinned"
  "https://pdfcoffee.com/geometria-sona-volume-1-pdf-free.html"
  Source.academicBookSource
  "Mathematical analysis; vertical cut and monolinearity; alternative figure 34; historical direction explicitly unresolved"
  Source.publicAttribution

phillips : Source.AttributedSource
phillips = Source.mkNoDOISource
  "Ian Phillips" "My Emergent African Great Story"
  "Weave One, printed page 30, figure 3" "edition year not pinned"
  "https://www.actionresearch.net/writings/phillipsphd/W1.pdf#page=15"
  Source.academicChapterSource
  "Secondary reproduction, labels and access predicate; not original cultural authorship"
  Source.publicAttribution

tradition : Source.AttributedSource
tradition = Source.mkNoDOISource
  "Cokwe and neighbouring Sona practitioners; individual authors where recorded"
  "Sona drawings and associated narratives" "Living oral and drawing tradition"
  "not a single publication year"
  "https://ich.unesco.org/en/RL/sona-drawings-and-geometric-figures-on-sand-01994"
  Source.communitySource "Cultural source, not DASHI invention"
  Source.publicAttribution

atlas : Source.AttributedSourceAtlas
atlas = Source.mkSourceAtlas "Sona narrative provenance" "DASHI bridge only"
  (tradition ∷ gerdes ∷ phillips ∷ [])
  "Source locators; no DOI observed here, no byte digest of inaccessible source PDF; no claim promotion"

-- Consumer-relative chart, not the globally fixed I/S/E stacking convention.
-- At each of four sites, 0 preserves crossing, +1 opens the actor's face
-- to the mine, -1 splits a strand. Actual vertical/horizontal orientation
-- alternates by site. This is the finite classifier tested in the schematic
-- polygonal model; it is NOT a theorem about arbitrary Sona.
T : Set
T = SSP.SSPTrit

record Sites : Set where
  constructor sites
  field b c d e : T
open Sites public

record Access : Set where
  constructor accessVector
  field toB toC toD toE : Bool

opens : T → Bool
opens SSP.sspPosOne = true
opens _ = false

splits : T → Nat
splits SSP.sspNegOne = 1
splits _ = 0

access : Sites → Access
access (sites b c d e) = accessVector (opens b) (opens c) (opens d) (opens e)

strandCount : Sites → Nat
strandCount (sites b c d e) = suc (splits b + splits c + splits d + splits e)

precursor rabbit : Sites
precursor = sites SSP.sspZero SSP.sspZero SSP.sspZero SSP.sspZero
rabbit = sites SSP.sspPosOne SSP.sspZero SSP.sspZero SSP.sspZero

target : Access
target = accessVector true false false false

sameStrandCount : strandCount precursor ≡ strandCount rabbit
sameStrandCount = refl

differentAccess : access precursor ≡ access rabbit → ⊥
differentAccess ()

rabbitAccess : access rabbit ≡ target
rabbitAccess = refl

winnerUnique : (s : Sites) → access s ≡ target → strandCount s ≡ 1 → s ≡ rabbit
winnerUnique (sites SSP.sspNegOne SSP.sspNegOne SSP.sspNegOne SSP.sspNegOne) () _
winnerUnique (sites SSP.sspNegOne SSP.sspNegOne SSP.sspNegOne SSP.sspZero) () _
winnerUnique (sites SSP.sspNegOne SSP.sspNegOne SSP.sspNegOne SSP.sspPosOne) () _
winnerUnique (sites SSP.sspNegOne SSP.sspNegOne SSP.sspZero SSP.sspNegOne) () _
winnerUnique (sites SSP.sspNegOne SSP.sspNegOne SSP.sspZero SSP.sspZero) () _
winnerUnique (sites SSP.sspNegOne SSP.sspNegOne SSP.sspZero SSP.sspPosOne) () _
winnerUnique (sites SSP.sspNegOne SSP.sspNegOne SSP.sspPosOne SSP.sspNegOne) () _
winnerUnique (sites SSP.sspNegOne SSP.sspNegOne SSP.sspPosOne SSP.sspZero) () _
winnerUnique (sites SSP.sspNegOne SSP.sspNegOne SSP.sspPosOne SSP.sspPosOne) () _
winnerUnique (sites SSP.sspNegOne SSP.sspZero SSP.sspNegOne SSP.sspNegOne) () _
winnerUnique (sites SSP.sspNegOne SSP.sspZero SSP.sspNegOne SSP.sspZero) () _
winnerUnique (sites SSP.sspNegOne SSP.sspZero SSP.sspNegOne SSP.sspPosOne) () _
winnerUnique (sites SSP.sspNegOne SSP.sspZero SSP.sspZero SSP.sspNegOne) () _
winnerUnique (sites SSP.sspNegOne SSP.sspZero SSP.sspZero SSP.sspZero) () _
winnerUnique (sites SSP.sspNegOne SSP.sspZero SSP.sspZero SSP.sspPosOne) () _
winnerUnique (sites SSP.sspNegOne SSP.sspZero SSP.sspPosOne SSP.sspNegOne) () _
winnerUnique (sites SSP.sspNegOne SSP.sspZero SSP.sspPosOne SSP.sspZero) () _
winnerUnique (sites SSP.sspNegOne SSP.sspZero SSP.sspPosOne SSP.sspPosOne) () _
winnerUnique (sites SSP.sspNegOne SSP.sspPosOne SSP.sspNegOne SSP.sspNegOne) () _
winnerUnique (sites SSP.sspNegOne SSP.sspPosOne SSP.sspNegOne SSP.sspZero) () _
winnerUnique (sites SSP.sspNegOne SSP.sspPosOne SSP.sspNegOne SSP.sspPosOne) () _
winnerUnique (sites SSP.sspNegOne SSP.sspPosOne SSP.sspZero SSP.sspNegOne) () _
winnerUnique (sites SSP.sspNegOne SSP.sspPosOne SSP.sspZero SSP.sspZero) () _
winnerUnique (sites SSP.sspNegOne SSP.sspPosOne SSP.sspZero SSP.sspPosOne) () _
winnerUnique (sites SSP.sspNegOne SSP.sspPosOne SSP.sspPosOne SSP.sspNegOne) () _
winnerUnique (sites SSP.sspNegOne SSP.sspPosOne SSP.sspPosOne SSP.sspZero) () _
winnerUnique (sites SSP.sspNegOne SSP.sspPosOne SSP.sspPosOne SSP.sspPosOne) () _
winnerUnique (sites SSP.sspZero SSP.sspNegOne SSP.sspNegOne SSP.sspNegOne) () _
winnerUnique (sites SSP.sspZero SSP.sspNegOne SSP.sspNegOne SSP.sspZero) () _
winnerUnique (sites SSP.sspZero SSP.sspNegOne SSP.sspNegOne SSP.sspPosOne) () _
winnerUnique (sites SSP.sspZero SSP.sspNegOne SSP.sspZero SSP.sspNegOne) () _
winnerUnique (sites SSP.sspZero SSP.sspNegOne SSP.sspZero SSP.sspZero) () _
winnerUnique (sites SSP.sspZero SSP.sspNegOne SSP.sspZero SSP.sspPosOne) () _
winnerUnique (sites SSP.sspZero SSP.sspNegOne SSP.sspPosOne SSP.sspNegOne) () _
winnerUnique (sites SSP.sspZero SSP.sspNegOne SSP.sspPosOne SSP.sspZero) () _
winnerUnique (sites SSP.sspZero SSP.sspNegOne SSP.sspPosOne SSP.sspPosOne) () _
winnerUnique (sites SSP.sspZero SSP.sspZero SSP.sspNegOne SSP.sspNegOne) () _
winnerUnique (sites SSP.sspZero SSP.sspZero SSP.sspNegOne SSP.sspZero) () _
winnerUnique (sites SSP.sspZero SSP.sspZero SSP.sspNegOne SSP.sspPosOne) () _
winnerUnique (sites SSP.sspZero SSP.sspZero SSP.sspZero SSP.sspNegOne) () _
winnerUnique (sites SSP.sspZero SSP.sspZero SSP.sspZero SSP.sspZero) () _
winnerUnique (sites SSP.sspZero SSP.sspZero SSP.sspZero SSP.sspPosOne) () _
winnerUnique (sites SSP.sspZero SSP.sspZero SSP.sspPosOne SSP.sspNegOne) () _
winnerUnique (sites SSP.sspZero SSP.sspZero SSP.sspPosOne SSP.sspZero) () _
winnerUnique (sites SSP.sspZero SSP.sspZero SSP.sspPosOne SSP.sspPosOne) () _
winnerUnique (sites SSP.sspZero SSP.sspPosOne SSP.sspNegOne SSP.sspNegOne) () _
winnerUnique (sites SSP.sspZero SSP.sspPosOne SSP.sspNegOne SSP.sspZero) () _
winnerUnique (sites SSP.sspZero SSP.sspPosOne SSP.sspNegOne SSP.sspPosOne) () _
winnerUnique (sites SSP.sspZero SSP.sspPosOne SSP.sspZero SSP.sspNegOne) () _
winnerUnique (sites SSP.sspZero SSP.sspPosOne SSP.sspZero SSP.sspZero) () _
winnerUnique (sites SSP.sspZero SSP.sspPosOne SSP.sspZero SSP.sspPosOne) () _
winnerUnique (sites SSP.sspZero SSP.sspPosOne SSP.sspPosOne SSP.sspNegOne) () _
winnerUnique (sites SSP.sspZero SSP.sspPosOne SSP.sspPosOne SSP.sspZero) () _
winnerUnique (sites SSP.sspZero SSP.sspPosOne SSP.sspPosOne SSP.sspPosOne) () _
winnerUnique (sites SSP.sspPosOne SSP.sspNegOne SSP.sspNegOne SSP.sspNegOne) refl ()
winnerUnique (sites SSP.sspPosOne SSP.sspNegOne SSP.sspNegOne SSP.sspZero) refl ()
winnerUnique (sites SSP.sspPosOne SSP.sspNegOne SSP.sspNegOne SSP.sspPosOne) () _
winnerUnique (sites SSP.sspPosOne SSP.sspNegOne SSP.sspZero SSP.sspNegOne) refl ()
winnerUnique (sites SSP.sspPosOne SSP.sspNegOne SSP.sspZero SSP.sspZero) refl ()
winnerUnique (sites SSP.sspPosOne SSP.sspNegOne SSP.sspZero SSP.sspPosOne) () _
winnerUnique (sites SSP.sspPosOne SSP.sspNegOne SSP.sspPosOne SSP.sspNegOne) () _
winnerUnique (sites SSP.sspPosOne SSP.sspNegOne SSP.sspPosOne SSP.sspZero) () _
winnerUnique (sites SSP.sspPosOne SSP.sspNegOne SSP.sspPosOne SSP.sspPosOne) () _
winnerUnique (sites SSP.sspPosOne SSP.sspZero SSP.sspNegOne SSP.sspNegOne) refl ()
winnerUnique (sites SSP.sspPosOne SSP.sspZero SSP.sspNegOne SSP.sspZero) refl ()
winnerUnique (sites SSP.sspPosOne SSP.sspZero SSP.sspNegOne SSP.sspPosOne) () _
winnerUnique (sites SSP.sspPosOne SSP.sspZero SSP.sspZero SSP.sspNegOne) refl ()
winnerUnique (sites SSP.sspPosOne SSP.sspZero SSP.sspZero SSP.sspZero) refl refl = refl
winnerUnique (sites SSP.sspPosOne SSP.sspZero SSP.sspZero SSP.sspPosOne) () _
winnerUnique (sites SSP.sspPosOne SSP.sspZero SSP.sspPosOne SSP.sspNegOne) () _
winnerUnique (sites SSP.sspPosOne SSP.sspZero SSP.sspPosOne SSP.sspZero) () _
winnerUnique (sites SSP.sspPosOne SSP.sspZero SSP.sspPosOne SSP.sspPosOne) () _
winnerUnique (sites SSP.sspPosOne SSP.sspPosOne SSP.sspNegOne SSP.sspNegOne) () _
winnerUnique (sites SSP.sspPosOne SSP.sspPosOne SSP.sspNegOne SSP.sspZero) () _
winnerUnique (sites SSP.sspPosOne SSP.sspPosOne SSP.sspNegOne SSP.sspPosOne) () _
winnerUnique (sites SSP.sspPosOne SSP.sspPosOne SSP.sspZero SSP.sspNegOne) () _
winnerUnique (sites SSP.sspPosOne SSP.sspPosOne SSP.sspZero SSP.sspZero) () _
winnerUnique (sites SSP.sspPosOne SSP.sspPosOne SSP.sspZero SSP.sspPosOne) () _
winnerUnique (sites SSP.sspPosOne SSP.sspPosOne SSP.sspPosOne SSP.sspNegOne) () _
winnerUnique (sites SSP.sspPosOne SSP.sspPosOne SSP.sspPosOne SSP.sspZero) () _
winnerUnique (sites SSP.sspPosOne SSP.sspPosOne SSP.sspPosOne SSP.sspPosOne) () _

-- Preserve cultural grounding as a relative-fine coordinate. The two
-- precursor readings are distinct reported traditions, not competing claims
-- that one source is wrong. Geometry by itself does not recover meaning.
data Reading : Set where
  plant chair saltMine : Reading

record Grounded : Set where
  constructor grounded
  field geometry : Sites
        reading : Reading
open Grounded public

grounding : CF.CoarseFineReopening Grounded
grounding = CF.coarseFineReopening Sites Reading geometry reading grounded (λ { (grounded g r) → refl })

plantState chairState : Grounded
plantState = grounded precursor plant
chairState = grounded precursor chair

groundingNecessary : CF.FineSensitiveConsumer grounding reading
groundingNecessary = CF.fineSensitiveConsumer plantState chairState refl (λ ()) "Gerdes fig30: Cokwe plant vs Ngangela chair"

-- Same observed geometry, two different candidate semantic reconstructions.
-- Neither candidate becomes verified through geometric consistency alone.
plantCandidate chairCandidate : Narrative.RhetoricalReconstruction Grounded Sites geometry precursor
plantCandidate = Narrative.rhetoricalReconstruction plantState refl
chairCandidate = Narrative.rhetoricalReconstruction chairState refl

distinctCandidates : Narrative.candidate plantCandidate ≡ Narrative.candidate chairCandidate → ⊥
distinctCandidates ()
