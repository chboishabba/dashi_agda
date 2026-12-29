module DASHI.Cognition.PNF.X369ResearchCorpusConsumerWeldExact where

-- Source-neutral research trajectory specialization. Original Leech-LILA:
-- Anatolii Kornienko. DASHI extension. A source tag is not proof authority.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.String using (String)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥)
import DASHI.Core.HistoryIndexedProofExperimentActionLoopExact as Loop
import DASHI.Cognition.PNF.X369JointIndexedConsumerClosureExact as Joint
import DASHI.Cognition.PNF.X369InputIndexedFutureConsumerExact as F

data Family : Set where
  agda lean dialogue slr gwb lila algebra experiment : Family

record SourceAddress : Set where
  constructor address
  field
    family : Family
    revision lineage byteDigest : String

record ResearchContext : Set where
  constructor context
  field
    source : SourceAddress
    goal consumer residual history evidence : String
    declaredMove : Loop.EpistemicMoveKind
    declaredOutcome : Loop.MoveOutcome

-- Observations of a move are not Loop.ProofMoveReceipt, or independent
-- kernel acceptance. Actual admission retains its own authority.
module Corpus
  (H C U O : Set)
  (encode : H → C)
  (decode : C → H)
  (section : (h : H) → decode (encode h) ≡ h)
  (step : U → H × ResearchContext → H × ResearchContext)
  (observe : U → H × ResearchContext → O)
  where

  module Retained = Joint.Retained H C ResearchContext U O
    encode decode section step observe

  -- The common source packet already provides exact all-word transport.
  -- Any projected corpus chart owes both observation and successor squares.
  reducedFuture :
    {Q : Set} (chart : H × ResearchContext → Q) →
    ((u : U) (x y : H × ResearchContext) → chart x ≡ chart y →
      observe u x ≡ observe u y) →
    ((u : U) (x y : H × ResearchContext) → chart x ≡ chart y →
      chart (step u x) ≡ chart (step u y)) →
    (x y : H × ResearchContext) → chart x ≡ chart y →
    F.TraceEquivalent step observe x y
  reducedFuture = Retained.reducedFuture

  -- In particular a shared token/history representation cannot erase a
  -- distinguishing prover, dialogue branch, source revision or authority.
  historyOnlyRefuted :
    (h : H) (s t : ResearchContext) (u : U) →
    (observe u (h , s) ≡ observe u (h , t) → ⊥) →
    ((x y : H × ResearchContext) → encode (proj₁ x) ≡ encode (proj₁ y) →
      F.TraceEquivalent step observe x y) → ⊥
  historyOnlyRefuted = Retained.historyOnlyRefuted

  -- General counterexample for any proposed common chart, not only history.
  separatingObservationRefutes :
    {Q : Set} (chart : H × ResearchContext → Q) →
    (x y : H × ResearchContext) (u : U) →
    chart x ≡ chart y →
    (observe u x ≡ observe u y → ⊥) →
    ((a b : H × ResearchContext) → chart a ≡ chart b →
      F.TraceEquivalent step observe a b) → ⊥
  separatingObservationRefutes chart x y u same different sound =
    different (F.traceEquivalentObserves step observe x y (sound x y same) u)
