module DASHI.Reasoning.GameResidualKernelExact where

open import DASHI.Core.Prelude
import DASHI.Core.QueryIndexedProjectionAdequacyExact as Q
import DASHI.Foundations.Base369BinaryTernaryRefinement as B
import Data.Nat as N
import Data.Nat.Properties as NP

-- Direct consumer of the existing 2^a 3^b refinement owner.
chessBoardResolution : B.Resolution23
chessBoardResolution = B.resolution23 6 0

chessBoardCount : B.sectorCount chessBoardResolution ≡ 64
chessBoardCount = refl

-- A fixed board with kings on e1/e8 and white rook on h1, White to move,
-- no other pieces and no en passant. Castling right differs. In this
-- fixture the path is clear and not attacked. This is the abstract rule
-- coordinate, not yet an Agda implementation of the full legal move test.
data CastleState : Set where rightPresent rightAbsent : CastleState
data Placement : Set where samePlacement : Placement
data CastleQuery : Set where castleQuery : CastleQuery

placement : CastleState → Placement
placement _ = samePlacement

castleAnswer : CastleQuery → CastleState → Bool
castleAnswer castleQuery rightPresent = true
castleAnswer castleQuery rightAbsent = false

castleSemantics : Q.QuerySemantics CastleState CastleQuery Bool
castleSemantics = Q.querySemantics castleAnswer

placementDefect : Q.QueryAdequacyDefect placement castleSemantics castleQuery
placementDefect = Q.queryAdequacyDefect
  {project = placement} {semantics = castleSemantics} {query = castleQuery}
  rightPresent rightAbsent refl (λ ())

placementCannotDecideCastle :
  Q.AdequateFor placement castleSemantics castleQuery → ⊥
placementCannotDecideCastle = Q.queryAdequacyDefectBlocksFactorisation
  {project = placement} {semantics = castleSemantics} {query = castleQuery}
  placementDefect

-- The full fixture coordinate is sufficient; in the general game the
-- producer must establish adequacy of its actual dependency projection.
fullCastleAdequate : Q.AdequateFor (λ (s : CastleState) → s) castleSemantics castleQuery
fullCastleAdequate = Q.factorsForQuery
  {project = λ s → s} {semantics = castleSemantics} {query = castleQuery}
  (castleAnswer castleQuery) (λ _ → refl)

-- Retain a cached consumer answer ONLY when its adequate observation agrees.
-- Adequacy is a proof about the consumer, not inferred from a refresh mask.
retainSound :
  ∀ {State Observation Query Answer : Set}
  (p : State → Observation) (sem : Q.QuerySemantics State Query Answer)
  (q : Query) (old new : State) →
  ((a : Observation → Answer) →
    ((s : State) → Q.answer sem q s ≡ a (p s)) →
    p old ≡ p new → Q.answer sem q old ≡ Q.answer sem q new)
retainSound p sem q old new a factor same =
  trans (factor old) (trans (cong a same) (sym (factor new)))

-- Scores may be order-preservingly shifted to natural numbers for this
-- comparison. This theorem does not generate or calibrate the bounds.
strictIntervalDominance :
  (loser upper lower winner : N.ℕ) →
  loser N.≤ upper → upper N.< lower → lower N.≤ winner →
  loser N.< winner
strictIntervalDominance loser upper lower winner lu ul lw =
  NP.<-≤-trans (NP.≤-<-trans lu ul) lw
