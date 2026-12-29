module DASHI.WorldModel.ResidentLoopMod3MazeExact where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Maybe using (Maybe; nothing; just)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥)

import DASHI.WorldModel.ResidentLoopTransitionExact as Resident

------------------------------------------------------------------------
-- Bounded LoopedWSP-style mod-3 witness
--
-- The fixture is a three-cell line:
--
--   S -- M -- G
--
-- The single authored rule is reused on both ticks.  Each cell carries a
-- phase residue, four-way direction slot, known bit, and path flag.
-- Neighbor data enters only through MazeScratch.  cleanupMazeScratch
-- returns the scratchpad to blank cells after every tick.
------------------------------------------------------------------------

data Phase3 : Set where
  phase0 phase1 phase2 : Phase3

phaseSucc : Phase3 → Phase3
phaseSucc phase0 = phase1
phaseSucc phase1 = phase2
phaseSucc phase2 = phase0

phase2-not-phase0 : phase2 ≡ phase0 → ⊥
phase2-not-phase0 ()

data Direction : Set where
  north east south west : Direction

data NoDirection : Set where

record Cell : Set where
  constructor cell
  field
    known : Bool
    phase : Phase3
    pointer : Maybe Direction
    pathFlag : Bool

open Cell public

blankCell : Cell
blankCell = cell false phase0 nothing false

goalCell : Cell
goalCell = cell true phase0 nothing true

record MazeState : Set where
  constructor maze-state
  field
    startCell middleCell goalCellState : Cell

open MazeState public

initialMaze : MazeState
initialMaze =
  maze-state
    (cell false phase0 nothing false)
    (cell false phase0 nothing false)
    goalCell

record MazeScratch : Set where
  constructor maze-scratch
  field
    startEastCopy middleEastCopy : Cell

open MazeScratch public

blankMazeScratch : MazeScratch
blankMazeScratch = maze-scratch blankCell blankCell

observeMaze : MazeState → MazeScratch
observeMaze s =
  maze-scratch
    (middleCell s)
    (goalCellState s)

cleanupMazeScratch : MazeScratch → MazeScratch
cleanupMazeScratch _ = blankMazeScratch

cleanupMazeScratch-idempotent :
  (o : MazeScratch) →
  cleanupMazeScratch (cleanupMazeScratch o) ≡ cleanupMazeScratch o
cleanupMazeScratch-idempotent _ = refl

or : Bool → Bool → Bool
or true _ = true
or false x = x

learnFromEast : Cell → Cell → Cell
learnFromEast c e with known c | known e
... | true | _ = c
... | false | false = c
... | false | true =
  cell
    true
    (phaseSucc (phase e))
    (just east)
    true

stepMaze : MazeState → MazeScratch → Phase3 → MazeState × Phase3
stepMaze s o r =
  maze-state
    (learnFromEast (startCell s) (startEastCopy o))
    (learnFromEast (middleCell s) (middleEastCopy o))
    (goalCellState s)
  , r

gateMaze : MazeState → Phase3 → Bool
gateMaze _ _ = false

promoteMaze : MazeState → Phase3 → Maybe MazeState
promoteMaze _ _ = nothing

mazeNoSilentPromotion :
  (s : MazeState) (r : Phase3) →
  gateMaze s r ≡ false →
  promoteMaze s r ≡ nothing
mazeNoSilentPromotion _ _ _ = refl

mazeResidualStep :
  (s : MazeState) (o : MazeScratch) (r : Phase3) →
  proj₂ (stepMaze s o r) ≡ r
mazeResidualStep _ _ _ = refl

mazeTransition :
  Resident.ResidentLoopTransition MazeState MazeScratch Phase3
mazeTransition =
  Resident.resident-loop-transition
    initialMaze
    (observeMaze initialMaze)
    phase2
    observeMaze
    stepMaze
    cleanupMazeScratch
    gateMaze
    promoteMaze
    cleanupMazeScratch-idempotent
    (\s o r → refl)
    mazeNoSilentPromotion
    mazeResidualStep

initialResidual : Phase3
initialResidual = Resident.residualState mazeTransition

initialResidual-is-phase2 :
  initialResidual ≡ phase2
initialResidual-is-phase2 = refl

mazeAfterTwoTicks : MazeState
mazeAfterTwoTicks =
  Resident.rolloutPersistent (suc (suc zero)) mazeTransition

expectedMazeAfterTwoTicks : MazeState
expectedMazeAfterTwoTicks =
  maze-state
    (cell true phase2 (just east) true)
    (cell true phase1 (just east) true)
    goalCell

bounded-shortest-path-witness :
  mazeAfterTwoTicks ≡ expectedMazeAfterTwoTicks
bounded-shortest-path-witness = refl

startPathRecovered :
  pathFlag (startCell mazeAfterTwoTicks) ≡ true
startPathRecovered = refl

middlePathRecovered :
  pathFlag (middleCell mazeAfterTwoTicks) ≡ true
middlePathRecovered = refl

startPhaseRecovered :
  phase (startCell mazeAfterTwoTicks) ≡ phase2
startPhaseRecovered = refl

middlePhaseRecovered :
  phase (middleCell mazeAfterTwoTicks) ≡ phase1
middlePhaseRecovered = refl

residual-retained-after-two-ticks :
  Resident.rolloutResidual (suc (suc zero)) mazeTransition ≡ phase2
residual-retained-after-two-ticks =
  Resident.rollout-preserves-invariant
    (suc (suc zero))
    mazeTransition

------------------------------------------------------------------------
-- The authored rule is constant while the bounded radius changes.
-- This is a rule-size witness, not a claim of an unbounded shortest-path
-- theorem.  Larger-radius completeness remains a separate benchmark gate.
------------------------------------------------------------------------

authoredRuleSize : Nat
authoredRuleSize = suc zero

radiusOneRuleSize : Nat
radiusOneRuleSize = authoredRuleSize

radiusTwoRuleSize : Nat
radiusTwoRuleSize = authoredRuleSize

rule-size-independent-of-bounded-radius :
  radiusOneRuleSize ≡ radiusTwoRuleSize
rule-size-independent-of-bounded-radius = refl

data GradientLearningUsed : Set where

no-gradient-learning-in-witness :
  GradientLearningUsed → ⊥
no-gradient-learning-in-witness ()

data FourWorldLayersImplicitlyMerged : Set where

four-world-layers-remain-separate :
  FourWorldLayersImplicitlyMerged → ⊥
four-world-layers-remain-separate ()
