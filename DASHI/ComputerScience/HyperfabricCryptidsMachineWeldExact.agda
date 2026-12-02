module DASHI.ComputerScience.HyperfabricCryptidsMachineWeldExact where

-- Research direction: Johl Brown, 2026-12-02; agent-assisted DASHI weld.
-- The literal binary transition tables are derived from Google DeepMind
-- Cryptids (Faldor/Firsching; upstream source authors retained), Apache-2.0,
-- revision 7cc7c4dd4ff52ce04ebb6a3b98d99d6738b14197. See vendor/cryptids/NOTICE.md.
-- Reuse the actual balanced control/tape compiler, history and exclusion
-- owners; no imported Lean theorem, postulate, conjecture or kernel claim.
open import DASHI.Core.Prelude
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
import DASHI.Algebra.Trit as T
import DASHI.ComputerScience.HyperfabricBalancedTapeUniversalityExact as B
import DASHI.ComputerScience.HyperfabricBalancedExecutionExact as E
import DASHI.ComputerScience.HyperfabricNetworkDecidabilityExact as D
import DASHI.Mathematics.Complexity.StandardSingleTapeMachineExact as TM
import DASHI.Mathematics.Complexity.ConcreteTapeMachineLocalityExact as L

-- Binary zero is the blank trit zer, one is pos. neg is outside the
-- source alphabet; the extra row slot is deliberately undefined.
-- The proof of correspondence with Lean's blank-trimmed ListBlank tape
-- (and its kernel theorem transport) is a separate source authority gate.
goldbach21 : B.SourceProgram
goldbach21 =
  B.row nothing (just (TM.standard-transition 9 T.pos L.moveLeft)) (just (TM.standard-transition 5 T.zer L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 9 T.zer L.moveRight)) (just (TM.standard-transition 3 T.pos L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 15 T.pos L.moveRight)) (just (TM.standard-transition 2 T.pos L.moveLeft)) ∷
  B.row nothing nothing (just (TM.standard-transition 4 T.pos L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 14 T.zer L.moveLeft)) (just (TM.standard-transition 6 T.pos L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 16 T.pos L.moveLeft)) (just (TM.standard-transition 5 T.pos L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 7 T.zer L.moveRight)) (just (TM.standard-transition 7 T.zer L.moveLeft)) ∷
  B.row nothing (just (TM.standard-transition 12 T.zer L.moveLeft)) (just (TM.standard-transition 20 T.pos L.moveLeft)) ∷
  B.row nothing (just (TM.standard-transition 1 T.pos L.moveRight)) (just (TM.standard-transition 8 T.zer L.moveLeft)) ∷
  B.row nothing (just (TM.standard-transition 9 T.pos L.moveRight)) (just (TM.standard-transition 10 T.zer L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 11 T.pos L.moveRight)) (just (TM.standard-transition 10 T.pos L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 12 T.zer L.moveLeft)) (just (TM.standard-transition 18 T.zer L.moveLeft)) ∷
  B.row nothing (just (TM.standard-transition 13 T.pos L.moveLeft)) (just (TM.standard-transition 12 T.pos L.moveLeft)) ∷
  B.row nothing (just (TM.standard-transition 14 T.pos L.moveLeft)) (just (TM.standard-transition 2 T.zer L.moveLeft)) ∷
  B.row nothing (just (TM.standard-transition 16 T.pos L.moveLeft)) (just (TM.standard-transition 14 T.pos L.moveLeft)) ∷
  B.row nothing (just (TM.standard-transition 3 T.pos L.moveRight)) (just (TM.standard-transition 15 T.pos L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 0 T.zer L.moveRight)) (just (TM.standard-transition 17 T.zer L.moveLeft)) ∷
  B.row nothing (just (TM.standard-transition 1 T.zer L.moveRight)) (just (TM.standard-transition 17 T.pos L.moveLeft)) ∷
  B.row nothing (just (TM.standard-transition 19 T.pos L.moveLeft)) (just (TM.standard-transition 18 T.pos L.moveLeft)) ∷
  B.row nothing (just (TM.standard-transition 20 T.zer L.moveLeft)) (just (TM.standard-transition 8 T.zer L.moveLeft)) ∷
  B.row nothing (just (TM.standard-transition 1 T.zer L.moveRight)) (just (TM.standard-transition 20 T.zer L.moveLeft)) ∷
  []

riemann95 : B.SourceProgram
riemann95 =
  B.row nothing (just (TM.standard-transition 48 T.pos L.moveLeft)) (just (TM.standard-transition 49 T.zer L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 1 T.pos L.moveRight)) (just (TM.standard-transition 4 T.zer L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 11 T.zer L.moveLeft)) (just (TM.standard-transition 2 T.zer L.moveLeft)) ∷
  B.row nothing (just (TM.standard-transition 4 T.zer L.moveRight)) (just (TM.standard-transition 3 T.pos L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 36 T.zer L.moveRight)) (just (TM.standard-transition 4 T.pos L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 7 T.zer L.moveLeft)) (just (TM.standard-transition 5 T.pos L.moveLeft)) ∷
  B.row nothing (just (TM.standard-transition 8 T.zer L.moveLeft)) (just (TM.standard-transition 36 T.zer L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 10 T.zer L.moveLeft)) (just (TM.standard-transition 5 T.pos L.moveLeft)) ∷
  B.row nothing (just (TM.standard-transition 9 T.zer L.moveLeft)) (just (TM.standard-transition 8 T.pos L.moveLeft)) ∷
  B.row nothing (just (TM.standard-transition 11 T.pos L.moveLeft)) (just (TM.standard-transition 8 T.pos L.moveLeft)) ∷
  B.row nothing (just (TM.standard-transition 12 T.zer L.moveRight)) (just (TM.standard-transition 5 T.pos L.moveLeft)) ∷
  B.row nothing (just (TM.standard-transition 5 T.pos L.moveLeft)) (just (TM.standard-transition 11 T.zer L.moveLeft)) ∷
  B.row nothing (just (TM.standard-transition 12 T.zer L.moveRight)) (just (TM.standard-transition 15 T.pos L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 14 T.zer L.moveLeft)) (just (TM.standard-transition 13 T.zer L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 5 T.pos L.moveLeft)) (just (TM.standard-transition 5 T.zer L.moveLeft)) ∷
  B.row nothing (just (TM.standard-transition 16 T.zer L.moveRight)) (just (TM.standard-transition 17 T.pos L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 31 T.zer L.moveRight)) (just (TM.standard-transition 19 T.pos L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 20 T.zer L.moveRight)) (just (TM.standard-transition 21 T.pos L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 18 T.pos L.moveRight)) (just (TM.standard-transition 28 T.zer L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 77 T.zer L.moveRight)) (just (TM.standard-transition 14 T.zer L.moveLeft)) ∷
  B.row nothing (just (TM.standard-transition 24 T.zer L.moveRight)) (just (TM.standard-transition 25 T.pos L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 26 T.zer L.moveRight)) (just (TM.standard-transition 27 T.pos L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 28 T.zer L.moveRight)) (just (TM.standard-transition 22 T.pos L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 23 T.pos L.moveRight)) (just (TM.standard-transition 37 T.zer L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 55 T.zer L.moveRight)) (just (TM.standard-transition 30 T.pos L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 56 T.zer L.moveRight)) (just (TM.standard-transition 14 T.zer L.moveLeft)) ∷
  B.row nothing (just (TM.standard-transition 58 T.zer L.moveRight)) (just (TM.standard-transition 33 T.pos L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 34 T.zer L.moveRight)) (just (TM.standard-transition 35 T.pos L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 0 T.zer L.moveRight)) (just (TM.standard-transition 28 T.pos L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 29 T.pos L.moveRight)) (just (TM.standard-transition 3 T.zer L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 39 T.zer L.moveRight)) (just (TM.standard-transition 40 T.pos L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 31 T.pos L.moveRight)) (just (TM.standard-transition 54 T.zer L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 32 T.pos L.moveRight)) (just (TM.standard-transition 22 T.zer L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 77 T.zer L.moveRight)) (just (TM.standard-transition 43 T.pos L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 44 T.zer L.moveRight)) (just (TM.standard-transition 45 T.pos L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 80 T.zer L.moveRight)) (just (TM.standard-transition 90 T.pos L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 6 T.pos L.moveRight)) (just (TM.standard-transition 36 T.pos L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 38 T.zer L.moveRight)) (just (TM.standard-transition 37 T.pos L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 3 T.zer L.moveRight)) (just (TM.standard-transition 38 T.pos L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 50 T.zer L.moveRight)) (just (TM.standard-transition 51 T.pos L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 52 T.zer L.moveRight)) (just (TM.standard-transition 53 T.pos L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 54 T.zer L.moveRight)) (just (TM.standard-transition 80 T.pos L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 22 T.zer L.moveRight)) (just (TM.standard-transition 42 T.pos L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 29 T.zer L.moveRight)) (just (TM.standard-transition 19 T.zer L.moveLeft)) ∷
  B.row nothing (just (TM.standard-transition 31 T.zer L.moveRight)) (just (TM.standard-transition 57 T.pos L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 32 T.zer L.moveRight)) (just (TM.standard-transition 59 T.pos L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 58 T.zer L.moveRight)) (just (TM.standard-transition 60 T.pos L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 46 T.zer L.moveRight)) (just (TM.standard-transition 56 T.pos L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 62 T.zer L.moveLeft)) (just (TM.standard-transition 48 T.pos L.moveLeft)) ∷
  B.row nothing (just (TM.standard-transition 0 T.zer L.moveLeft)) (just (TM.standard-transition 63 T.pos L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 58 T.zer L.moveRight)) (just (TM.standard-transition 64 T.pos L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 65 T.zer L.moveRight)) (just (TM.standard-transition 66 T.pos L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 32 T.zer L.moveRight)) (just (TM.standard-transition 67 T.pos L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 68 T.zer L.moveRight)) (just (TM.standard-transition 68 T.pos L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 42 T.zer L.moveRight)) (just (TM.standard-transition 54 T.pos L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 55 T.pos L.moveRight)) (just (TM.standard-transition 70 T.zer L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 56 T.pos L.moveRight)) (just (TM.standard-transition 42 T.zer L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 39 T.zer L.moveRight)) (just (TM.standard-transition 69 T.pos L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 58 T.pos L.moveRight)) (just (TM.standard-transition 41 T.zer L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 55 T.zer L.moveRight)) (just (TM.standard-transition 70 T.zer L.moveLeft)) ∷
  B.row nothing (just (TM.standard-transition 82 T.zer L.moveRight)) (just (TM.standard-transition 76 T.pos L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 56 T.zer L.moveRight)) nothing ∷
  B.row nothing (just (TM.standard-transition 2 T.pos L.moveLeft)) (just (TM.standard-transition 48 T.pos L.moveLeft)) ∷
  B.row nothing (just (TM.standard-transition 72 T.zer L.moveRight)) (just (TM.standard-transition 63 T.pos L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 29 T.zer L.moveRight)) (just (TM.standard-transition 14 T.zer L.moveLeft)) ∷
  B.row nothing (just (TM.standard-transition 31 T.zer L.moveRight)) (just (TM.standard-transition 73 T.pos L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 18 T.zer L.moveRight)) (just (TM.standard-transition 74 T.pos L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 29 T.zer L.moveRight)) (just (TM.standard-transition 68 T.pos L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 65 T.zer L.moveRight)) (just (TM.standard-transition 75 T.pos L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 25 T.zer L.moveRight)) (just (TM.standard-transition 19 T.zer L.moveLeft)) ∷
  B.row nothing (just (TM.standard-transition 37 T.zer L.moveRight)) (just (TM.standard-transition 13 T.zer L.moveLeft)) ∷
  B.row nothing (just (TM.standard-transition 23 T.zer L.moveRight)) (just (TM.standard-transition 19 T.zer L.moveLeft)) ∷
  B.row nothing (just (TM.standard-transition 78 T.zer L.moveLeft)) (just (TM.standard-transition 63 T.pos L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 1 T.zer L.moveRight)) (just (TM.standard-transition 14 T.zer L.moveLeft)) ∷
  B.row nothing (just (TM.standard-transition 79 T.zer L.moveRight)) (just (TM.standard-transition 14 T.zer L.moveLeft)) ∷
  B.row nothing (just (TM.standard-transition 80 T.zer L.moveRight)) (just (TM.standard-transition 81 T.pos L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 82 T.zer L.moveRight)) (just (TM.standard-transition 83 T.pos L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 77 T.pos L.moveRight)) (just (TM.standard-transition 38 T.zer L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 84 T.pos L.moveLeft)) (just (TM.standard-transition 78 T.pos L.moveLeft)) ∷
  B.row nothing (just (TM.standard-transition 45 T.zer L.moveRight)) (just (TM.standard-transition 85 T.pos L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 86 T.zer L.moveRight)) (just (TM.standard-transition 45 T.pos L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 18 T.zer L.moveRight)) (just (TM.standard-transition 71 T.pos L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 87 T.zer L.moveRight)) (just (TM.standard-transition 45 T.pos L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 88 T.zer L.moveRight)) (just (TM.standard-transition 47 T.pos L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 9 T.zer L.moveLeft)) (just (TM.standard-transition 78 T.zer L.moveLeft)) ∷
  B.row nothing (just (TM.standard-transition 50 T.zer L.moveRight)) (just (TM.standard-transition 23 T.pos L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 58 T.zer L.moveRight)) (just (TM.standard-transition 89 T.pos L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 58 T.zer L.moveRight)) (just (TM.standard-transition 94 T.pos L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 91 T.zer L.moveRight)) (just (TM.standard-transition 92 T.pos L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 23 T.zer L.moveRight)) (just (TM.standard-transition 43 T.pos L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 46 T.zer L.moveRight)) (just (TM.standard-transition 61 T.pos L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 56 T.zer L.moveRight)) (just (TM.standard-transition 93 T.pos L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 32 T.zer L.moveRight)) (just (TM.standard-transition 19 T.pos L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 56 T.zer L.moveRight)) (just (TM.standard-transition 43 T.pos L.moveRight)) ∷
  B.row nothing (just (TM.standard-transition 58 T.zer L.moveRight)) (just (TM.standard-transition 43 T.pos L.moveRight)) ∷
  []

rowCount : B.SourceProgram → Nat
rowCount [] = 0
rowCount (_ ∷ rs) = suc (rowCount rs)

goldbachSize : rowCount goldbach21 ≡ 21
goldbachSize = refl

riemannSize : rowCount riemann95 ≡ 95
riemannSize = refl

goldbachUndefined : B.sourceFetch goldbach21 3 T.zer ≡ nothing
goldbachUndefined = refl

riemannUndefined : B.sourceFetch riemann95 61 T.pos ≡ nothing
riemannUndefined = refl

module Weld (p : B.SourceProgram) where
  module Sim = B.Simulation p
  module Net = D.Network (Maybe B.Config) Sim.N.liftStep

  sourceSeed : B.Source p
  sourceSeed = B.input p []

  seed : B.Config
  seed = B.encode {p} sourceSeed

  Halts : Set
  Halts = Sim.N.Halts seed

  SourceHalts : Set
  SourceHalts = Sim.S.Halts sourceSeed

  Target : Maybe B.Config → Set
  Target s = s ≡ nothing

  wholeDecoded : (n : Nat) →
    E.mapMaybe (B.decode p) (Sim.N.H.pointAt (Sim.N.whole seed) n)
    ≡ Sim.S.at sourceSeed n
  wholeDecoded = Sim.wholeAt sourceSeed

  sourceToNative : SourceHalts → Halts
  sourceToNative = Sim.haltsForward

  nativeToSource : Halts → SourceHalts
  nativeToSource = Sim.haltsBackward

  nativeToReach : Halts → Net.Reaches Target (just seed)
  nativeToReach (n , eq) = n , trans (Net.atOrbit (just seed) n) eq

  reachToNative : Net.Reaches Target (just seed) → Halts
  reachToNative (n , eq) = n , trans (sym (Net.atOrbit (just seed) n)) eq

  regionNoHalt : Net.ClosedRegion Target (just seed) → Halts → ⊥
  regionNoHalt cert hit =
    Net.avoidsExcludesReach (Net.regionExcludesTarget cert) (nativeToReach hit)

  regionLive : Net.ClosedRegion Target (just seed) → Sim.N.LiveEnclosure seed
  regionLive cert =
    Sim.N.divergenceToLiveEnclosure (Sim.N.noHaltImpliesDivergence (regionNoHalt cert))

  -- Deliberately no blanket classical double-negation elimination:
  -- the external Lean refutation iff yields double negation only.
  record RefutationAttachment (Claim : Set) : Set where
    field
      haltRefutes : SourceHalts → Claim → ⊥
      refutationHalts : (Claim → ⊥) → SourceHalts

  claimExcludesHalt : ∀ {Claim} → RefutationAttachment Claim → Claim → Halts → ⊥
  claimExcludesHalt a claim hit =
    RefutationAttachment.haltRefutes a (nativeToSource hit) claim

  regionDoubleNegation : ∀ {Claim} →
    RefutationAttachment Claim → Net.ClosedRegion Target (just seed) →
    (Claim → ⊥) → ⊥
  regionDoubleNegation a cert refute =
    regionNoHalt cert (sourceToNative (RefutationAttachment.refutationHalts a refute))

  stableClaimFromRegion : ∀ {Claim} →
    (((Claim → ⊥) → ⊥) → Claim) →
    RefutationAttachment Claim → Net.ClosedRegion Target (just seed) → Claim
  stableClaimFromRegion stable a cert = stable (regionDoubleNegation a cert)

  -- Stronger constructive arithmetic endpoint: stages are decidable
  -- and a bad stage has a finite halting witness in the same source.
  record StageAttachment (Good : Nat → Set) : Set where
    field
      decideStage : (n : Nat) → Good n ⊎ (Good n → ⊥)
      haltToBad : SourceHalts → Σ Nat (λ n → Good n → ⊥)
      badToHalt : (n : Nat) → (Good n → ⊥) → SourceHalts

  stageFromNoHalt : ∀ {Good} →
    StageAttachment Good → (Halts → ⊥) → (n : Nat) → Good n
  stageFromNoHalt a noHalt n with StageAttachment.decideStage a n
  ... | inj₁ good = good
  ... | inj₂ bad = ⊥-elim (noHalt (sourceToNative (StageAttachment.badToHalt a n bad)))

  allStagesExcludeHalt : ∀ {Good} →
    StageAttachment Good → ((n : Nat) → Good n) → Halts → ⊥
  allStagesExcludeHalt a all hit with StageAttachment.haltToBad a (nativeToSource hit)
  ... | n , bad = bad (all n)

  regionAllStages : ∀ {Good} →
    StageAttachment Good → Net.ClosedRegion Target (just seed) → (n : Nat) → Good n
  regionAllStages a cert = stageFromNoHalt a (regionNoHalt cert)

module Goldbach = Weld goldbach21
module Riemann = Weld riemann95

-- Literal closed-region holdout: blank-preserving self-loop.
loopTable : B.SourceProgram
loopTable = B.row nothing (just (TM.standard-transition 0 T.zer L.stayPut)) nothing ∷ []

module Loop = Weld loopTable

loopStep : Loop.Sim.N.liftStep (just Loop.seed) ≡ just Loop.seed
loopStep = refl

loopRegion : Loop.Net.ClosedRegion Loop.Target (just Loop.seed)
loopRegion = record
  { region = λ s → s ≡ just Loop.seed
  ; initial = refl
  ; closed = λ { .(just Loop.seed) refl → loopStep }
  ; excludes = λ { .(just Loop.seed) refl () } }

loopNonHalting : Loop.Halts → ⊥
loopNonHalting = Loop.regionNoHalt loopRegion

-- Positive holdout: missing transition at blank initial state.
stopTable : B.SourceProgram
stopTable = B.row nothing nothing nothing ∷ []

module Stop = Weld stopTable

stopHalts : Stop.Halts
stopHalts = 1 , refl
