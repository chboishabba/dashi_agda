module DASHI.ComputerScience.HyperfabricNetworkDecidabilityExact where

-- Research direction: Johl Brown, 2026-12-01, computational decidability
-- as an observer of the entire history/time-indexed hyperfabric.
-- Agent-assisted DASHI integration; classical reachability, invariant
-- induction and halting undecidability are not new priority claims.
-- Classical source: Turing (1936), On Computable Numbers; CM2 model:
-- Dudenhefner (FSCD 2022), DOI 10.4230/LIPIcs.FSCD.2022.16.
-- Literal Collatz/Syracuse owners retain their source attribution.
-- JMD/meta-introspector source architecture stays separately attributed
-- under DistributedEpistemicFabricSourceAtlasExact.attributionRule.
-- No oracle, postulate, kernel acceptance or Collatz theorem claimed.

open import DASHI.Core.Prelude
open import Agda.Builtin.Maybe using (Maybe; nothing)
import DASHI.ComputerScience.HyperfabricUniversalHistoryExact as C
import DASHI.ComputerScience.HyperfabricCM2UniversalityAdapterExact as CM
import DASHI.ComputerScience.UniversalComputabilityExternalResultExact as U
import DASHI.Foundations.StratifiedResolutionTowerExact as Tower
import DASHI.NumberTheory.Collatz.SyracuseExact as Sy
import DASHI.Analysis.CollatzSyracuseUniversalStoppingCompilerExact as Stop
import DASHI.Analysis.CollatzSyracuseResidualInverseLimitObstructionExact as Survivor
import DASHI.Interop.DistributedEpistemicFabricSourceAtlasExact as Attribution

sourceAttributionRule : String
sourceAttributionRule = Attribution.attributionRule

------------------------------------------------------------------------
-- Target reachability and inductive exclusion on the SAME whole history.
-- P is a declared consumer, not an alteration of the underlying fabric.
------------------------------------------------------------------------

module Network (S : Set) (step : S → S) where
  module H = C.History S step

  whole : S → Tower.InverseLimitPoint H.prefixTower
  whole seed = H.enclose (H.seedSection seed)

  at : S → Nat → S
  at seed n = H.pointAt (whole seed) n

  atOrbit : (seed : S) (n : Nat) → at seed n ≡ H.orbit seed n
  atOrbit seed n = H.reopenEncloseAt (H.seedSection seed) n

  Reaches : (S → Set) → S → Set
  Reaches P seed = Σ Nat (λ n → P (at seed n))

  Avoids : (S → Set) → S → Set
  Avoids P seed = (n : Nat) → P (at seed n) → ⊥

  avoidsExcludesReach : ∀ {P seed} → Avoids P seed → Reaches P seed → ⊥
  avoidsExcludesReach avoid (n , hit) = avoid n hit

  noReachToAvoids : ∀ {P seed} → (Reaches P seed → ⊥) → Avoids P seed
  noReachToAvoids noReach n hit = noReach (n , hit)

  record ClosedRegion (P : S → Set) (seed : S) : Set₁ where
    field
      region : S → Set
      initial : region seed
      closed : (s : S) → region s → region (step s)
      excludes : (s : S) → region s → P s → ⊥

  regionAtOrbit : ∀ {P seed} (cert : ClosedRegion P seed) (n : Nat) →
    ClosedRegion.region cert (H.orbit seed n)
  regionAtOrbit cert zero = ClosedRegion.initial cert
  regionAtOrbit cert (suc n) =
    ClosedRegion.closed cert _ (regionAtOrbit cert n)

  regionAt : ∀ {P seed} (cert : ClosedRegion P seed) (n : Nat) →
    ClosedRegion.region cert (at seed n)
  regionAt {seed = seed} cert n =
    subst (ClosedRegion.region cert) (sym (atOrbit seed n)) (regionAtOrbit cert n)

  regionExcludesTarget : ∀ {P seed} → ClosedRegion P seed → Avoids P seed
  regionExcludesTarget cert n = ClosedRegion.excludes cert _ (regionAt cert n)

  -- Finite negative evidence is cumulative and never a divergence proof.
  NoHitThrough : (P : S → Set) → S → Nat → Set
  NoHitThrough P seed zero = P (at seed zero) → ⊥
  NoHitThrough P seed (suc n) =
    NoHitThrough P seed n × (P (at seed (suc n)) → ⊥)

  prefixCheck : (P : S → Set) →
    ((s : S) → P s ⊎ (P s → ⊥)) →
    (seed : S) (n : Nat) → Reaches P seed ⊎ NoHitThrough P seed n
  prefixCheck P decide seed zero with decide (at seed zero)
  ... | inj₁ hit = inj₁ (zero , hit)
  ... | inj₂ miss = inj₂ miss
  prefixCheck P decide seed (suc n) with prefixCheck P decide seed n
  ... | inj₁ hit = inj₁ hit
  ... | inj₂ prior with decide (at seed (suc n))
  ...   | inj₁ hit = inj₁ (suc n , hit)
  ...   | inj₂ miss = inj₂ (prior , miss)

  -- A proof-bearing three-way readout, NOT a total decision algorithm.
  data Observation (P : S → Set) (seed : S) : Set where
    reached : Reaches P seed → Observation P seed
    excluded : Avoids P seed → Observation P seed
    unresolved : (n : Nat) → NoHitThrough P seed n → Observation P seed

  observeThrough : (P : S → Set) →
    ((s : S) → P s ⊎ (P s → ⊥)) →
    (seed : S) (n : Nat) → Observation P seed
  observeThrough P decide seed n with prefixCheck P decide seed n
  ... | inj₁ hit = reached hit
  ... | inj₂ miss = unresolved n miss

------------------------------------------------------------------------
-- Literal same-start Syracuse orbit. Reuse the existing map, stopping
-- compiler and survivor inverse-limit. Reaching one is a target event,
-- not termination of the raw Syracuse map (one and two recur).
------------------------------------------------------------------------

module Collatz where
  module N = Network Sy.PositiveNat Sy.shortcutSyracuse

  orbitShift : (x : Sy.PositiveNat) (n : Nat) →
    N.H.orbit (Sy.shortcutSyracuse x) n ≡ Sy.shortcutSyracuse (N.H.orbit x n)
  orbitShift x zero = refl
  orbitShift x (suc n) = cong Sy.shortcutSyracuse (orbitShift x n)

  orbitLiteral : (x : Sy.PositiveNat) (n : Nat) →
    N.H.orbit x n ≡ Sy.syracuseIterate n x
  orbitLiteral x zero = refl
  orbitLiteral x (suc n) =
    trans (sym (orbitShift x n)) (orbitLiteral (Sy.shortcutSyracuse x) n)

  networkLiteral : (x : Sy.PositiveNat) (n : Nat) →
    N.at x n ≡ Sy.syracuseIterate n x
  networkLiteral x n = trans (N.atOrbit x n) (orbitLiteral x n)

  One : Sy.PositiveNat → Set
  One y = y ≡ Sy.one

  Smaller : Sy.PositiveNat → Sy.PositiveNat → Set
  Smaller x y = Sy.toNat y < Sy.toNat x

  networkToStopping : (x : Sy.PositiveNat) → N.Reaches One x → Stop.ReachesOne x
  networkToStopping x (n , eq) = n , trans (sym (networkLiteral x n)) eq

  stoppingToNetwork : (x : Sy.PositiveNat) → Stop.ReachesOne x → N.Reaches One x
  stoppingToNetwork x (n , eq) = n , trans (networkLiteral x n) eq

  networkToDescent : (x : Sy.PositiveNat) →
    N.Reaches (Smaller x) x → Stop.StrictDescentWithin x
  networkToDescent x (n , lt) =
    n , subst (Smaller x) (networkLiteral x n) lt

  descentToNetwork : (x : Sy.PositiveNat) →
    Stop.StrictDescentWithin x → N.Reaches (Smaller x) x
  descentToNetwork x (n , lt) =
    n , subst (Smaller x) (sym (networkLiteral x n)) lt

  networkAvoidsToSurvivor : (x : Sy.PositiveNat) →
    N.Avoids (Smaller x) x → Tower.InverseLimitPoint (Survivor.survivorTower x)
  networkAvoidsToSurvivor x avoids =
    Survivor.inversePointFromAllHorizon
      (λ n lt → avoids n (subst (Smaller x) (sym (networkLiteral x n)) lt))

  survivorToNetworkAvoids : (x : Sy.PositiveNat) →
    Tower.InverseLimitPoint (Survivor.survivorTower x) → N.Avoids (Smaller x) x
  survivorToNetworkAvoids x point n lt =
    Survivor.allHorizonFromInversePoint point n
      (subst (Smaller x) (networkLiteral x n) lt)

  -- Reverse solve the original terminal goal: actual finite target hit
  -- at each nontrivial start suffices, not just absence of a known survivor.
  allNetworkDescentToStopping :
    ((x : Sy.PositiveNat) → 1 < Sy.toNat x → N.Reaches (Smaller x) x) →
    (x : Sy.PositiveNat) → Stop.ReachesOne x
  allNetworkDescentToStopping hits = Stop.universalStoppingFromStrictDescent
    (record { descend = λ x nontrivial → networkToDescent x (hits x nontrivial) })

------------------------------------------------------------------------
-- Undecidability is transported across the actual compiled network,
-- not inferred from its graph shape. The same external CM2 model theorem
-- remains an explicit premise.
------------------------------------------------------------------------

programSize : CM.CM2Program → Nat
programSize [] = zero
programSize (i ∷ is) = suc (programSize is)

sourceHalts : CM.CM2Program → C.Config → Set
sourceHalts p seed = W.Source.Halts seed
  where
    module W = CM.WholeSimulation p

networkHalts : CM.CM2Program → C.Config → Set
networkHalts p seed = Σ Nat (λ n → W.Target.H.pointAt (W.Target.whole seed) n ≡ nothing)
  where
    module W = CM.WholeSimulation p

sourceModel : U.UniversalComputationSource
sourceModel = record
  { Program = CM.CM2Program ; Input = C.Config ; Halts = sourceHalts
  ; zeroInput = C.cfg 0 0 0 ; size = programSize }

networkModel : U.UniversalComputationSource
networkModel = record
  { Program = CM.CM2Program ; Input = C.Config ; Halts = networkHalts
  ; zeroInput = C.cfg 0 0 0 ; size = programSize }

sourceToNetwork : (p : CM.CM2Program) (seed : C.Config) →
  sourceHalts p seed → networkHalts p seed
sourceToNetwork p seed (n , eq) = n , trans (W.wholeAt seed n) eq
  where
    module W = CM.WholeSimulation p

networkToSource : (p : CM.CM2Program) (seed : C.Config) →
  networkHalts p seed → sourceHalts p seed
networkToSource p seed (n , eq) = n , trans (sym (W.wholeAt seed n)) eq
  where
    module W = CM.WholeSimulation p

pullbackDecider : U.ExactHaltingDecider networkModel → U.ExactHaltingDecider sourceModel
pullbackDecider decider = record
  { decide = U.decide decider
  ; positiveSound = λ p i yes → networkToSource p i (U.positiveSound decider p i yes)
  ; negativeSound = λ p i no hit → U.negativeSound decider p i no (sourceToNetwork p i hit)
  }

networkUndecidability :
  U.UniversalHaltingUndecidabilityResult sourceModel →
  U.UniversalHaltingUndecidabilityResult networkModel
networkUndecidability source = record
  { noExactTotalHaltingDecider = λ decider →
      U.noExactTotalHaltingDecider source (pullbackDecider decider) }
