module DASHI.ComputerScience.HyperfabricNetworkCertificateExamplesExact where

-- Literal fixtures: unbounded original growth with a finite exact quotient,
-- delayed hit and recurrent non-hit. No general completeness claim for
-- bounded certificate acquisition.
open import DASHI.Core.Prelude
import DASHI.Algebra.Trit as T
import DASHI.Core.CoarseFineRelativeFibreExact as F
import DASHI.Core.GovernedIndexedResidualCubeExact as Cube
import DASHI.ComputerScience.HyperfabricIndexedDecisionQuotientExact as Q
import DASHI.ComputerScience.HyperfabricFiniteNetworkCertificateExact as C
import DASHI.ComputerScience.HyperfabricNetworkDecidabilityExact as D
import DASHI.Analysis.CollatzSyracuseConstructiveSurvivorExtractionExact as Extract
import DASHI.NumberTheory.Collatz.SyracuseExact as Sy
import DASHI.Analysis.CollatzSyracuseUniversalStoppingCompilerExact as Stop

never : Nat → Bool
never n = false

-- The fine coordinate grows forever. The constant quotient is exact
-- for this specific target ONLY; the entire Nat is retained as residual.
geometry : F.CoarseFineReopening Nat
geometry = F.coarseFineReopening ⊤ Nat (λ _ → tt) (λ n → n)
  (λ _ n → n) (λ _ → refl)

dynamics : F.CoarseDynamicsClosure geometry (λ (_ : ⊤) → suc)
dynamics = F.coarseDynamicsClosure (λ _ _ → tt) (λ _ _ → refl)

consumer : F.CoarseConsumerFactorisation geometry never
consumer = F.coarseConsumerFactorisation (λ _ → false) (λ _ → refl)

module Growth = Q.Quotient Nat suc never geometry dynamics consumer

unitEq : (x y : ⊤) → (x ≡ y) ⊎ (x ≡ y → ⊥)
unitEq tt tt = inj₁ refl

module Finite = C.Search ⊤ Growth.next Growth.read unitEq

falseNotTrue : false ≡ true → ⊥
falseNotTrue ()

oneRegion : Finite.Certificate tt (tt ∷ [])
oneRegion = record
  { initial = Finite.here
  ; transitions = Finite.here , tt
  ; misses = falseNotTrue , tt }

-- No exploration of the infinitely many fine states is needed.
growthExcluded : (n : Nat) → Growth.Fine.Avoids Growth.FineTarget n
growthExcluded n =
  Growth.avoidBackward n (Finite.certifyExclusion oneRegion)

growthReadout : (n : Nat) → T.Trit
growthReadout n = Growth.trit (Growth.Fine.excluded (growthExcluded n))

growthReadoutNegative : (n : Nat) → growthReadout n ≡ T.neg
growthReadoutNegative n = refl

-- The quotient may close the named consumer; the residual still changes.
growthResidualRetained : (n : Nat) →
  F.reopen geometry (Growth.key n) (F.relativeFine geometry n) ≡ n
growthResidualRetained = Growth.reopenExact

-- Reuse actual Collatz finite-barrier producer, not a parallel stopping
-- theorem. Every certified finite source barrier gives a network target hit.
collatzBarrierHit : (x : Sy.PositiveNat) (h : Nat) →
  (Extract.SurvivesThrough x h → ⊥) →
  D.Collatz.N.Reaches (D.Collatz.Smaller x) x
collatzBarrierHit x h barrier = D.Collatz.descentToNetwork x
  (Extract.finiteBarrierExtractsDescent x h barrier)

collatzBarrierSourceStops :
  Extract.FiniteSurvivorBarrierSource → (x : Sy.PositiveNat) → Stop.ReachesOne x
collatzBarrierSourceStops = Extract.finiteBarrierToUniversalStopping

------------------------------------------------------------------------
-- Nontrivial two-component, two-phase quotient: same infinite growth
-- can reach or avoid the target depending on the retained component.
------------------------------------------------------------------------

flip : Bool → Bool
flip false = true
flip true = false

and : Bool → Bool → Bool
and false b = false
and true b = b

Phase : Set
Phase = Bool × Bool

FinePhase : Set
FinePhase = Phase × Nat

phaseStep : Phase → Phase
phaseStep (enabled , phase) = enabled , flip phase

finePhaseStep : FinePhase → FinePhase
finePhaseStep (k , n) = phaseStep k , suc n

phaseTarget : Phase → Bool
phaseTarget (enabled , phase) = and enabled phase

finePhaseTarget : FinePhase → Bool
finePhaseTarget (k , n) = phaseTarget k

phaseGeometry : F.CoarseFineReopening FinePhase
phaseGeometry = F.coarseFineReopening Phase Nat proj₁ proj₂
  (λ k n → k , n) (λ { (k , n) → refl })

phaseDynamics : F.CoarseDynamicsClosure phaseGeometry (λ (_ : ⊤) → finePhaseStep)
phaseDynamics = F.coarseDynamicsClosure (λ _ → phaseStep) (λ { _ (k , n) → refl })

phaseConsumer : F.CoarseConsumerFactorisation phaseGeometry finePhaseTarget
phaseConsumer = F.coarseConsumerFactorisation phaseTarget (λ { (k , n) → refl })

module Phased = Q.Quotient FinePhase finePhaseStep finePhaseTarget
  phaseGeometry phaseDynamics phaseConsumer

enabledHits : (n : Nat) →
  Phased.Fine.Reaches Phased.FineTarget ((true , false) , n)
enabledHits n = Phased.reachBackward ((true , false) , n) (1 , refl)

disabledRegion : (phase : Bool) →
  Phased.Coarse.ClosedRegion Phased.CoarseTarget (false , phase)
disabledRegion phase = record
  { region = λ k → proj₁ k ≡ false
  ; initial = refl
  ; closed = λ { (enabled , p) eq → eq }
  ; excludes = λ { (.false , p) refl hit → falseNotTrue hit } }

disabledAvoids : (phase : Bool) (n : Nat) →
  Phased.Fine.Avoids Phased.FineTarget ((false , phase) , n)
disabledAvoids phase n = Phased.liftRegion ((false , phase) , n) (disabledRegion phase)

-- A coarse key which drops the enabled bit is unsafe: the two states
-- share their phase at t=0, but their t=1 target observations differ.
phaseOnlyFutureFails :
  finePhaseTarget (finePhaseStep ((true , false) , 0)) ≡
  finePhaseTarget (finePhaseStep ((false , false) , 0)) → ⊥
phaseOnlyFutureFails ()
