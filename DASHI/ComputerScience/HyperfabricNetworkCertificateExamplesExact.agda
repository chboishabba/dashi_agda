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
