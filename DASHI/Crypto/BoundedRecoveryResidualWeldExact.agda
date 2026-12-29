module DASHI.Crypto.BoundedRecoveryResidualWeldExact where

-- Shared verification/reopening seam, not a cryptanalytic search algorithm.
-- Arora--Ge (2011): finite-error polynomial constraints.
-- Regev (2005): LWE. NIST FIPS 203/204: distinct module-lattice schemes.
-- DASHI donor: MLWEKeyStateResidualExact and ConsumerIndexedResidualRefinementExact.
open import Agda.Builtin.Nat using (Nat; zero; suc; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Empty using (⊥)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Nat.Base using (_≤_)
open import Relation.Binary.PropositionalEquality using (cong; subst)
import DASHI.Crypto.MLWEKeyStateResidualExact as MLWE
import DASHI.Core.ConsumerIndexedResidualRefinementExact as R

-- An exact error alphabet may be represented by an equivalent predicate.
-- The equivalence must be paid on the SAME error carrier.
record ErrorPredicateWeld (K : MLWE.NoisyLinearKeyState) : Set₁ where
  field
    Algebraic : MLWE.Error K → Set
    forward : ∀ e → MLWE.Small K e → Algebraic e
    reverse : ∀ e → Algebraic e → MLWE.Small K e

open ErrorPredicateWeld

algebraicCandidate : (K : MLWE.NoisyLinearKeyState) →
  ErrorPredicateWeld K → MLWE.Public K → MLWE.Secret K → Set
algebraicCandidate K W p s = Algebraic W (MLWE.candidateResidual K p s)

candidateForward : ∀ {K} (W : ErrorPredicateWeld K) p s →
  MLWE.CandidatePlausible K p s → algebraicCandidate K W p s
candidateForward {K} W p s = forward W (MLWE.candidateResidual K p s)

candidateReverse : ∀ {K} (W : ErrorPredicateWeld K) p s →
  algebraicCandidate K W p s → MLWE.CandidatePlausible K p s
candidateReverse {K} W p s = reverse W (MLWE.candidateResidual K p s)

trueSecretAlgebraic : ∀ {K} (W : ErrorPredicateWeld K)
  (s : MLWE.Secret K) (e : MLWE.Error K) →
  MLWE.Small K e → algebraicCandidate K W (MLWE.publish K s e) s
trueSecretAlgebraic {K} W s e small =
  candidateForward W (MLWE.publish K s e) s
    (MLWE.trueSecretPassesResidualTest {state = K} {secret = s} {error = e} small)

-- RH-style observer sufficiency: keep exactly the coordinate required to
-- reopen the residual of a genuine published pair. No discovery is supplied.
Fine : MLWE.NoisyLinearKeyState → Set
Fine K = MLWE.Secret K × MLWE.Error K

publicObserver : (K : MLWE.NoisyLinearKeyState) → Fine K → MLWE.Public K
publicObserver K (s , e) = MLWE.publish K s e

retainedObserver : (K : MLWE.NoisyLinearKeyState) →
  Fine K → MLWE.Public K × MLWE.Secret K
retainedObserver K (s , e) = MLWE.publish K s e , s

reopen : (K : MLWE.NoisyLinearKeyState) →
  MLWE.Public K × MLWE.Secret K → Fine K
reopen K (p , s) = s , MLWE.candidateResidual K p s

reopenExact : (K : MLWE.NoisyLinearKeyState) (x : Fine K) →
  reopen K (retainedObserver K x) ≡ x
reopenExact K (s , e) = cong (λ r → s , r) (MLWE.correctResidual K s e)

retainedSeparates : (K : MLWE.NoisyLinearKeyState) (x y : Fine K) →
  retainedObserver K x ≡ retainedObserver K y → x ≡ y
retainedSeparates K x y eq =
  subst (λ z → z ≡ y) (reopenExact K x)
    (subst (λ z → reopen K (retainedObserver K x) ≡ z)
      (reopenExact K y) (cong (reopen K) eq))

retainedSufficient : (K : MLWE.NoisyLinearKeyState) {Outcome : Set}
  (consumer : Fine K → Outcome) →
  R.ConsumerSufficient (retainedObserver K) consumer
retainedSufficient K consumer =
  R.separatingObserverIsSufficientForEveryConsumer (retainedSeparates K) consumer

-- Short-kernel and affine fibres share a map, NOT a hardness claim.
-- Module/ring laws and concrete norm remain separate inputs.
record BoundedMap : Set₁ where
  field
    Vector Image : Set
    apply : Vector → Image
    zeroVector : Vector
    zeroImage : Image
    norm : Vector → Nat

open BoundedMap

BoundedFibre : (M : BoundedMap) → Image M → Nat → Vector M → Set
BoundedFibre M target beta x = (apply M x ≡ target) × (norm M x ≤ beta)

ShortKernel : (M : BoundedMap) → Nat → Vector M → Set
ShortKernel M beta x = BoundedFibre M (zeroImage M) beta x × (x ≡ zeroVector M → ⊥)

kernelEquation : ∀ {M beta x} → ShortKernel M beta x → apply M x ≡ zeroImage M
kernelEquation w = proj₁ (proj₁ w)

kernelBound : ∀ {M beta x} → ShortKernel M beta x → norm M x ≤ beta
kernelBound w = proj₂ (proj₁ w)

kernelNonzero : ∀ {M beta x} → ShortKernel M beta x → x ≡ zeroVector M → ⊥
kernelNonzero w = proj₂ w

assembleShortKernel : ∀ {M beta x} → apply M x ≡ zeroImage M →
  norm M x ≤ beta → (x ≡ zeroVector M → ⊥) → ShortKernel M beta x
assembleShortKernel eq bound nonzero = (eq , bound) , nonzero
