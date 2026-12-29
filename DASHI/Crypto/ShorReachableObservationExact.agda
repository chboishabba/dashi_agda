module DASHI.Crypto.ShorReachableObservationExact where

-- Repair the overly strong total supported-selector premise of the existing
-- canonical machine. Retain actual post-oracle/post-QFT state, refusal, and
-- the original exact-order verifier. No claim of a stochastic sampler.
open import DASHI.Core.Prelude
open import Data.Maybe.Base using (Maybe; just; nothing)
import Data.Fin.Base as Fin
import DASHI.Foundations.Base369Nat as B369
import DASHI.Algebra.Quantum.FiniteQuantumRegister as F
import DASHI.Algebra.Quantum.QuantumFourierTransformFinite as QFT
import DASHI.Algebra.Quantum.GeneralShor as Shor
import DASHI.Algebra.Quantum.ShorAmplitudeExecutionPrefixExact as Prefix
import DASHI.Algebra.Quantum.ShorCyclicExponentBasisExact as Basis
import DASHI.Algebra.Quantum.ShorCyclicPhaseAmplitudeQFTExact as P
import DASHI.Algebra.Quantum.ShorFiniteVectorAmplitudeRegisterExact as V
import DASHI.Algebra.Quantum.ShorFiniteVectorExecutionPrefixExact as VP
import DASHI.Crypto.ShorCanonicalCoefficientSupportExact as CS
import DASHI.Crypto.ShorFiniteVectorSupportedObservationExact as S
import DASHI.Crypto.ShorFiniteVectorFourierObservationExact as O
import DASHI.Crypto.ShorContinuedFractionCandidateExact as Candidate
import DASHI.Crypto.FiniteFactorArithmetic as Factor
import DASHI.Crypto.ShorOrderFinding as Order
import DASHI.Crypto.ShorReversiblePowModOracleWeldExact as Pow
import DASHI.Crypto.ShorFourierOrderCandidateVerificationExact as Verify

module Boundary {C Q N} (A : P.CyclicPhaseCoefficientAuthority C Q) where
  support = CS.canonicalCoefficientSupport A

  zeroState : Fin.Fin Q → V.VectorAmplitudeState Q N A
  zeroState tag = V.vectorAmplitudeState tag
    (V.tabulateTable (λ _ _ → P.zeroCoefficient A))

  zeroRefuses : ∀ tag → S.SupportedExponentOutcome support (zeroState tag) → ⊥
  zeroRefuses tag (i , j , nonzero) =
    nonzero (V.lookupTabulateTable (λ _ _ → P.zeroCoefficient A) i j)

  -- A total selector is impossible whenever the register has a basis index.
  totalSelectorImpossible : Fin.Fin Q →
    ((state : V.VectorAmplitudeState Q N A) →
       S.SupportedExponentOutcome support state) → ⊥
  totalSelectorImpossible tag select = zeroRefuses tag (select (zeroState tag))

module Reachable {N a r Q C}
  (problem : Order.ModularOrderProblem N a r)
  (qNZ : B369.NonZero Q)
  (A : P.CyclicPhaseCoefficientAuthority C Q)
  (I : V.VectorCyclicPhaseInversionAuthority A) where

  nNZ = Pow.orderModulusNonZero problem
  register = V.vectorAmplitudeRegister qNZ nNZ a A
  prefix = VP.compileFiniteVectorExecutionPrefix qNZ nNZ a A I
  State : Set
  State = V.VectorAmplitudeState Q N A
  support = CS.canonicalCoefficientSupport A

  finalState : State → State
  finalState state = QFT.fourier (Prefix.amplitudeFourierTransform prefix)
    (F.run (Prefix.amplitudeOracleCircuit prefix) state)

  -- Both the exact state and the observation/refusal remain in the sample.
  Sample : Set
  Sample = Σ State (λ state → Maybe (S.SupportedExponentOutcome support state))

  candidate : ∀ {state : State} → S.SupportedExponentOutcome support state → Nat
  candidate out = Candidate.continuedFractionPeriodCandidate problem
    (O.canonicalFourierSample Q (fst out))

  successful : Sample → Set
  successful (state , nothing) = ⊥
  successful (state , just out) = Factor.ExactOrderCertificate N a (candidate out)

  recover : Sample → Nat
  recover (state , nothing) = zero
  recover (state , just out) = candidate out

  recoveryExact : ∀ sample → successful sample → recover sample ≡ r
  recoveryExact (state , nothing) cert = ⊥-elim cert
  recoveryExact (state , just out) cert =
    Verify.exactOrderCertificateUnique cert (Order.exactOrder problem)

  -- Seed remains visible at measurement, not encoded by corrupting the
  -- prepared state. No distribution or independence asserted here.
  module Execution
    (prepare : Nat → State)
    (measure : Nat → (state : State) →
      Maybe (S.SupportedExponentOutcome support state)) where

    execute : Nat → Sample
    execute seed = finalState (prepare seed) , measure seed (finalState (prepare seed))

    actualState : ∀ seed → fst (execute seed) ≡ finalState (prepare seed)
    actualState seed = refl

    machine : Shor.ShorPeriodFindingMachine (Order.asHiddenPeriodProblem problem)
    machine = record
      { periodBasis = Basis.cyclicExponentBasis Q qNZ
      ; periodRegister = register
      ; periodFourierTransform = Prefix.amplitudeFourierTransform prefix
      ; PeriodSample = Sample
      ; periodExecute = execute
      ; periodSuccessful = successful
      ; recoverPeriod = recover
      ; periodSuccessfulRecovery = λ seed → recoveryExact (execute seed)
      }
