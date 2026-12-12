module DASHI.Crypto.ShorCertifiedInputCostBoundaryExact where

-- Audit actual certified split/run adapters, not a new factoring route.
open import DASHI.Core.Prelude
import DASHI.Crypto.FiniteFactorArithmetic as F
import DASHI.Crypto.ShorFactoring as S
import DASHI.Crypto.ShorQuantumRunFactorTransportExact as T
import DASHI.ComputerScience.ShorQuantumFactorProducerReceiptExact as P
import DASHI.ComputerScience.QuantumExecutionFibreAdapterExact as E

-- The premise already contains a CertifiedShorSplit; this receipt
-- cannot certify acquisition of a factor from N alone.
inputAlreadyHasFactor : ∀ {N} → S.ShorFactoringProblem N →
  Σ Nat (λ d → F.FactorCertificate N d)
inputAlreadyHasFactor p = F.extractCertifiedFactor (S.split p)

sameInputFactor : ∀ {N} (p : S.ShorFactoringProblem N)
  (r : S.QuantumShorFactoringRun p) →
  T.quantumShorFactorFromRecoveredOrder p r ≡ inputAlreadyHasFactor p
sameInputFactor = T.quantumRecoveredOrderFactorAgreesWithClassical

suppliedProfileExact : ∀ {N} (p : S.ShorFactoringProblem N)
  (r : S.QuantumShorFactoringRun p) (c : E.QuantumCostProfile) →
  E.cost (P.quantumShorRunExecutionFibre p r c) ≡ c
suppliedProfileExact p r c = refl

-- Distinct formal profiles may be attached to the same successful run.
-- These are deliberately arbitrary profiles, NOT valid hardware receipts.
profileA profileB : E.QuantumCostProfile
profileA = E.quantumCostProfile 0 0 0 0 0 0 0 0 0
profileB = E.quantumCostProfile 0 0 0 0 0 0 0 1 0

profileDifferent : profileA ≡ profileB → ⊥
profileDifferent ()

-- Therefore the adapter alone does not select a unique resource profile.
uniqueProfileFromAdapterImpossible : ∀ {N}
  (p : S.ShorFactoringProblem N) (r : S.QuantumShorFactoringRun p) →
  (∀ c d → E.cost (P.quantumShorRunExecutionFibre p r c) ≡
           E.cost (P.quantumShorRunExecutionFibre p r d)) → ⊥
uniqueProfileFromAdapterImpossible p r same = profileDifferent (same profileA profileB)
