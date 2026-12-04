module DASHI.Crypto.ShorFiniteVectorBornSupportExact where

-- On the actual Shor vector state, a nonzero total Born weight implies
-- a supported row if coefficient zero is decidable. This is an
-- existence/validity theorem, NOT a probability sampler.
open import DASHI.Core.Prelude
open import Relation.Nullary using (Dec; yes; no)
import Data.Fin.Base as Fin
open import Data.List.Base using (allFin)
import DASHI.Algebra.Quantum.ShorCyclicPhaseAmplitudeQFTExact as P
import DASHI.Algebra.Quantum.ShorFiniteVectorAmplitudeRegisterExact as V
import DASHI.Crypto.ShorFiniteVectorBornWeightsExact as W
import DASHI.Crypto.ShorCanonicalCoefficientSupportExact as CS
import DASHI.Crypto.ShorFiniteVectorSupportedObservationExact as S

-- Constructive finite search, retains all-zero evidence on refusal.
scan : ∀ {n} (Hit Miss : Fin.Fin n → Set) →
  (∀ i → Hit i ⊎ Miss i) →
  (Σ (Fin.Fin n) Hit) ⊎ (∀ i → Miss i)
scan {zero} Hit Miss decide = inj₂ (λ ())
scan {suc n} Hit Miss decide with decide Fin.zero
... | inj₁ h = inj₁ (Fin.zero , h)
... | inj₂ m with scan (λ i → Hit (Fin.suc i)) (λ i → Miss (Fin.suc i))
  (λ i → decide (Fin.suc i))
...   | inj₁ (i , h) = inj₁ (Fin.suc i , h)
...   | inj₂ rest = inj₂ λ { Fin.zero → m ; (Fin.suc i) → rest i }

module Support {Q C Weight} (A : P.CyclicPhaseCoefficientAuthority C Q)
  (weights : W.CoefficientBornWeightAuthority A Weight)
  (zeroAdd : W.addWeight weights (W.zeroWeight weights) (W.zeroWeight weights)
    ≡ W.zeroWeight weights)
  (zeroDec : ∀ c → Dec (c ≡ P.zeroCoefficient A)) where

  support = CS.canonicalCoefficientSupport A

  allZero : ∀ {N} → V.VectorAmplitudeState Q N A → Set
  allZero state = ∀ i j → V.tableLookup (V.amplitudeTable state) i j
    ≡ P.zeroCoefficient A

  rowScan : ∀ {N} (state : V.VectorAmplitudeState Q N A) i →
    S.ExponentSupported support state i ⊎
    (∀ j → V.tableLookup (V.amplitudeTable state) i j ≡ P.zeroCoefficient A)
  rowScan state i = scan _ _ decide
    where
    decide : ∀ j →
      (V.tableLookup (V.amplitudeTable state) i j ≡ P.zeroCoefficient A → ⊥) ⊎
      (V.tableLookup (V.amplitudeTable state) i j ≡ P.zeroCoefficient A)
    decide j with zeroDec (V.tableLookup (V.amplitudeTable state) i j)
    ... | yes eq = inj₂ eq
    ... | no neq = inj₁ neq

  tableScan : ∀ {N} (state : V.VectorAmplitudeState Q N A) →
    S.SupportedExponentOutcome support state ⊎ allZero state
  tableScan state = scan _ _ (rowScan state)

  sumZero : ∀ {I : Set} (term : I → Weight) xs →
    (∀ i → term i ≡ W.zeroWeight weights) →
    W.sumWeights weights term xs ≡ W.zeroWeight weights
  sumZero term [] eq = refl
  sumZero term (i ∷ is) eq =
    trans (cong₂ (W.addWeight weights) (eq i) (sumZero term is eq)) zeroAdd

  zeroRow : ∀ {N} (state : V.VectorAmplitudeState Q N A) i →
    (∀ j → V.tableLookup (V.amplitudeTable state) i j ≡ P.zeroCoefficient A) →
    W.exponentWeight weights state i ≡ W.zeroWeight weights
  zeroRow {N} state i all =
    sumZero (λ j → W.normSquared weights (V.tableLookup (V.amplitudeTable state) i j))
      (allFin (suc N)) (λ j → trans (cong (W.normSquared weights) (all j))
        (W.zeroCoefficientWeight weights))

  zeroTotal : ∀ {N} (state : V.VectorAmplitudeState Q N A) →
    allZero state → W.totalVectorWeight weights state ≡ W.zeroWeight weights
  zeroTotal state all =
    sumZero (W.exponentWeight weights state) (allFin Q)
      (λ i → zeroRow state i (all i))

  supportedFromNonzeroMass : ∀ {N} (state : V.VectorAmplitudeState Q N A) →
    (W.totalVectorWeight weights state ≡ W.zeroWeight weights → ⊥) →
    S.SupportedExponentOutcome support state
  supportedFromNonzeroMass state nz with tableScan state
  ... | inj₁ hit = hit
  ... | inj₂ empty = ⊥-elim (nz (zeroTotal state empty))
