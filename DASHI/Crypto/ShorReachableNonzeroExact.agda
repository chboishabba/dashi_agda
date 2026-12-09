module DASHI.Crypto.ShorReachableNonzeroExact where

-- The existing Vec register contains zero; restrict the measurement
-- domain by a theorem on the actual reversible maps, not by an axiom
-- that every table has support. This is not a random sampler.
open import DASHI.Core.Prelude
import Data.Fin.Base as Fin
open import Data.List.Base using (allFin)
open import Relation.Nullary using (Dec; yes; no)
import DASHI.Foundations.Base369Nat as B369
import DASHI.Algebra.Quantum.ShorCyclicPhaseAmplitudeQFTExact as P
import DASHI.Algebra.Quantum.ShorFiniteVectorAmplitudeRegisterExact as V
import DASHI.Algebra.Quantum.ShorCyclicCharacterResolutionExact as R
import DASHI.Crypto.ShorCanonicalCoefficientSupportExact as CS
import DASHI.Crypto.ShorFiniteVectorSupportedObservationExact as S
import DASHI.Crypto.ShorFiniteVectorBornSupportExact as Scan
import DASHI.Physics.Closure.R2P227729BilinearCyclotomicPadCutExact as B
import DASHI.Algebra.Quantum.ShorNormalizedCharacterMatrixExact as M

module Reachability {C Q N} (A : P.CyclicPhaseCoefficientAuthority C Q)
  (laws : B.FiniteSumAlgebra (M.ops A))
  (I : V.VectorCyclicPhaseInversionAuthority A)
  (qNZ : B369.NonZero Q) (nNZ : B369.NonZero N) (base : Nat) where

  Table = V.AmplitudeTable C Q N
  State = V.VectorAmplitudeState Q N A
  z = P.zeroCoefficient A
  alpha = P.normalisation A
  support = CS.canonicalCoefficientSupport A
  oracle = V.vectorOracleTable qNZ nNZ base A
  forward = V.vectorForwardTable {N = N} A
  inverse = V.vectorInverseTable {N = N} A

  AllZero : Table → Set
  AllZero t = ∀ i j → V.tableLookup t i j ≡ z

  Nonzero : Table → Set
  Nonzero t = AllZero t → ⊥

  zeroSum : (xs : List (Fin.Fin Q)) (f : Fin.Fin Q → C) →
    (∀ k → f k ≡ z) → V.sumCoefficients A f xs ≡ z
  zeroSum [] f h = refl
  zeroSum (k ∷ ks) f h =
    trans (cong₂ (P.addCoefficient A) (h k) (zeroSum ks f h))
      (B.FiniteSumAlgebra.sumAddZeroLeft laws z)

  zeroTerm : ∀ a b c → c ≡ z →
    P.multiplyCoefficient A a (P.multiplyCoefficient A b c) ≡ z
  zeroTerm a b c h =
    trans (cong (P.multiplyCoefficient A a)
      (trans (cong (P.multiplyCoefficient A b) h)
        (B.FiniteSumAlgebra.sumMulZeroRight laws b)))
      (B.FiniteSumAlgebra.sumMulZeroRight laws a)

  forwardZero : ∀ t → AllZero t → AllZero (forward t)
  forwardZero t h i j =
    trans (R.vectorForwardLookup A t i j)
      (zeroSum (allFin Q) _ (λ k →
        zeroTerm alpha (P.phase A i k) _ (h k j)))

  inverseZero : ∀ t → AllZero t → AllZero (inverse t)
  inverseZero t h i j =
    trans (R.vectorInverseLookup A t i j)
      (zeroSum (allFin Q) _ (λ k →
        zeroTerm alpha (P.inversePhase A i k) _ (h k j)))

  oracleZero : ∀ t → AllZero t → AllZero (oracle t)
  oracleZero t h i j =
    trans (V.vectorOracleTableLookup qNZ nNZ base A t i j)
      (h i (V.oracleTargetIndex qNZ nNZ base i j))

  oracleReflectZero : ∀ t → AllZero (oracle t) → AllZero t
  oracleReflectZero t h = subst AllZero
    (V.vectorOracleTableInvolutive qNZ nNZ base A t)
    (oracleZero (oracle t) h)

  forwardReflectZero : ∀ t → AllZero (forward t) → AllZero t
  forwardReflectZero t h = subst AllZero
    (V.inverseAfterForwardTable I t) (inverseZero (forward t) h)

  prefixNonzero : ∀ t → Nonzero t → Nonzero (forward (oracle t))
  prefixNonzero t nz h =
    nz (oracleReflectZero t (forwardReflectZero (oracle t) h))

  final : State → State
  final state = V.vectorForwardState A (V.vectorOracleState qNZ nNZ base A state)

  finalNonzero : ∀ state → Nonzero (V.amplitudeTable state) →
    Nonzero (V.amplitudeTable (final state))
  finalNonzero (V.vectorAmplitudeState tag t) = prefixNonzero t

  -- Uniform clean-column preparation on the actual finite Vec table.
  -- Nonzero is proved here; norm-one requires the separate Born law.
  uniformEntry : Fin.Fin Q → Fin.Fin (suc N) → C
  uniformEntry i Fin.zero = alpha
  uniformEntry i (Fin.suc j) = z

  uniform : Fin.Fin Q → State
  uniform tag = V.vectorAmplitudeState tag (V.tabulateTable uniformEntry)

  uniformNonzero : (alpha ≡ z → ⊥) → ∀ tag →
    Nonzero (V.amplitudeTable (uniform tag))
  uniformNonzero nz tag h =
    nz (trans (sym (V.lookupTabulateTable uniformEntry tag Fin.zero)) (h tag Fin.zero))

  module DecidableSupport (decZero : ∀ c → Dec (c ≡ z)) where
    rowScan : (t : Table) (i : Fin.Fin Q) →
      (Σ (Fin.Fin (suc N)) (λ j → V.tableLookup t i j ≡ z → ⊥))
        ⊎ (∀ j → V.tableLookup t i j ≡ z)
    rowScan t i = Scan.scan _ _ decide
      where
        decide : ∀ j → (V.tableLookup t i j ≡ z → ⊥) ⊎
          (V.tableLookup t i j ≡ z)
        decide j with decZero (V.tableLookup t i j)
        ... | yes eq = inj₂ eq
        ... | no neq = inj₁ neq

    supported : (state : State) → Nonzero (V.amplitudeTable state) →
      S.SupportedExponentOutcome support state
    supported state nz with Scan.scan _ _ (rowScan (V.amplitudeTable state))
    ... | inj₁ hit = hit
    ... | inj₂ empty = ⊥-elim (nz empty)

    reachableSupported : (state : State) → Nonzero (V.amplitudeTable state) →
      S.SupportedExponentOutcome support (final state)
    reachableSupported state nz = supported (final state) (finalNonzero state nz)

    uniformSupported : (alpha ≡ z → ⊥) → ∀ tag →
      S.SupportedExponentOutcome support (final (uniform tag))
    uniformSupported nz tag = reachableSupported (uniform tag) (uniformNonzero nz tag)
