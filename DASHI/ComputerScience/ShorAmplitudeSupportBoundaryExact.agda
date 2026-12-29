module DASHI.ComputerScience.ShorAmplitudeSupportBoundaryExact where

-- An actual amplitude-table obstruction. Basis permutation is not a
-- general amplitude transform. No synthesis or factoring procedure.
open import DASHI.Core.Prelude
import Data.Fin.Base as Fin
import Data.Fin.Properties as FinP
open import Relation.Nullary using (yes; no)
import DASHI.Foundations.Base369Nat as B369
import DASHI.Algebra.Quantum.FiniteQuantumRegister as F
import DASHI.Algebra.Quantum.ShorCyclicPhaseAmplitudeQFTExact as Phase
import DASHI.Algebra.Quantum.ShorFiniteVectorAmplitudeRegisterExact as V
import DASHI.ComputerScience.ShorPrefixResourceTraceExact as X

module OnRegister {Q N : Nat} {Coefficient : Set}
  (qNZ : B369.NonZero Q) (nNZ : B369.NonZero N) (base : Nat)
  (A : Phase.CyclicPhaseCoefficientAuthority Coefficient Q) where

  register = V.vectorAmplitudeRegister qNZ nNZ base A
  State = V.VectorAmplitudeState Q N A

  at : State → Fin.Fin Q → Fin.Fin (suc N) → Coefficient
  at s k j = V.tableLookup (V.amplitudeTable s) k j

  Zero : Coefficient
  Zero = Phase.zeroCoefficient A

  -- All support lies in one exponent row, including every target slot.
  OneRow : State → Set
  OneRow s = Σ (Fin.Fin Q) (λ pivot →
    ∀ k j → (k ≡ pivot → ⊥) → at s k j ≡ Zero)

  -- A row permutation may also permute target slots within each row.
  -- The proof below only uses that rows are not mixed.
  rowPermutationPreserves : (c : F.ReversibleCircuit register) →
    (p pinv : Fin.Fin Q → Fin.Fin Q) →
    (∀ k → pinv (p k) ≡ k) →
    (target : Fin.Fin Q → Fin.Fin (suc N) → Fin.Fin (suc N)) →
    (∀ s k j → at (F.run c s) k j ≡ at s (p k) (target k j)) →
    ∀ s → OneRow s → OneRow (F.run c s)
  rowPermutationPreserves c p pinv inverse target exact s (pivot , h) =
    pinv pivot , λ k j ne →
      trans (exact s k j)
        (h (p k) (target k j)
          (λ eq → ne (trans (sym (inverse k)) (cong pinv eq))))

  -- Composition uses the actual replay of the actual finite register.
  module Trace {Label : Set} (action : Label → F.ReversibleCircuit register)
    (preserves : ∀ l s → OneRow s → OneRow (F.run (action l) s)) where
    module R = X.Replay action

    preservesTrace : ∀ t s → OneRow s → OneRow (R.execute t s)
    preservesTrace [] s h = h
    preservesTrace (l ∷ ls) s h =
      preservesTrace ls (F.run (action l) s) (preserves l s h)

    twoRowsNotOne : ∀ s k l j m →
      (k ≡ l → ⊥) →
      (at s k j ≡ Zero → ⊥) →
      (at s l m ≡ Zero → ⊥) →
      OneRow s → ⊥
    twoRowsNotOne s k l j m distinct nzK nzL (pivot , outside)
      with FinP._≟_ k pivot
    ... | yes eq = nzL (outside l m (λ eq' → distinct (trans eq (sym eq'))))
    ... | no ne = nzK (outside k j ne)

    -- If the literal Fourier operation produces two distinct supported
    -- rows on a one-row input, no trace in this library realizes it.
    cannotRealize : ∀ t (c : F.ReversibleCircuit register) s k l j m →
      OneRow s →
      (k ≡ l → ⊥) →
      (at (F.run c s) k j ≡ Zero → ⊥) →
      (at (F.run c s) l m ≡ Zero → ⊥) →
      R.Realizes t c → ⊥
    cannotRealize t c s k l j m input distinct nzK nzL realizes =
      twoRowsNotOne (F.run c s) k l j m distinct nzK nzL
        (subst OneRow (realizes s) (preservesTrace t s input))
