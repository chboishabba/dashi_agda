module DASHI.ComputerScience.ShorLiteralFourierSourceExact where

-- Literal finite character sum, not an elementary quantum compiler.
-- Reuse the actual vector lookup and scalar resolution owners.
open import DASHI.Core.Prelude
import Data.Fin.Base as Fin
open import Data.List.Base using (map; allFin; length)
import DASHI.Foundations.Base369Nat as B369
import DASHI.Algebra.Quantum.FiniteQuantumRegister as F
import DASHI.Algebra.Quantum.QuantumFourierTransformFinite as QFT
import DASHI.Algebra.Quantum.ShorCyclicPhaseAmplitudeQFTExact as P
import DASHI.Algebra.Quantum.ShorFiniteVectorAmplitudeRegisterExact as V
import DASHI.Algebra.Quantum.ShorCyclicCharacterResolutionExact as R
import DASHI.ComputerScience.ShorAmplitudeSupportBoundaryExact as S

mapLength : ∀ {A B : Set} (f : A → B) xs → length (map f xs) ≡ length xs
mapLength f [] = refl
mapLength f (_ ∷ xs) = cong suc (mapLength f xs)

allFinLength : ∀ n → length (allFin n) ≡ n
allFinLength zero = refl
allFinLength (suc n)
  rewrite mapLength Fin.suc (allFin n) | allFinLength n = refl

module SourceWork {Q : Nat} {Coefficient : Set}
  (A : P.CyclicPhaseCoefficientAuthority Coefficient Q) where

  term : (Fin.Fin Q → Coefficient) → Fin.Fin Q → Fin.Fin Q → Coefficient
  term v k x = P.multiplyCoefficient A (P.normalisation A)
    (P.multiplyCoefficient A (P.phase A k x) (v x))

  -- Each literal term is two coefficient multiplications and the
  -- original right fold contributes one addition (including zeros).
  -- Count source operations, not optimized compiler instructions.
  eval : (Fin.Fin Q → Coefficient) → Fin.Fin Q → List (Fin.Fin Q) →
    Coefficient × (Nat × Nat)
  eval v k [] = P.zeroCoefficient A , (zero , zero)
  eval v k (x ∷ xs) =
    let rest = eval v k xs in
    P.addCoefficient A (term v k x) (proj₁ rest) ,
      (suc (proj₁ (proj₂ rest)) , suc (suc (proj₂ (proj₂ rest))))

  evalValue : ∀ v k xs → proj₁ (eval v k xs) ≡ V.sumCoefficients A (term v k) xs
  evalValue v k [] = refl
  evalValue v k (x ∷ xs) =
    cong (P.addCoefficient A (term v k x)) (evalValue v k xs)

  evalAdds : ∀ v k xs → proj₁ (proj₂ (eval v k xs)) ≡ length xs
  evalAdds v k [] = refl
  evalAdds v k (_ ∷ xs) = cong suc (evalAdds v k xs)

  evalMuls : ∀ v k xs → proj₂ (proj₂ (eval v k xs)) ≡ length xs * 2
  evalMuls v k [] = refl
  evalMuls v k (_ ∷ xs) = cong suc (cong suc (evalMuls v k xs))

  coefficientValue : ∀ v k →
    proj₁ (eval v k (allFin Q)) ≡ R.scalarForward A v k
  coefficientValue v k = evalValue v k (allFin Q)

  coefficientAdds : ∀ v k → proj₁ (proj₂ (eval v k (allFin Q))) ≡ Q
  coefficientAdds v k = trans (evalAdds v k (allFin Q)) (allFinLength Q)

  coefficientMuls : ∀ v k → proj₂ (proj₂ (eval v k (allFin Q))) ≡ Q * 2
  coefficientMuls v k = trans (evalMuls v k (allFin Q))
    (cong (_* 2) (allFinLength Q))

  tableValue : ∀ {N} (table : V.AmplitudeTable Coefficient Q N) k j →
    proj₁ (eval (λ x → V.tableLookup table x j) k (allFin Q)) ≡
    V.tableLookup (V.vectorForwardTable A table) k j
  tableValue table k j =
    trans (coefficientValue (λ x → V.tableLookup table x j) k)
      (sym (R.vectorForwardLookup A table k j))

  sumCount : ∀ {I : Set} → (I → Nat) → List I → Nat
  sumCount f [] = zero
  sumCount f (i ∷ is) = f i + sumCount f is

  sumConstant : ∀ {I : Set} (f : I → Nat) (c : Nat) xs →
    (∀ i → f i ≡ c) → sumCount f xs ≡ length xs * c
  sumConstant f c [] h = refl
  sumConstant f c (i ∷ is) h rewrite h i | sumConstant f c is h = refl

  adds : ∀ {N} → V.AmplitudeTable Coefficient Q N → Nat
  adds {N} table = sumCount
    (λ k → sumCount (λ j → proj₁ (proj₂
      (eval (λ x → V.tableLookup table x j) k (allFin Q)))) (allFin (suc N)))
    (allFin Q)

  muls : ∀ {N} → V.AmplitudeTable Coefficient Q N → Nat
  muls {N} table = sumCount
    (λ k → sumCount (λ j → proj₂ (proj₂
      (eval (λ x → V.tableLookup table x j) k (allFin Q)))) (allFin (suc N)))
    (allFin Q)

  tableAdds : ∀ {N} (table : V.AmplitudeTable Coefficient Q N) →
    adds table ≡ Q * (suc N * Q)
  tableAdds {N} table =
    trans (sumConstant _ (suc N * Q) (allFin Q) λ k →
      trans (sumConstant _ Q (allFin (suc N)) λ j →
        coefficientAdds (λ x → V.tableLookup table x j) k)
        (cong (_* Q) (allFinLength (suc N))))
      (cong (_* (suc N * Q)) (allFinLength Q))

  tableMuls : ∀ {N} (table : V.AmplitudeTable Coefficient Q N) →
    muls table ≡ Q * (suc N * (Q * 2))
  tableMuls {N} table =
    trans (sumConstant _ (suc N * (Q * 2)) (allFin Q) λ k →
      trans (sumConstant _ (Q * 2) (allFin (suc N)) λ j →
        coefficientMuls (λ x → V.tableLookup table x j) k)
        (cong (_* (Q * 2)) (allFinLength (suc N))))
      (cong (_* (suc N * (Q * 2))) (allFinLength Q))

-- Literal spreading from the actual character sum, under the ordinary
-- zero/one/normalisation laws (not a supplied spreading conclusion).
module Pulse {q N : Nat} {Coefficient : Set}
  (qNZ : B369.NonZero (suc (suc q))) (nNZ : B369.NonZero N) (base : Nat)
  (A : P.CyclicPhaseCoefficientAuthority Coefficient (suc (suc q))) where

  Q = suc (suc q)
  module B = S.OnRegister qNZ nNZ base A
  module W = SourceWork A
  zeroC = P.zeroCoefficient A
  oneC = P.oneCoefficient A
  alpha = P.normalisation A

  record Laws : Set where
    field
      addZero : ∀ x → P.addCoefficient A x zeroC ≡ x
      mulZero : ∀ x → P.multiplyCoefficient A x zeroC ≡ zeroC
      mulOne : ∀ x → P.multiplyCoefficient A x oneC ≡ x
      zeroCharacter : ∀ k → P.phase A k Fin.zero ≡ oneC
      alphaNonzero : alpha ≡ zeroC → ⊥

  open Laws

  pulse : Fin.Fin Q → Fin.Fin (suc N) → Coefficient
  pulse Fin.zero j = oneC
  pulse (Fin.suc k) j = zeroC

  table : V.AmplitudeTable Coefficient Q N
  table = V.tabulateTable pulse

  state : B.State
  state = V.vectorAmplitudeState Fin.zero table

  pulseOneRow : B.OneRow state
  pulseOneRow = Fin.zero , outside
    where
    outside : ∀ k j → (k ≡ Fin.zero → ⊥) → B.at state k j ≡ zeroC
    outside Fin.zero j ne = ⊥-elim (ne refl)
    outside (Fin.suc k) j ne = V.lookupTabulateTable pulse (Fin.suc k) j

  sumZero : (L : Laws) (xs : List (Fin.Fin Q)) →
    V.sumCoefficients A (λ _ → zeroC) xs ≡ zeroC
  sumZero L [] = refl
  sumZero L (_ ∷ xs) rewrite sumZero L xs = addZero L zeroC

  -- Explicitly retain the real finite sum and its tail.
  tailZero : (L : Laws) (k : Fin.Fin Q) (j : Fin.Fin (suc N))
    (xs : List (Fin.Fin (suc q))) →
    V.sumCoefficients A (W.term (λ x → V.tableLookup table x j) k)
      (map Fin.suc xs) ≡ zeroC
  tailZero L k j [] = refl
  tailZero L k j (x ∷ xs)
    rewrite V.lookupTabulateTable pulse (Fin.suc x) j
          | mulZero L (P.phase A k (Fin.suc x))
          | mulZero L alpha
          | tailZero L k j xs = addZero L zeroC

  scalarPulse : (L : Laws) (k : Fin.Fin Q) (j : Fin.Fin (suc N)) →
    R.scalarForward A (λ x → V.tableLookup table x j) k ≡ alpha
  scalarPulse L k j
    rewrite V.lookupTabulateTable pulse Fin.zero j
          | zeroCharacter L k
          | mulOne L oneC
          | mulOne L alpha
          | tailZero L k j (allFin (suc q)) = addZero L alpha

  forwardPulse : (L : Laws) (k : Fin.Fin Q) (j : Fin.Fin (suc N)) →
    B.at (V.vectorForwardState A state) k j ≡ alpha
  forwardPulse L k j = trans (R.vectorForwardLookup A table k j)
    (scalarPulse L k j)

  forwardPulseNonzero : (L : Laws) (k : Fin.Fin Q) (j : Fin.Fin (suc N)) →
    B.at (V.vectorForwardState A state) k j ≡ zeroC → ⊥
  forwardPulseNonzero L k j h =
    alphaNonzero L (trans (sym (forwardPulse L k j)) h)

  module Obstruction {Label : Set}
    (action : Label → F.ReversibleCircuit B.register)
    (preserves : ∀ l s → B.OneRow s → B.OneRow (F.run (action l) s)) where
    module T = B.Trace action preserves

    -- The exact original Fourier circuit, not an arbitrary operation.
    noRowPreservingFourier : (L : Laws)
      (I : R.CyclicCharacterResolutionAuthority A) (t : List Label) →
      T.R.Realizes t
        (QFT.fourierCircuit (V.vectorFiniteFourierTransform qNZ nNZ base A
          (R.vectorInversionFromCharacterResolution A I))) → ⊥
    noRowPreservingFourier L I t h =
      T.cannotRealize t
        (QFT.fourierCircuit (V.vectorFiniteFourierTransform qNZ nNZ base A
          (R.vectorInversionFromCharacterResolution A I)))
        state Fin.zero (Fin.suc Fin.zero) Fin.zero Fin.zero pulseOneRow
        (λ ()) (forwardPulseNonzero L Fin.zero Fin.zero)
        (forwardPulseNonzero L (Fin.suc Fin.zero) Fin.zero) h
