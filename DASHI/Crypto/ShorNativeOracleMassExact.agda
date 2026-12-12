module DASHI.Crypto.ShorNativeOracleMassExact where

-- The literal oracle exchanges clean and computed residue coordinates.
-- Reuse the existing Born row/total sum, retaining the full amplitude
-- state and deriving weight invariance from this exact transposition.
open import DASHI.Core.Prelude
import Data.Fin.Base as Fin
import Data.Fin.Properties as FinP
open import Data.List.Base using (allFin; map)
open import Relation.Nullary using (yes; no)
import DASHI.Foundations.Base369Nat as B369
import DASHI.Algebra.Quantum.ShorCyclicPhaseAmplitudeQFTExact as P
import DASHI.Algebra.Quantum.ShorFiniteVectorAmplitudeRegisterExact as V
import DASHI.Crypto.ShorFiniteVectorBornWeightsExact as W
import DASHI.Crypto.ShorFiniteVectorBornProbabilityExact as Prob
import DASHI.Crypto.ShorFiniteVectorBornNormalizationExact as Norm
import DASHI.Crypto.ShorReachableNonzeroExact as NZ
import DASHI.Algebra.Quantum.ShorNormalizedCharacterMatrixExact as M
import DASHI.Physics.Closure.R2P227729BilinearCyclotomicPadCutExact as B

module Mass {C Q Weight} (A : P.CyclicPhaseCoefficientAuthority C Q)
  (weights : W.CoefficientBornWeightAuthority A Weight)
  (assoc : ∀ a b c → W.addWeight weights (W.addWeight weights a b) c ≡
    W.addWeight weights a (W.addWeight weights b c))
  (comm : ∀ a b → W.addWeight weights a b ≡ W.addWeight weights b a)
  (zeroLeft : ∀ a → W.addWeight weights (W.zeroWeight weights) a ≡ a) where

  infixl 6 _⊕_
  _⊕_ = W.addWeight weights
  z = W.zeroWeight weights
  zeroRight : ∀ a → a ⊕ z ≡ a
  zeroRight a = trans (comm a z) (zeroLeft a)

  exchange : ∀ a b c → a ⊕ (b ⊕ c) ≡ b ⊕ (a ⊕ c)
  exchange a b c = trans (sym (assoc a b c))
    (trans (cong (_⊕ c) (comm a b)) (assoc b a c))

  sumCong : ∀ {J : Set} (f g : J → Weight) xs →
    (∀ j → f j ≡ g j) → W.sumWeights weights f xs ≡ W.sumWeights weights g xs
  sumCong f g [] eq = refl
  sumCong f g (j ∷ js) eq =
    cong₂ _⊕_ (eq j) (sumCong f g js eq)

  sumMap : ∀ {J K : Set} (f : K → Weight) (g : J → K) xs →
    W.sumWeights weights f (map g xs) ≡ W.sumWeights weights (λ j → f (g j)) xs
  sumMap f g [] = refl
  sumMap f g (j ∷ js) = cong (f (g j) ⊕_) (sumMap f g js)

  sumFin : ∀ {n} → (Fin.Fin n → Weight) → Weight
  sumFin {n} f = W.sumWeights weights f (allFin n)

  front : ∀ {n} (f : Fin.Fin (suc n) → Weight) →
    sumFin f ≡ f Fin.zero ⊕ sumFin (λ j → f (Fin.suc j))
  front {n} f = cong (f Fin.zero ⊕_) (sumMap f Fin.suc (allFin n))

  rest : ∀ {n} → Fin.Fin n → (Fin.Fin n → Weight) → Weight
  rest {suc n} Fin.zero f = sumFin (λ j → f (Fin.suc j))
  rest {suc n} (Fin.suc i) f = f Fin.zero ⊕ rest i (λ j → f (Fin.suc j))

  split : ∀ {n} (i : Fin.Fin n) (f : Fin.Fin n → Weight) →
    sumFin f ≡ f i ⊕ rest i f
  split Fin.zero f = front f
  split (Fin.suc i) f =
    trans (front f)
      (trans (cong (f Fin.zero ⊕_) (split i (λ j → f (Fin.suc j))))
        (exchange (f Fin.zero) (f (Fin.suc i)) (rest i (λ j → f (Fin.suc j)))))

  restCong : ∀ {n} (i : Fin.Fin n) (f g : Fin.Fin n → Weight) →
    (∀ j → (j ≡ i → ⊥) → f j ≡ g j) → rest i f ≡ rest i g
  restCong {suc n} Fin.zero f g eq =
    sumCong _ _ (allFin n) (λ j → eq (Fin.suc j) (λ ()))
  restCong (Fin.suc i) f g eq =
    cong₂ _⊕_ (eq Fin.zero (λ ()))
      (restCong i (λ j → f (Fin.suc j)) (λ j → g (Fin.suc j))
        (λ j neq → eq (Fin.suc j) (λ { refl → neq refl })))

  sumAllZero : ∀ {J : Set} (xs : List J) (f : J → Weight) →
    (∀ j → f j ≡ z) → W.sumWeights weights f xs ≡ z
  sumAllZero [] f h = refl
  sumAllZero (j ∷ js) f h = trans
    (cong₂ _⊕_ (h j) (sumAllZero js f h)) (zeroLeft z)

  module Oracle {N} (qNZ : B369.NonZero Q) (nNZ : B369.NonZero N) (base : Nat) where
    State = V.VectorAmplitudeState Q N A
    step = V.vectorOracleState qNZ nNZ base A
    target = V.oracleTargetIndex qNZ nNZ base
    selected = V.computedResidue qNZ nNZ base

    tailAt : ∀ i → target i (Fin.suc (selected i)) ≡ Fin.zero
    tailAt i with FinP._≟_ (selected i) (selected i)
    ... | yes eq = refl
    ... | no neq = ⊥-elim (neq refl)

    tailAway : ∀ i j → (j ≡ selected i → ⊥) → target i (Fin.suc j) ≡ Fin.suc j
    tailAway i j apart with FinP._≟_ j (selected i)
    ... | yes eq = ⊥-elim (apart eq)
    ... | no neq = refl

    swap : ∀ i (f : Fin.Fin (suc N) → Weight) →
      sumFin (λ j → f (target i j)) ≡ sumFin f
    swap i f =
      let s = selected i
          g = λ j → f (target i (Fin.suc j))
          h = λ j → f (Fin.suc j)
      in trans (front (λ j → f (target i j)))
        (trans (cong (f (Fin.suc s) ⊕_) (split s g))
          (trans (cong (f (Fin.suc s) ⊕_)
            (cong₂ _⊕_ (cong f (tailAt i))
              (restCong s g h (λ j neq → cong f (tailAway i j neq)))))
            (trans (exchange (f (Fin.suc s)) (f Fin.zero) (rest s h))
              (trans (cong (f Fin.zero ⊕_) (sym (split s h)))
                (sym (front f))))))

    row : ∀ (state : State) i →
      W.exponentWeight weights (step state) i ≡ W.exponentWeight weights state i
    row (V.vectorAmplitudeState tag t) i =
      trans (sumCong _ _ (allFin (suc N)) (λ j →
        cong (W.normSquared weights) (V.vectorOracleTableLookup qNZ nNZ base A t i j)))
        (swap i (λ j → W.normSquared weights (V.tableLookup t i j)))

    total : ∀ (state : State) →
      W.totalVectorWeight weights (step state) ≡ W.totalVectorWeight weights state
    total state = sumCong _ _ (allFin Q) (row state)

    module Preparation
      (laws : B.FiniteSumAlgebra (M.ops A))
      (I : V.VectorCyclicPhaseInversionAuthority A)
      (forwardMass : ∀ (s : State) →
        W.totalVectorWeight weights (V.vectorForwardState A s) ≡
        W.totalVectorWeight weights s) where

      module Reach = NZ.Reachability A laws I qNZ nNZ base

      prefixMass : ∀ (s : State) →
        W.totalVectorWeight weights (Reach.final s) ≡ W.totalVectorWeight weights s
      prefixMass s = trans (forwardMass (step s)) (total s)

      uniformRow : ∀ tag i → W.exponentWeight weights (Reach.uniform tag) i ≡
        W.normSquared weights (P.normalisation A)
      uniformRow tag i =
        trans (sumCong _ _ (allFin (suc N)) (λ j →
          cong (W.normSquared weights) (V.lookupTabulateTable Reach.uniformEntry i j)))
          (trans (front (λ j → W.normSquared weights (Reach.uniformEntry i j)))
            (trans (cong (W.normSquared weights (P.normalisation A) ⊕_)
              (sumAllZero (allFin N) _ (λ _ → W.zeroCoefficientWeight weights)))
              (zeroRight (W.normSquared weights (P.normalisation A)))))

      uniformMass : ∀ tag → W.totalVectorWeight weights (Reach.uniform tag) ≡
        sumFin {Q} (λ _ → W.normSquared weights (P.normalisation A))
      uniformMass tag = sumCong _ _ (allFin Q) (uniformRow tag)

      module Normalized (D : Prob.FiniteBornDivisionAuthority weights)
        (L : Norm.FiniteBornNormalizationAlgebra D)
        (oneAdmissible : Prob.admissibleDenominatorWeight D (Norm.oneWeight L))
        (normUniform : sumFin {Q} (λ _ → W.normSquared weights (P.normalisation A))
          ≡ Norm.oneWeight L) where

        reachableMassOne : ∀ tag →
          W.totalVectorWeight weights (Reach.final (Reach.uniform tag)) ≡ Norm.oneWeight L
        reachableMassOne tag = trans (prefixMass (Reach.uniform tag))
          (trans (uniformMass tag) normUniform)

        reachablePositive : ∀ tag → Prob.PositiveTotalWeight D (Reach.final (Reach.uniform tag))
        reachablePositive tag = subst (Prob.admissibleDenominatorWeight D)
          (sym (reachableMassOne tag)) oneAdmissible

        reachableNormalized : ∀ tag →
          Norm.sumExponentProbabilities D (Reach.final (Reach.uniform tag))
            (reachablePositive tag) ≡ Norm.oneWeight L
        reachableNormalized tag = Norm.sumExponentProbabilitiesIsOne D L
          (Reach.final (Reach.uniform tag)) (reachablePositive tag)
