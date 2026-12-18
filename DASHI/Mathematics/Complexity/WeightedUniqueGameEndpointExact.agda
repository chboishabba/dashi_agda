module DASHI.Mathematics.Complexity.WeightedUniqueGameEndpointExact where

-- Reverse from threshold and optimum consumers, not from a new graph.
-- The same Fin-indexed incidence and signed integer weights are retained
-- under arbitrary alphabet permutation charts. No UGC gap theorem.
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Data.Empty using (⊥-elim)
open import Data.Product using (Σ; _,_)
open import Data.Integer using (ℤ; +_; _+_; _≤_)
import Data.Integer.Base as Z
import Data.Fin.Base as F
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; sym; trans; subst)
import DASHI.Mathematics.Complexity.FiniteUniqueGamesSATExact as U
import DASHI.Mathematics.Complexity.Karp21FiniteWeightedMaxCutVerifierExact as C
import DASHI.Mathematics.Complexity.WeightedUniqueGameKarpWeldExact as B

record Constraint (A : Set) (n : Nat) : Set where
  constructor constraint
  field incidence : C.SignedUndirectedEdge n
        permutation : U.Permutation A
open Constraint

module Endpoint {A : Set} (_≟_ : (a b : A) → Dec (a ≡ b)) where
  Labeling : Nat → Set
  Labeling n = F.Fin n → A

  Chart : Nat → Set
  Chart n = F.Fin n → U.Permutation A

  reward : ℤ → (a b : A) → ℤ
  reward w a b with a ≟ b
  ... | yes p = w
  ... | no p = + 0

  value : ∀ {n} → Constraint A n → Labeling n → ℤ
  value (constraint e p) a =
    reward (C.weight e) (U.Permutation.forward p (a (C.first e))) (a (C.second e))

  score : ∀ {n} → List (Constraint A n) → Labeling n → ℤ
  score [] a = + 0
  score (e ∷ es) a = value e a + score es a

  transportLabeling : ∀ {n} → Chart n → Labeling n → Labeling n
  transportLabeling g a i = U.Permutation.forward (g i) (a i)

  recoverLabeling : ∀ {n} → Chart n → Labeling n → Labeling n
  recoverLabeling g a i = U.Permutation.backward (g i) (a i)

  recovered : ∀ {n} (g : Chart n) a i → recoverLabeling g (transportLabeling g a) i ≡ a i
  recovered g a i = U.Permutation.leftInverse (g i) (a i)

  transported : ∀ {n} (g : Chart n) a i → transportLabeling g (recoverLabeling g a) i ≡ a i
  transported g a i = U.Permutation.rightInverse (g i) (a i)

  transportEdge : ∀ {n} → Chart n → Constraint A n → Constraint A n
  transportEdge g (constraint e p) =
    constraint e (U.transportPermutation (g (C.first e)) (g (C.second e)) p)

  transportGraph : ∀ {n} → Chart n → List (Constraint A n) → List (Constraint A n)
  transportGraph g [] = []
  transportGraph g (e ∷ es) = transportEdge g e ∷ transportGraph g es

  rewardTransport : ∀ w gu gv p u v →
    reward w (U.transportLabel gu gv p (U.Permutation.forward gu u))
      (U.Permutation.forward gv v) ≡ reward w (U.Permutation.forward p u) v
  rewardTransport w gu gv p u v
    with U.transportLabel gu gv p (U.Permutation.forward gu u) ≟ U.Permutation.forward gv v
       | U.Permutation.forward p u ≟ v
  ... | yes a | yes b = refl
  ... | yes a | no b = ⊥-elim (b (U.transportBackward gu gv p u v a))
  ... | no a | yes b = ⊥-elim (a (U.transportForward gu gv p u v b))
  ... | no a | no b = refl

  edgePreserved : ∀ {n} (g : Chart n) a e →
    value (transportEdge g e) (transportLabeling g a) ≡ value e a
  edgePreserved g a (constraint e p) =
    rewardTransport (C.weight e) (g (C.first e)) (g (C.second e))
      p (a (C.first e)) (a (C.second e))

  scorePreserved : ∀ {n} (g : Chart n) a es →
    score (transportGraph g es) (transportLabeling g a) ≡ score es a
  scorePreserved g a [] = refl
  scorePreserved g a (e ∷ es) =
    cong₂ _+_ (edgePreserved g a e) (scorePreserved g a es)

  scoreExt : ∀ {n} (es : List (Constraint A n)) (a b : Labeling n) →
    (∀ i → a i ≡ b i) → score es a ≡ score es b
  scoreExt [] a b eq = refl
  scoreExt (constraint e p ∷ es) a b eq =
    cong₂ _+_
      (cong₂ (reward (C.weight e))
        (cong (U.Permutation.forward p) (eq (C.first e))) (eq (C.second e)))
      (scoreExt es a b eq)

  scoreRecovered : ∀ {n} (g : Chart n) a es →
    score es (recoverLabeling g a) ≡ score (transportGraph g es) a
  scoreRecovered g a es =
    trans (sym (scorePreserved g (recoverLabeling g a) es))
      (scoreExt (transportGraph g es) (transportLabeling g (recoverLabeling g a)) a
        (transported g a))

  -- Every threshold witness transports in both directions, without
  -- presupposing a nonnegative threshold or an optimum producer.
  Threshold : ∀ {n} → List (Constraint A n) → ℤ → Set
  Threshold {n} es t = Σ (Labeling n) (λ a → t ≤ score es a)

  thresholdForward : ∀ {n} (g : Chart n) es t →
    Threshold es t → Threshold (transportGraph g es) t
  thresholdForward g es t (a , p) = transportLabeling g a ,
    subst (t ≤_) (sym (scorePreserved g a es)) p

  thresholdBackward : ∀ {n} (g : Chart n) es t →
    Threshold (transportGraph g es) t → Threshold es t
  thresholdBackward g es t (a , p) = recoverLabeling g a ,
    subst (t ≤_) (sym (scoreRecovered g a es)) p

  IsMaximum : ∀ {n} → List (Constraint A n) → Labeling n → Set
  IsMaximum es a = ∀ b → score es b ≤ score es a

  maximumForward : ∀ {n} (g : Chart n) es a →
    IsMaximum es a → IsMaximum (transportGraph g es) (transportLabeling g a)
  maximumForward g es a maximal b =
    subst (score (transportGraph g es) b ≤_) (sym (scorePreserved g a es))
      (subst (_≤ score es a) (scoreRecovered g b es) (maximal (recoverLabeling g b)))

  maximumBackward : ∀ {n} (g : Chart n) es a →
    IsMaximum (transportGraph g es) a → IsMaximum es (recoverLabeling g a)
  maximumBackward g es a maximal b =
    subst (score es b ≤_) (sym (scoreRecovered g a es))
      (subst (_≤ score (transportGraph g es) a) (scorePreserved g b es)
        (maximal (transportLabeling g b)))

-- Existing binary cut adapter: threshold consumer with the offset
-- retained, avoiding the original WeightedCutGraph positivity guard.
open import Data.List.Base using (map)
import Data.Vec.Base as V

binaryThresholdExact : ∀ {n} (es : List (B.Constraint n)) (a : V.Vec Bool n) t →
  Z._≤ᵇ_ t (B.score es a) ≡
    Z._≤ᵇ_ t (B.totalOffset es + C.edgeListCutValue (map B.compile es) a)
binaryThresholdExact es a t = cong (Z._≤ᵇ_ t) (B.scoreWeld es a)
