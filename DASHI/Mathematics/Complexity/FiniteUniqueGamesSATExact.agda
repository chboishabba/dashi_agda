{-# OPTIONS --safe #-}
module DASHI.Mathematics.Complexity.FiniteUniqueGamesSATExact where

-- Khot (2002), On the power of unique 2-prover 1-round games.
-- Impagliazzo and Paturi (2001), On the complexity of k-SAT.
-- Exact finite algebra, not an asymptotic ETH or UGC theorem.
-- Reuse the existing Cook-Levin formula evaluator and assignment carrier.

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_)
open import Data.Vec using (Vec; []; _∷_)
open import Data.Product using (Σ; _,_; _×_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
import DASHI.Mathematics.Complexity.CookLevinCircuitGCTBoundary as CL
import DASHI.Mathematics.Complexity.Karp21CookFiniteOccurrenceWitnessExact as Occ

-- Binary unique constraints: identity or transposition of the label fibre.
xor : Bool → Bool → Bool
xor false b = b
xor true b = CL.notBool b

equal : Bool → Bool → Bool
equal false false = true
equal false true = false
equal true false = false
equal true true = true

-- Local independent gauge changes at both endpoints transport the edge
-- sign as g_u xor s xor g_v. Both assignments and edge are transported.
gauge : Bool → Bool → Bool → Bool
gauge gu s gv = xor gu (xor s gv)

satisfied : Bool → Bool → Bool → Bool
satisfied s u v = equal (xor s u) v

gaugeInvariant : ∀ gu gv s u v →
  satisfied (gauge gu s gv) (xor gu u) (xor gv v) ≡ satisfied s u v
gaugeInvariant false false false false false = refl
gaugeInvariant false false false false true = refl
gaugeInvariant false false false true false = refl
gaugeInvariant false false false true true = refl
gaugeInvariant false false true false false = refl
gaugeInvariant false false true false true = refl
gaugeInvariant false false true true false = refl
gaugeInvariant false false true true true = refl
gaugeInvariant false true false false false = refl
gaugeInvariant false true false false true = refl
gaugeInvariant false true false true false = refl
gaugeInvariant false true false true true = refl
gaugeInvariant false true true false false = refl
gaugeInvariant false true true false true = refl
gaugeInvariant false true true true false = refl
gaugeInvariant false true true true true = refl
gaugeInvariant true false false false false = refl
gaugeInvariant true false false false true = refl
gaugeInvariant true false false true false = refl
gaugeInvariant true false false true true = refl
gaugeInvariant true false true false false = refl
gaugeInvariant true false true false true = refl
gaugeInvariant true false true true false = refl
gaugeInvariant true false true true true = refl
gaugeInvariant true true false false false = refl
gaugeInvariant true true false false true = refl
gaugeInvariant true true false true false = refl
gaugeInvariant true true false true true = refl
gaugeInvariant true true true false false = refl
gaugeInvariant true true true false true = refl
gaugeInvariant true true true true false = refl
gaugeInvariant true true true true true = refl

cutEdge : Bool → Bool → Bool
cutEdge = xor

swapConstraintIsCut : ∀ u v → satisfied true u v ≡ cutEdge u v
swapConstraintIsCut false false = refl
swapConstraintIsCut false true = refl
swapConstraintIsCut true false = refl
swapConstraintIsCut true true = refl

record Edge : Set where
  constructor edge
  field left right : Nat
        sign : Bool

open Edge

weight : Bool → Nat
weight false = zero
weight true = suc zero

score : CL.Assignment → List Edge → Nat
score a [] = zero
score a (e ∷ es) = weight (satisfied (sign e) (a (left e)) (a (right e))) + score a es

transportAssignment : CL.Assignment → CL.Assignment → CL.Assignment
transportAssignment g a i = xor (g i) (a i)

transportEdges : CL.Assignment → List Edge → List Edge
transportEdges g [] = []
transportEdges g (edge u v s ∷ es) =
  edge u v (gauge (g u) s (g v)) ∷ transportEdges g es

scoreGaugeInvariant : ∀ g a es →
  score (transportAssignment g a) (transportEdges g es) ≡ score a es
scoreGaugeInvariant g a [] = refl
scoreGaugeInvariant g a (edge u v s ∷ es)
  rewrite gaugeInvariant (g u) (g v) s (a u) (a v)
        | scoreGaugeInvariant g a es = refl

-- Exhaustive Boolean search on exactly n bits: both directions are
-- proved for arbitrary predicates, and specialised to the existing SAT IR.
search : (n : Nat) → (Vec Bool n → Bool) → Bool
search zero f = f []
search (suc n) f =
  CL.orBool (search n (λ xs → f (false ∷ xs)))
            (search n (λ xs → f (true ∷ xs)))

orLeft : ∀ a b → a ≡ true → CL.orBool a b ≡ true
orLeft true b refl = refl

orRight : ∀ a b → b ≡ true → CL.orBool a b ≡ true
orRight false true refl = refl
orRight true true refl = refl

orSound : ∀ a b → CL.orBool a b ≡ true → (a ≡ true) ⊎ (b ≡ true)
orSound true b p = inj₁ refl
orSound false b p = inj₂ p

complete : ∀ n (f : Vec Bool n → Bool) (xs : Vec Bool n) →
  f xs ≡ true → search n f ≡ true
complete zero f [] p = p
complete (suc n) f (false ∷ xs) p =
  orLeft _ _ (complete n (λ ys → f (false ∷ ys)) xs p)
complete (suc n) f (true ∷ xs) p =
  orRight _ _ (complete n (λ ys → f (true ∷ ys)) xs p)

prependWitness : ∀ {n} (b : Bool) (f : Vec Bool (suc n) → Bool) →
  Σ (Vec Bool n) (λ xs → f (b ∷ xs) ≡ true) →
  Σ (Vec Bool (suc n)) (λ xs → f xs ≡ true)
prependWitness b f (xs , r) = (b ∷ xs) , r

sound : ∀ n (f : Vec Bool n → Bool) →
  search n f ≡ true → Σ (Vec Bool n) (λ xs → f xs ≡ true)
sound zero f p = [] , p
sound (suc n) f p with orSound (search n (λ xs → f (false ∷ xs)))
                                (search n (λ xs → f (true ∷ xs))) p
... | inj₁ q = prependWitness false f (sound n (λ xs → f (false ∷ xs)) q)
... | inj₂ q = prependWitness true f (sound n (λ xs → f (true ∷ xs)) q)

assignment : ∀ {n} → Vec Bool n → CL.Assignment
assignment [] i = false
assignment (b ∷ bs) zero = b
assignment (b ∷ bs) (suc i) = assignment bs i

boundedSAT : Nat → CL.BooleanFormula → Bool
boundedSAT n f = search n (λ xs → CL.evaluate f (assignment xs))

boundedSATSound : ∀ n f → boundedSAT n f ≡ true → CL.Satisfiable f
boundedSATSound n f p with sound n (λ xs → CL.evaluate f (assignment xs)) p
... | xs , q = CL.satisfyingAssignment (assignment xs) q

boundedSATComplete : ∀ n f (xs : Vec Bool n) →
  CL.evaluate f (assignment xs) ≡ true → boundedSAT n f ≡ true
boundedSATComplete n f = complete n (λ xs → CL.evaluate f (assignment xs))

-- Number of leaves in the full search tree, not a lower bound on SAT.
fullLeaves : Nat → Nat
fullLeaves zero = suc zero
fullLeaves (suc n) = fullLeaves n + fullLeaves n

eightLeaves : fullLeaves 3 ≡ 8
eightLeaves = refl


-- General alphabet: a unique edge is an actual permutation, not only a
-- binary sign. The two endpoint charts can differ. Satisfaction transports
-- in both directions without any assumption about the alphabet size.
record Permutation (A : Set) : Set where
  constructor perm
  field
    forward backward : A → A
    leftInverse : ∀ x → backward (forward x) ≡ x
    rightInverse : ∀ x → forward (backward x) ≡ x

open Permutation
open import Relation.Binary.PropositionalEquality using (cong; trans; sym)

transportLabel : ∀ {A} → Permutation A → Permutation A →
  Permutation A → A → A
transportLabel gu gv edgePerm x =
  forward gv (forward edgePerm (backward gu x))

transportForward : ∀ {A} (gu gv e : Permutation A) (u v : A) →
  forward e u ≡ v →
  transportLabel gu gv e (forward gu u) ≡ forward gv v
transportForward gu gv e u v p
  rewrite leftInverse gu u = cong (forward gv) p

transportBackward : ∀ {A} (gu gv e : Permutation A) (u v : A) →
  transportLabel gu gv e (forward gu u) ≡ forward gv v →
  forward e u ≡ v
transportBackward gu gv e u v p
  rewrite leftInverse gu u =
    trans (sym (leftInverse gv (forward e u)))
      (trans (cong (backward gv) p) (leftInverse gv v))

transportPermutation : ∀ {A} → Permutation A → Permutation A →
  Permutation A → Permutation A
transportPermutation gu gv e = perm
  (transportLabel gu gv e)
  (transportLabel gv gu (perm (backward e) (forward e)
    (rightInverse e) (leftInverse e)))
  (λ x → leftLaw x)
  (λ x → rightLaw x)
  where
  leftLaw : ∀ x →
    forward gu (backward e (backward gv (forward gv
      (forward e (backward gu x))))) ≡ x
  leftLaw x rewrite leftInverse gv (forward e (backward gu x))
                  | leftInverse e (backward gu x)
                  = rightInverse gu x
  rightLaw : ∀ x →
    forward gv (forward e (backward gu (forward gu
      (backward e (backward gv x))))) ≡ x
  rightLaw x rewrite leftInverse gu (backward e (backward gv x))
                   | rightInverse e (backward gv x)
                   = rightInverse gv x


-- Actual Cook formula search: reuse the compact occurrence observation
-- owner rather than enumerate every Nat address up to the largest index.
-- Repeated indices reconstruct one assignment via existing first-label
-- semantics. Occurrence count is an upper bound, not distinct-variable ETH.
Observations : Set
Observations = List (Nat × Bool)

searchOccurrences : List Nat → (Observations → Bool) → Bool
searchOccurrences [] f = f []
searchOccurrences (i ∷ is) f =
  CL.orBool (searchOccurrences is (λ xs → f ((i , false) ∷ xs)))
            (searchOccurrences is (λ xs → f ((i , true) ∷ xs)))

projectedComplete : ∀ is (f : Observations → Bool) (a : CL.Assignment) →
  f (Occ.projectObservations is a) ≡ true →
  searchOccurrences is f ≡ true
projectedComplete [] f a p = p
projectedComplete (i ∷ is) f a p with a i
... | false = orLeft _ _
  (projectedComplete is (λ xs → f ((i , false) ∷ xs)) a p)
... | true = orRight _ _
  (projectedComplete is (λ xs → f ((i , true) ∷ xs)) a p)

prependObservation : ∀ i b (f : Observations → Bool) →
  Σ Observations (λ xs → f ((i , b) ∷ xs) ≡ true) →
  Σ Observations (λ xs → f xs ≡ true)
prependObservation i b f (xs , p) = ((i , b) ∷ xs) , p

occurrenceSound : ∀ is (f : Observations → Bool) →
  searchOccurrences is f ≡ true →
  Σ Observations (λ xs → f xs ≡ true)
occurrenceSound [] f p = [] , p
occurrenceSound (i ∷ is) f p with
  orSound (searchOccurrences is (λ xs → f ((i , false) ∷ xs)))
          (searchOccurrences is (λ xs → f ((i , true) ∷ xs))) p
... | inj₁ q = prependObservation i false f
  (occurrenceSound is (λ xs → f ((i , false) ∷ xs)) q)
... | inj₂ q = prependObservation i true f
  (occurrenceSound is (λ xs → f ((i , true) ∷ xs)) q)

sparseSAT : CL.BooleanFormula → Bool
sparseSAT f = searchOccurrences (Occ.formulaVariables f)
  (λ xs → CL.evaluate f (Occ.recoverAssignment xs))

sparseSATSound : ∀ f → sparseSAT f ≡ true → CL.Satisfiable f
sparseSATSound f p with occurrenceSound (Occ.formulaVariables f)
  (λ xs → CL.evaluate f (Occ.recoverAssignment xs)) p
... | xs , q = CL.satisfyingAssignment (Occ.recoverAssignment xs) q

sparseSATComplete : ∀ f → CL.Satisfiable f → sparseSAT f ≡ true
sparseSATComplete f (CL.satisfyingAssignment a p) =
  projectedComplete (Occ.formulaVariables f)
    (λ xs → CL.evaluate f (Occ.recoverAssignment xs)) a
    (trans (Occ.reconstructedEvaluationEqualsOriginal f a) p)
