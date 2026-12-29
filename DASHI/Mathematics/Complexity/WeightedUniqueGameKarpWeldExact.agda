module DASHI.Mathematics.Complexity.WeightedUniqueGameKarpWeldExact where

-- Khot (2002), Karp (1972); binary signed constraint score on the
-- original Karp Fin-indexed edge list. Equality constraints contribute
-- a constant offset and a negated cut weight, not a new graph carrier.
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Relation.Binary.PropositionalEquality using (sym)
open import Data.Integer using (ℤ; +_; _+_; -_)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.Product using (_×_; _,_)
import Data.Vec.Base as V
import Data.Integer.Tactic.RingSolver as Ring
import DASHI.Mathematics.Complexity.Karp21FiniteWeightedMaxCutVerifierExact as Cut
import DASHI.Mathematics.Complexity.FiniteUniqueGamesSATExact as U

Constraint : Nat → Set
Constraint n = Bool × Cut.SignedUndirectedEdge n

compile : ∀ {n} → Constraint n → Cut.SignedUndirectedEdge n
compile (true , e) = e
compile (false , e) =
  Cut.edge (Cut.first e) (Cut.second e) (Cut.offDiagonal e) (- Cut.weight e)

offset : ∀ {n} → Constraint n → ℤ
offset (true , e) = + 0
offset (false , e) = Cut.weight e

reward : ℤ → Bool → ℤ
reward w true = w
reward w false = + 0

value : ∀ {n} → Constraint n → V.Vec Bool n → ℤ
value (s , e) labels = reward (Cut.weight e)
  (U.satisfied s (V.lookup labels (Cut.first e)) (V.lookup labels (Cut.second e)))

zeroPlus : ∀ w → (+ 0) + w ≡ w
zeroPlus = Ring.solve-∀
plusZero : ∀ w → w + (+ 0) ≡ w
plusZero = Ring.solve-∀
cancel : ∀ w → w + (- w) ≡ + 0
cancel = Ring.solve-∀

edgeWeld : ∀ {n} (c : Constraint n) labels →
  value c labels ≡ offset c + Cut.edgeContribution (compile c) labels
edgeWeld (true , e) labels with V.lookup labels (Cut.first e) | V.lookup labels (Cut.second e)
... | true | true = refl
... | true | false = sym (zeroPlus (Cut.weight e))
... | false | true = sym (zeroPlus (Cut.weight e))
... | false | false = refl
edgeWeld (false , e) labels with V.lookup labels (Cut.first e) | V.lookup labels (Cut.second e)
... | true | true = sym (plusZero (Cut.weight e))
... | true | false = sym (cancel (Cut.weight e))
... | false | true = sym (cancel (Cut.weight e))
... | false | false = sym (plusZero (Cut.weight e))

score : ∀ {n} → List (Constraint n) → V.Vec Bool n → ℤ
score [] labels = + 0
score (c ∷ cs) labels = value c labels + score cs labels

totalOffset : ∀ {n} → List (Constraint n) → ℤ
totalOffset [] = + 0
totalOffset (c ∷ cs) = offset c + totalOffset cs

shuffle : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
shuffle = Ring.solve-∀

scoreWeld : ∀ {n} (cs : List (Constraint n)) labels →
  score cs labels ≡ totalOffset cs + Cut.edgeListCutValue (map compile cs) labels
scoreWeld [] labels = refl
scoreWeld (c ∷ cs) labels
  rewrite edgeWeld c labels | scoreWeld cs labels =
  shuffle (offset c) (Cut.edgeContribution (compile c) labels)
    (totalOffset cs) (Cut.edgeListCutValue (map compile cs) labels)
