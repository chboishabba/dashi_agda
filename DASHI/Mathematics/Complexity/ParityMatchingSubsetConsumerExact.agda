module DASHI.Mathematics.Complexity.ParityMatchingSubsetConsumerExact where

-- Reverse from BOTH original consumers: lookup of the cached pair must
-- equal matching on the same row suffix and ordered remaining columns.
-- The subset key is proof-relevant keep/drop on the original column list;
-- no comparison of hashes, no missing-key fallback, no parity erasure.
open import Agda.Builtin.Bool using (Bool; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Data.Rational using (ℚ; 0ℚ)
open import Data.Product using (_,_ )
open import Relation.Binary.PropositionalEquality using (cong; cong₂; trans)
import DASHI.Physics.YangMills.BalabanClayGate4PeriodicTreeGaugeCanonicalFreeBasisExact as F
import DASHI.Physics.YangMills.BalabanClayGate4FiniteCoordinateMatrixEquivalenceExact as M
import DASHI.Mathematics.Complexity.ParityMatchingCoordinateExact as P

data Subset {A : Set} : List A → Set where
  empty : Subset []
  drop keep : ∀ {x xs} → Subset xs → Subset (x ∷ xs)

columns : ∀ {A} {xs : List A} → Subset xs → List A
columns empty = []
columns (drop p) = columns p
columns (keep {x = x} p) = x ∷ columns p

full : ∀ {A} (xs : List A) → Subset xs
full [] = empty
full (x ∷ xs) = keep (full xs)

fullColumns : ∀ {A} (xs : List A) → columns (full xs) ≡ xs
fullColumns [] = refl
fullColumns (x ∷ xs) rewrite fullColumns xs = refl

record Step {A : Set} (xs : List A) : Set where
  constructor step
  field chosen : A
        odd : Bool
        child : Subset xs
open Step

mapL : ∀ {A B : Set} → (A → B) → List A → List B
mapL f [] = []
mapL f (x ∷ xs) = f x ∷ mapL f xs

dropStep : ∀ {A} {xs : List A} x → Step xs → Step (x ∷ xs)
dropStep x (step c p s) = step c p (drop s)

keepStep : ∀ {A} {xs : List A} x → Step xs → Step (x ∷ xs)
keepStep x (step c p s) = step c (P.flip p) (keep s)

steps : ∀ {A} {xs : List A} → Subset xs → List (Step xs)
steps empty = []
steps (drop {x = x} s) = mapL (dropStep x) (steps s)
steps (keep {x = x} s) =
  step x false (drop s) ∷ mapL (keepStep x) (steps s)

asChoice : ∀ {A} {xs : List A} → Step xs → P.Choice A
asChoice (step c p s) = P.pick c p (columns s)

dropChoices : ∀ {A} {xs : List A} x (ss : List (Step xs)) →
  mapL asChoice (mapL (dropStep x) ss) ≡ mapL asChoice ss
dropChoices x [] = refl
dropChoices x (step c p s ∷ ss) rewrite dropChoices x ss = refl

keepChoices : ∀ {A} {xs : List A} x (ss : List (Step xs)) →
  mapL asChoice (mapL (keepStep x) ss) ≡ P.mapChoices x (mapL asChoice ss)
keepChoices x [] = refl
keepChoices x (step c p s ∷ ss) rewrite keepChoices x ss = refl

stepsExact : ∀ {A} {xs : List A} (s : Subset xs) →
  mapL asChoice (steps s) ≡ P.choices (columns s)
stepsExact empty = refl
stepsExact (drop {x = x} s) =
  trans (dropChoices x (steps s)) (stepsExact s)
stepsExact (keep {x = x} s)
  rewrite keepChoices x (steps s) | stepsExact s = refl

-- Materialized binary table. The first branch excludes the current
-- column, the second includes it. Every key has a unique lookup path.
data Table {A : Set} : List A → Set where
  leaf : P.Mass → Table []
  fork : ∀ {x xs} → Table xs → Table xs → Table (x ∷ xs)

tabulate : ∀ {A} (xs : List A) → (Subset xs → P.Mass) → Table xs
tabulate [] f = leaf (f empty)
tabulate (x ∷ xs) f =
  fork (tabulate xs (λ p → f (drop p))) (tabulate xs (λ p → f (keep p)))

lookup : ∀ {A} {xs : List A} → Table xs → Subset xs → P.Mass
lookup (leaf m) empty = m
lookup (fork l r) (drop s) = lookup l s
lookup (fork l r) (keep s) = lookup r s

lookupTabulate : ∀ {A} (xs : List A) f (p : Subset xs) →
  lookup (tabulate xs f) p ≡ f p
lookupTabulate [] f empty = refl
lookupTabulate (x ∷ xs) f (drop p) = lookupTabulate xs (λ s → f (drop s)) p
lookupTabulate (x ∷ xs) f (keep p) = lookupTabulate xs (λ s → f (keep s)) p

foldSteps : ∀ {A} {xs : List A} → (Step xs → P.Mass) → List (Step xs) → P.Mass
foldSteps f [] = (0ℚ , 0ℚ)
foldSteps f (s ∷ ss) = P.plus (f s) (foldSteps f ss)

foldExact : ∀ {A} {xs : List A} (f : Step xs → P.Mass)
  (g : P.Choice A → P.Mass) ss →
  (∀ s → f s ≡ g (asChoice s)) →
  foldSteps f ss ≡ P.foldChoices g (mapL asChoice ss)
foldExact f g [] eq = refl
foldExact f g (s ∷ ss) eq = cong₂ P.plus (eq s) (foldExact f g ss eq)

-- Build the suffix table ONCE, and use it for every next-state lookup.
rowTable : ∀ {n rows} (a : F.Vec (F.Vec ℚ n) rows) (xs : List (F.Fin n)) → Table xs
rowTable F.vnil xs = tabulate xs (λ p → P.matching F.vnil (columns p))
rowTable (r F.v∷ rs) xs =
  let previous = rowTable rs xs
  in tabulate xs (λ p → foldSteps
      (λ s → P.scale (F.lookupVec r (chosen s)) (odd s) (lookup previous (child s)))
      (steps p))

rowCorrect : ∀ {n rows} (a : F.Vec (F.Vec ℚ n) rows) xs (p : Subset xs) →
  lookup (rowTable a xs) p ≡ P.matching a (columns p)
rowCorrect F.vnil xs p = lookupTabulate xs (λ q → P.matching F.vnil (columns q)) p
rowCorrect (r F.v∷ rs) xs p =
  trans (lookupTabulate xs _ p)
    (trans
      (foldExact _ _ (steps p) (λ s →
        cong (P.scale (F.lookupVec r (chosen s)) (odd s))
          (rowCorrect rs xs (child s))))
      (cong (P.foldChoices
        (λ c → P.scale (F.lookupVec r (P.Choice.chosen c)) (P.Choice.oddPosition c)
          (P.matching rs (P.Choice.rest c)))) (stepsExact p)))

cachedChannels : ∀ {n} → M.FiniteMatrix ℚ n → P.Mass
cachedChannels {n} a = lookup (rowTable a (F.allFin n)) (full (F.allFin n))

channelsCorrect : ∀ {n} (a : M.FiniteMatrix ℚ n) → cachedChannels a ≡ P.channels a
channelsCorrect {n} a =
  trans (rowCorrect a (F.allFin n) (full (F.allFin n)))
    (cong (P.matching a) (fullColumns (F.allFin n)))

permanentCorrect : ∀ {n} (a : M.FiniteMatrix ℚ n) →
  P.unsigned (cachedChannels a) ≡ P.permanent a
permanentCorrect a = cong P.unsigned (channelsCorrect a)

determinantCorrect : ∀ {n} (a : M.FiniteMatrix ℚ n) →
  P.signed (cachedChannels a) ≡ P.determinant a
determinantCorrect a = cong P.signed (channelsCorrect a)
