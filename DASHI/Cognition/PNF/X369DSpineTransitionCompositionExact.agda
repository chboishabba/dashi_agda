module DASHI.Cognition.PNF.X369DSpineTransitionCompositionExact where

-- Zhang, Chen, Sun, Gu, Qiao, Sun, Jiang, arXiv:2609.36173v2.
-- Source: frozen last-write conditional score table, section 4.3.
-- The following finite-map composition is a DASHI extension, not the
-- source paper's scan algorithm. Prior art: ordered function composition
-- and parallel prefix scan (Blelloch). Paper9 canonical ordered subtree
-- and fused-trace donor. Original Leech-LILA: Anatolii Kornienko.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Relation.Binary.PropositionalEquality using (cong)
import DASHI.Cognition.PNF.X369AdjacentDraftCommitExact as Verify

-- Candidate indices are represented in a common finite index carrier
-- with the same K at every site. The token decoding chart is site-local.
-- The map is obtained AFTER scoring and deterministic tie selection.
_▷_ : ∀ {A : Set} → (A → A) → (A → A) → A → A
(f ▷ g) x = g (f x)

assoc : ∀ {A : Set} (f g h : A → A) (x : A) →
  ((f ▷ g) ▷ h) x ≡ (f ▷ (g ▷ h)) x
assoc f g h x = refl

run : ∀ {A : Set} → List (A → A) → A → A
run [] x = x
run (f ∷ fs) x = run fs (f x)

collapsePair : ∀ {A : Set} (f g : A → A) (fs : List (A → A)) (x : A) →
  run (f ∷ g ∷ fs) x ≡ run ((f ▷ g) ∷ fs) x
collapsePair f g fs x = refl

_++_ : ∀ {A : Set} → List A → List A → List A
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

splitRun : ∀ {A : Set} (fs gs : List (A → A)) (x : A) →
  run (fs ++ gs) x ≡ run gs (run fs x)
splitRun [] gs x = refl
splitRun (f ∷ fs) gs x = splitRun fs gs (f x)

-- Endpoint-only tree contraction; every leaf is the original cache row
-- choice. No reordering, nonlinear target compression or score bound.
data Tree (A : Set) : Set where
  leaf : (A → A) → Tree A
  join : Tree A → Tree A → Tree A

flatten : ∀ {A : Set} → Tree A → List (A → A)
flatten (leaf f) = f ∷ []
flatten (join l r) = flatten l ++ flatten r

eval : ∀ {A : Set} → Tree A → A → A
eval (leaf f) x = f x
eval (join l r) x = eval r (eval l x)

open import Relation.Binary.PropositionalEquality using (sym; trans)

treeCorrect : ∀ {A : Set} (t : Tree A) (x : A) →
  eval t x ≡ run (flatten t) x
treeCorrect (leaf f) x = refl
treeCorrect (join l r) x =
  trans (treeCorrect r (eval l x))
    (trans (cong (run (flatten r)) (treeCorrect l x))
      (sym (splitRun (flatten l) (flatten r) x)))

-- A selected draft remains provisional; Verify.Commit.sound is the
-- existing independent target-prefix acceptance gate.
