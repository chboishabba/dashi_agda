module DASHI.Mathematics.Complexity.PNPTerminalRectanglePinExact where

-- Product-domain soundness at a scheduled local tape update.
-- The concrete head/cursor equations are part of the certified local step.
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Empty using (⊥)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Relation.Nullary using (Dec; yes; no; ¬_)
import Data.Fin.Base as Fin
import DASHI.Mathematics.Complexity.BooleanFormulaSATSelfReductionExact as SAT

record Frame (Q H V : Set) : Set₁ where
  field
    stateOK : Q → Set
    cellOK : H → V → Set
open Frame

Config : Set → Set → Set → Set
Config Q H V = Q × (H → V)

Admits : ∀ {Q H V} → Frame Q H V → Config Q H V → Set
Admits A (q , mem) = stateOK A q × (∀ j → cellOK A j (mem j))

update : ∀ {H V : Set} → ((a b : H) → Dec (a ≡ b)) →
  (H → V) → H → V → H → V
update dec mem h v j with dec j h
... | yes refl = v
... | no _ = mem j

advance : ∀ {Q H V X : Set} → ((a b : H) → Dec (a ≡ b)) →
  (Q → V → X → Q × V) → H → X → Config Q H V → Config Q H V
advance dec local h x (q , mem) =
  let z = local q (mem h) x
  in proj₁ z , update dec mem h (proj₂ z)

localSound : ∀ {Q H V X : Set}
  (dec : (a b : H) → Dec (a ≡ b))
  (local : Q → V → X → Q × V)
  (h : H) (x : X) (A B : Frame Q H V) (q : Q) (mem : H → V) →
  (∀ s v → stateOK A s → cellOK A h v →
    stateOK B (proj₁ (local s v x)) × cellOK B h (proj₂ (local s v x))) →
  (∀ j v → ¬ (j ≡ h) → cellOK A j v → cellOK B j v) →
  Admits A (q , mem) → Admits B (advance dec local h x (q , mem))
localSound dec local h x A B q mem on off (hq , hm) =
  proj₁ (on q (mem h) hq (hm h)) , cells
  where
  cells : ∀ j → cellOK B j (update dec mem h (proj₂ (local q (mem h) x)) j)
  cells j with dec j h
  ... | yes refl = proj₂ (on q (mem h) hq (hm h))
  ... | no ne = off j (mem j) ne (hm j)

-- Original source is never replaced by a normalized pin order.
Pin : Nat → Set
Pin n = Fin.Fin n × Bool

pinFormula : ∀ {n} → Pin n → SAT.BooleanFormula n
pinFormula (i , true) = SAT.formulaVar i
pinFormula (i , false) = SAT.negate (SAT.formulaVar i)

appendPins : ∀ {n} → SAT.BooleanFormula n → List (Pin n) → SAT.BooleanFormula n
appendPins f [] = f
appendPins f (p ∷ ps) = appendPins (SAT.conjunction f (pinFormula p)) ps

andLeft : (a b : Bool) → SAT.andBool a b ≡ true → a ≡ true
andLeft true b h = refl
andLeft false b ()

forgetPins : ∀ {n} (f : SAT.BooleanFormula n) (ps : List (Pin n))
  (x : SAT.Assignment n) →
  SAT.evaluate (appendPins f ps) x ≡ true → SAT.evaluate f x ≡ true
forgetPins f [] x h = h
forgetPins f (p ∷ ps) x h =
  andLeft (SAT.evaluate f x) (SAT.evaluate (pinFormula p) x)
    (forgetPins (SAT.conjunction f (pinFormula p)) ps x h)
