module DASHI.Mathematics.Complexity.PNPMCSPPrefixPatchExact where

-- Reuse the original concrete DAG for the positive three-bit needle.
-- The executable B2 basis has free constants and all binary gates;
-- the older concrete DAG has AND/OR/NOT and paid constants. Do not
-- identify their exact gate budgets for arbitrary signed needles.

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Data.Vec.Base as V using (Vec)
open import Data.Fin.Base using () renaming (zero to fzero; suc to fsuc)
open import Data.Product using (_×_; _,_)
import DASHI.Mathematics.Complexity.PNotEqualsNPConcreteBooleanCircuitDAGExact as C
import DASHI.Mathematics.Complexity.CookLevinCircuitGCTBoundary as Cook

threeAnd : C.ConcreteBooleanCircuit 3
threeAnd = C.concrete-boolean-circuit 2
  (C.appendGate
    (C.appendGate C.noGates
      (C.andGate (C.inputWire fzero) (C.inputWire (fsuc fzero))))
    (C.andGate (C.gateWire fzero) (C.inputWire (fsuc (fsuc fzero)))))
  (C.gateWire fzero)

threeAndExact : (a b c : Bool) →
  C.evaluateCircuit threeAnd (a V.∷ b V.∷ c V.∷ V.[])
    ≡ Cook.andBool (Cook.andBool a b) c
threeAndExact a b c = refl

threeAndOnlyFinal : (a b c : Bool) →
  C.evaluateCircuit threeAnd (a V.∷ b V.∷ c V.∷ V.[]) ≡ true →
  (a ≡ true) × (b ≡ true) × (c ≡ true)
threeAndOnlyFinal false b c ()
threeAndOnlyFinal true false c ()
threeAndOnlyFinal true true false ()
threeAndOnlyFinal true true true refl = refl , refl , refl

threeAndSize : C.circuitSize threeAnd ≡ 2
threeAndSize = refl

-- Disjoint exact masks permit zero or one toggle at a coordinate.
-- This is the Boolean semantics used by the actual dyadic patch.
-- It does not assign costs to arbitrary masks or search for a cover.
toggle : Bool → List Bool → Bool
toggle b [] = b
toggle b (false ∷ ms) = toggle b ms
toggle b (true ∷ ms) = toggle (Cook.notBool b) ms

data NoHit : List Bool → Set where
  noNil : NoHit []
  noCons : ∀ {ms} → NoHit ms → NoHit (false ∷ ms)

data OneHit : List Bool → Set where
  here : ∀ {ms} → NoHit ms → OneHit (true ∷ ms)
  later : ∀ {ms} → OneHit ms → OneHit (false ∷ ms)

zeroKeeps : (b : Bool) → ∀ {ms} → NoHit ms → toggle b ms ≡ b
zeroKeeps b noNil = refl
zeroKeeps b (noCons h) = zeroKeeps b h

oneFlips : (b : Bool) → ∀ {ms} → OneHit ms →
  toggle b ms ≡ Cook.notBool b
oneFlips b (here h) = zeroKeeps (Cook.notBool b) h
oneFlips b (later h) = oneFlips b h

-- Same original prefix, same incoming block, no unlicensed changes.
patchOutside : ∀ {X : Set} (old : X → Bool) (masks : X → List Bool)
  (outside : X → Set) →
  ((x : X) → outside x → NoHit (masks x)) →
  (x : X) → outside x → toggle (old x) (masks x) ≡ old x
patchOutside old masks outside h x p = zeroKeeps (old x) (h x p)

patchDifference : ∀ {X : Set} (old : X → Bool) (masks : X → List Bool)
  (difference : X → Set) →
  ((x : X) → difference x → OneHit (masks x)) →
  (x : X) → difference x → toggle (old x) (masks x) ≡ Cook.notBool (old x)
patchDifference old masks difference h x p = oneFlips (old x) (h x p)
