module DASHI.Mathematics.Complexity.PNPModelCountLocalReceiptExact where

-- Local frame and disjoint receipt fibres. No global resource oracle.
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Product using (Σ; _,_; proj₁)
open import Relation.Binary.PropositionalEquality using (cong; sym; trans)

-- Pointwise outside frame and exact inside after-image compose.
localFrame : ∀ {C V : Set} (win : C → Bool)
  (beforeA beforeB afterA afterB : C → V) →
  ((c : C) → beforeA c ≡ beforeB c) →
  ((c : C) → win c ≡ true → afterA c ≡ afterB c) →
  ((c : C) → win c ≡ false → afterA c ≡ beforeA c) →
  ((c : C) → win c ≡ false → afterB c ≡ beforeB c) →
  (c : C) → afterA c ≡ afterB c
localFrame win beforeA beforeB afterA afterB before inside frameA frameB c
  with win c in eq
... | true = inside c eq
... | false = trans (frameA c eq) (trans (before c) (sym (frameB c eq)))

-- A literal recovered receipt label separates dependent donor products.
receiptDisjoint : ∀ {R W : Set} {D : R → Set}
  (assemble : Σ R D → W) (receipt : W → R) →
  ((z : Σ R D) → receipt (assemble z) ≡ proj₁ z) →
  (a b : Σ R D) → assemble a ≡ assemble b → proj₁ a ≡ proj₁ b
receiptDisjoint assemble receipt law a b e =
  trans (sym (law a)) (trans (cong receipt e) (law b))

-- A marker identifies its exact product count even when the other
-- original factor varies. Arithmetic marker laws are separately paid.
markerDisjoint : ∀ {I N : Set} (mark : I → N)
  (decode : N → I) →
  ((i : I) → decode (mark i) ≡ i) →
  (i j : I) → mark i ≡ mark j → i ≡ j
markerDisjoint mark decode law i j e =
  trans (sym (law i)) (trans (cong decode e) (law j))

-- Preserve only the live next-boundary projection. Dead writes have no
-- consumer authority; actual replay still pays all physical steps.
liveFrame : ∀ {C V : Set} (written live : C → Bool)
  (beforeA beforeB afterA afterB : C → V) →
  ((c : C) → live c ≡ true → written c ≡ false → beforeA c ≡ beforeB c) →
  ((c : C) → live c ≡ true → written c ≡ true → afterA c ≡ afterB c) →
  ((c : C) → written c ≡ false → afterA c ≡ beforeA c) →
  ((c : C) → written c ≡ false → afterB c ≡ beforeB c) →
  (c : C) → live c ≡ true → afterA c ≡ afterB c
liveFrame written live beforeA beforeB afterA afterB incoming outgoing frameA frameB c hl
  with written c in eq
... | true = outgoing c hl eq
... | false = trans (frameA c eq) (trans (incoming c hl eq) (sym (frameB c eq)))
