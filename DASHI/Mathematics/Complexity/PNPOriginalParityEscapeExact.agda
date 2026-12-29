{-# OPTIONS --safe #-}
module DASHI.Mathematics.Complexity.PNPOriginalParityEscapeExact where

open import DASHI.Core.Prelude using
  (Bool; true; false; List; []; _∷_; Σ; _,_; _×_; ⊥; ⊥-elim;
   _≡_; refl; sym; trans; cong; cong₂)

-- Johl Brown / DASHI, ChatGPT-assisted. Source-owned exact-cover parity
-- escape, complementing the row-affine certificate and original conflict
-- receivers. Classical XOR explanations: Laitinen, Junttila, Niemelä,
-- Conflict-Driven XOR-Clause Learning, SAT 2012,
-- DOI 10.1007/978-3-642-31612-8_29. No complexity or priority claim.
-- The finite incidence/checker wiring and kernel acceptance are separate.

xor : Bool → Bool → Bool
xor false b = b
xor true false = true
xor true true = false

xorFalseR : (b : Bool) → xor b false ≡ b
xorFalseR false = refl
xorFalseR true = refl

xorShuffle : (a b c d : Bool) →
  xor (xor a b) (xor c d) ≡ xor (xor a c) (xor b d)
xorShuffle false false false false = refl
xorShuffle false false false true = refl
xorShuffle false false true false = refl
xorShuffle false false true true = refl
xorShuffle false true false false = refl
xorShuffle false true false true = refl
xorShuffle false true true false = refl
xorShuffle false true true true = refl
xorShuffle true false false false = refl
xorShuffle true false false true = refl
xorShuffle true false true false = refl
xorShuffle true false true true = refl
xorShuffle true true false false = refl
xorShuffle true true false true = refl
xorShuffle true true true false = refl
xorShuffle true true true true = refl

parity : {A : Set} → (A → Bool) → List A → Bool
parity f [] = false
parity f (x ∷ xs) = xor (f x) (parity f xs)

parityCong : {A : Set} (xs : List A) (f g : A → Bool) →
  ((x : A) → f x ≡ g x) → parity f xs ≡ parity g xs
parityCong [] f g eq = refl
parityCong (x ∷ xs) f g eq = cong₂ xor (eq x) (parityCong xs f g eq)

parityZero : {A : Set} (xs : List A) → parity (λ _ → false) xs ≡ false
parityZero [] = refl
parityZero (x ∷ xs) = parityZero xs

parityXor : {A : Set} (xs : List A) (f g : A → Bool) →
  parity (λ x → xor (f x) (g x)) xs ≡ xor (parity f xs) (parity g xs)
parityXor [] f g = refl
parityXor (x ∷ xs) f g =
  trans (cong (xor (xor (f x) (g x))) (parityXor xs f g))
        (xorShuffle (f x) (g x) (parity f xs) (parity g xs))

-- Transpose the normal from original row parity to original column parity.
normal : {R C : Set} → List R → (C → R → Bool) → C → Bool
normal rows inc c = parity (inc c) rows

transpose : {R C : Set} (rows : List R) (cols : List C)
  (inc : C → R → Bool) →
  parity (normal rows inc) cols ≡
  parity (λ r → parity (λ c → inc c r) cols) rows
transpose [] cols inc = parityZero cols
transpose (r ∷ rows) cols inc =
  trans (parityXor cols (λ c → inc c r) (normal rows inc))
    (cong (xor (parity (λ c → inc c r) cols)) (transpose rows cols inc))

rowCount : {R : Set} → List R → Bool
rowCount = parity (λ _ → true)

normalLaw : {R C : Set} (rows : List R) (cols : List C)
  (inc : C → R → Bool) →
  ((r : R) → parity (λ c → inc c r) cols ≡ true) →
  parity (normal rows inc) cols ≡ rowCount rows
normalLaw rows cols inc one =
  trans (transpose rows cols inc)
    (parityCong rows (λ r → parity (λ c → inc c r) cols) (λ _ → true) one)

inside : Bool → Bool → Bool
inside false b = false
inside true b = b

outside : Bool → Bool → Bool
outside false b = b
outside true b = false

maskSplit : (live b : Bool) → xor (inside live b) (outside live b) ≡ b
maskSplit false b = refl
maskSplit true false = refl
maskSplit true true = refl

splitNormal : {C : Set} (cols : List C) (live v : C → Bool) →
  parity v cols ≡ xor (parity (λ c → inside (live c) (v c)) cols)
                       (parity (λ c → outside (live c) (v c)) cols)
splitNormal cols live v =
  trans (sym (parityCong cols
    (λ c → xor (inside (live c) (v c)) (outside (live c) (v c))) v
    (λ c → maskSplit (live c) (v c))))
    (parityXor cols (λ c → inside (live c) (v c))
                    (λ c → outside (live c) (v c)))

data HasTrue {A : Set} (f : A → Bool) : List A → Set where
  here : ∀ {x xs} → f x ≡ true → HasTrue f (x ∷ xs)
  there : ∀ {x xs} → HasTrue f xs → HasTrue f (x ∷ xs)

oddWitness : {A : Set} (f : A → Bool) (xs : List A) →
  parity f xs ≡ true → HasTrue f xs
oddWitness f [] ()
oddWitness f (x ∷ xs) eq with f x in hit
... | false = there (oddWitness f xs eq)
... | true = here hit

outsideFacts : {a b : Bool} → outside a b ≡ true →
  (a ≡ false) × (b ≡ true)
outsideFacts {false} {true} refl = refl , refl
outsideFacts {false} {false} ()
outsideFacts {true} {b} ()

oddFromMismatch : {a b c : Bool} → a ≡ xor b c →
  (b ≡ a → ⊥) → c ≡ true
oddFromMismatch {a} {b} {true} eq mismatch = refl
oddFromMismatch {a} {b} {false} eq mismatch =
  ⊥-elim (mismatch (sym (trans eq (xorFalseR b))))

-- Complete constructive escape theorem. The observed live parity is an
-- explicitly supplied checked local certificate, not an asserted witness.
-- The chosen original columns must satisfy the original row parity law.
rowNormalEscape : {R C : Set} (rows : List R) (cols : List C)
  (inc : C → R → Bool) (live : C → Bool) (observed : Bool) →
  ((r : R) → parity (λ c → inc c r) cols ≡ true) →
  parity (λ c → inside (live c) (normal rows inc c)) cols ≡ observed →
  (observed ≡ rowCount rows → ⊥) →
  HasTrue (λ c → outside (live c) (normal rows inc c)) cols
rowNormalEscape rows cols inc live observed one fixed mismatch =
  oddWitness (λ c → outside (live c) (normal rows inc c)) cols
    (oddFromMismatch
      (trans (sym (normalLaw rows cols inc one))
        (trans (splitNormal cols live (normal rows inc))
          (cong (λ a → xor a (parity (λ c → outside (live c) (normal rows inc c)) cols)) fixed)))
      mismatch)

-- A witness retains the actual original selected column. The admission
-- map adds the exact-cover disjointness guard for a specified pin family.
mapWitness : {A : Set} {p q : A → Bool} {xs : List A} →
  ((x : A) → p x ≡ true → q x ≡ true) → HasTrue p xs → HasTrue q xs
mapWitness f (here {x = x} h) = here (f x h)
mapWitness f (there h) = there (mapWitness f h)

data Member {A : Set} (x : A) : List A → Set where
  first : ∀ {xs} → Member x (x ∷ xs)
  later : ∀ {y xs} → Member x xs → Member x (y ∷ xs)

readWitness : {A : Set} {p : A → Bool} {xs : List A} →
  HasTrue p xs → Σ A (λ x → Member x xs × (p x ≡ true))
readWitness (here {x = x} h) = x , first , h
readWitness (there h) with readWitness h
... | x , m , q = x , later m , q

-- A row paid oddly has an actual selected payer. To transport all failed
-- partner cases, supply the verified escape for each possible selected
-- payer: either it already belongs to the outside row support, or its
-- own pair normal supplies a witness. An overlapping payer has no case.
rowPartnerReturn : {C : Set} (cols : List C) (payer escape : C → Bool) →
  parity payer cols ≡ true →
  ((k : C) → Member k cols → payer k ≡ true → HasTrue escape cols) →
  HasTrue escape cols
rowPartnerReturn cols payer escape one cases with readWitness (oddWitness payer cols one)
... | k , member , pays = cases k member pays
