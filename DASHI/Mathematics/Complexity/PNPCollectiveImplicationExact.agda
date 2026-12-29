{-# OPTIONS --safe #-}
module DASHI.Mathematics.Complexity.PNPCollectiveImplicationExact where

open import DASHI.Core.Prelude using
  (List; []; _∷_; _⊎_; inj₁; inj₂; ⊥)

-- Johl Brown / DASHI, ChatGPT-assisted. Constructive logical kernel for
-- source-global signed implication transport. Classical 2-SAT: Aspvall,
-- Plass, Tarjan (1979), DOI 10.1016/0020-0190(79)90002-4.
-- Binary implication simplification: Heule, Järvisalo, Biere, SAT 2011.
-- This module neither assumes nor proves that arbitrary residuals collapse
-- to binary form; graph extraction and incidence replay remain separate.

data Any {L : Set} (P : L → Set) : List L → Set where
  here : ∀ {a as} → P a → Any P (a ∷ as)
  there : ∀ {a as} → Any P as → Any P (a ∷ as)

data All {L : Set} (P : L → Set) : List L → Set where
  nil : All P []
  cons : ∀ {a as} → P a → All P as → All P (a ∷ as)

-- An edge either transports a true original literal, or produces an
-- original outside escape. E is the union of the retained escape reasons.
data Path {L : Set} (True : L → Set) (E : Set) : L → L → Set where
  stay : ∀ {a} → Path True E a a
  step : ∀ {a b c} → (True a → E ⊎ True b) →
         Path True E b c → Path True E a c

runPath : ∀ {L : Set} {True : L → Set} {E : Set} {a b : L} →
          Path True E a b → True a → E ⊎ True b
runPath stay p = inj₂ p
runPath (step f rest) p with f p
... | inj₁ e = inj₁ e
... | inj₂ q = runPath rest q

-- A wide clause is witnessed by one actual true alternative; a path
-- from every alternative to q suffices, without deciding which is true.
collective : ∀ {L : Set} {True : L → Set} {E : Set}
             {as : List L} {q : L} →
             All (λ a → Path True E a q) as →
             Any True as → E ⊎ True q
collective nil ()
collective (cons path rest) (here p) = runPath path p
collective (cons path rest) (there ps) = collective rest ps

-- For each original alternative, either retain it or provide an
-- implication path to a retained alternative. The actual proof of the
-- retained disjunction (not merely its Boolean existence flag) is returned.
absorb : ∀ {L : Set} {True : L → Set} {E : Set}
         {as kept : List L} →
         All (λ a → True a → E ⊎ Any True kept) as →
         Any True as → E ⊎ Any True kept
absorb nil ()
absorb (cons f rest) (here p) = f p
absorb (cons f rest) (there ps) = absorb rest ps

pathToPayment : ∀ {L : Set} {True : L → Set} {E : Set}
                {a q : L} {kept : List L} →
                Path True E a q → (True q → Any True kept) →
                True a → E ⊎ Any True kept
pathToPayment path membership p with runPath path p
... | inj₁ e = inj₁ e
... | inj₂ q = inj₂ (membership q)

-- Lift a scoped clause with all original escapes retained.
globalAbsorb : ∀ {L : Set} {True : L → Set} {E : Set}
               {as kept : List L} →
               All (λ a → True a → E ⊎ Any True kept) as →
               E ⊎ Any True as → E ⊎ Any True kept
globalAbsorb paths (inj₁ e) = inj₁ e
globalAbsorb paths (inj₂ p) = absorb paths p

-- A complementary cycle is a scoped contradiction, except when an
-- outside escape is paid. Excluded middle is supplied only for the
-- original Boolean literal under consideration.
cycleEscape : {P E : Set} →
              P ⊎ (P → ⊥) →
              (P → E ⊎ (P → ⊥)) →
              ((P → ⊥) → E ⊎ P) → E
cycleEscape (inj₁ p) forward backward with forward p
... | inj₁ e = e
... | inj₂ np with np p
...   | ()
cycleEscape (inj₂ np) forward backward with backward np
... | inj₁ e = e
... | inj₂ p with np p
...   | ()

-- If not-a implies b, every original Boolean valuation either pays a,
-- pays b, or takes a recorded outside escape.
binaryEntailed : {P Q E : Set} →
                 P ⊎ (P → ⊥) →
                 ((P → ⊥) → E ⊎ Q) →
                 E ⊎ (P ⊎ Q)
binaryEntailed (inj₁ p) f = inj₂ (inj₁ p)
binaryEntailed (inj₂ np) f with f np
... | inj₁ e = inj₁ e
... | inj₂ q = inj₂ (inj₂ q)
