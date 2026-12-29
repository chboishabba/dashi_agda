{-# OPTIONS --safe #-}
module DASHI.Mathematics.Complexity.PNPBidiIntegralPhaseExact where

open import DASHI.Core.Prelude using
  (Nat; zero; suc; _+_; Bool; true; false; List; []; _∷_;
   _≡_; refl; cong; cong₂; trans; sym; +-assoc; +-comm;
   _×_; _,_; _⊎_; inj₁; inj₂; ⊤; tt; ⊥; ⊥-elim)
open import DASHI.Mathematics.Complexity.PNPBidiGlobalPaymentExact using (Hit)

increment : Bool → Bool → Nat → Nat
increment false false d = d
increment false true d = zero
increment true false d = zero
increment true true d = d

record Normal (a b : Nat) : Set where
  constructor normal
  field
    base delta : Nat
    heavy : Bool
    atFalse : a ≡ base + increment heavy false delta
    atTrue : b ≡ base + increment heavy true delta

normalize : (a b : Nat) → Normal a b
normalize zero b = normal zero b true refl refl
normalize (suc a) zero = normal zero (suc a) false refl refl
normalize (suc a) (suc b) with normalize a b
... | normal u d h l r = normal (suc u) d h (cong suc l) (cong suc r)

shuffle : (a b c d : Nat) → (a + b) + (c + d) ≡ (a + c) + (b + d)
shuffle a b c d =
  trans (+-assoc a b (c + d))
    (trans (cong (a +_) (sym (+-assoc b c d)))
      (trans (cong (λ x → a + (x + d)) (+-comm b c))
        (trans (cong (a +_) (+-assoc c b d))
          (sym (+-assoc a c (b + d))))))

record Term : Set where
  constructor term
  field
    a b : Nat
    choice : Bool

original : Term → Nat
original (term a b false) = a
original (term a b true) = b

baseOf : Term → Nat
baseOf (term a b v) = Normal.base (normalize a b)

deltaOf : Term → Nat
deltaOf (term a b v) =
  increment (Normal.heavy (normalize a b)) v (Normal.delta (normalize a b))

termExact : (t : Term) → original t ≡ baseOf t + deltaOf t
termExact (term a b false) = Normal.atFalse (normalize a b)
termExact (term a b true) = Normal.atTrue (normalize a b)

sum : (Term → Nat) → List Term → Nat
sum f [] = zero
sum f (t ∷ ts) = f t + sum f ts

rowExact : (ts : List Term) →
  sum original ts ≡ sum baseOf ts + sum deltaOf ts
rowExact [] = refl
rowExact (t ∷ ts) =
  trans (cong₂ _+_ (termExact t) (rowExact ts))
    (shuffle (baseOf t) (deltaOf t) (sum baseOf ts) (sum deltaOf ts))

resolveConflict : ∀ {K L P : Set} →
  P ⊎ (P → ⊥) →
  (K → P → ⊥) → (L → (P → ⊥) → ⊥) →
  K → L → ⊥
resolveConflict (inj₁ p) left right k l = left k p
resolveConflict (inj₂ np) left right k l = right l np

outsidePayment : ∀ {Col : Set} (W E V : Col → Set) →
  ((j : Col) → V j ⊎ (V j → ⊥)) →
  Hit W E →
  (Hit W (λ j → E j × V j) → ⊥) →
  Hit W (λ j → E j × (V j → ⊥))
outsidePayment W E V decide (j , (w , e)) absent with decide j
... | inj₁ v = ⊥-elim (absent (j , (w , (e , v))))
... | inj₂ nv = j , (w , (e , nv))

record LiteralLink (Col : Set) : Set₁ where
  field
    condition : Set
    alternative : Col → Set

AllConditions : ∀ {Col : Set} → List (LiteralLink Col) → Set
AllConditions [] = ⊤
AllConditions (p ∷ ps) = LiteralLink.condition p × AllConditions ps

Alternative : ∀ {Col : Set} → (Col → Set) → List (LiteralLink Col) → Set
Alternative W [] = ⊥
Alternative W (p ∷ ps) =
  Hit W (LiteralLink.alternative p) ⊎ Alternative W ps

splitConditions : ∀ {Col : Set} (W : Col → Set)
  (ps : List (LiteralLink Col)) →
  ((p : LiteralLink Col) →
    LiteralLink.condition p ⊎ Hit W (LiteralLink.alternative p)) →
  AllConditions ps ⊎ Alternative W ps
splitConditions W [] decide = inj₁ tt
splitConditions W (p ∷ ps) decide with decide p
... | inj₂ alt = inj₂ (inj₁ alt)
... | inj₁ cond with splitConditions W ps decide
...   | inj₁ rest = inj₁ (cond , rest)
...   | inj₂ alt = inj₂ (inj₂ alt)

liftConflict : ∀ {Col : Set} (W : Col → Set)
  (ps : List (LiteralLink Col)) →
  ((p : LiteralLink Col) →
    LiteralLink.condition p ⊎ Hit W (LiteralLink.alternative p)) →
  (AllConditions ps → ⊥) → Alternative W ps
liftConflict W ps decide refuse with splitConditions W ps decide
... | inj₁ holds = ⊥-elim (refuse holds)
... | inj₂ alt = alt
