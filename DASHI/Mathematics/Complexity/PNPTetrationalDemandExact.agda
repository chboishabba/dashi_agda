module DASHI.Mathematics.Complexity.PNPTetrationalDemandExact where

-- Reuse actual tower; a constant lift is not a universal SAT solver.
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Unit using (tt)
open import Data.Empty using (⊥)
open import Data.Fin using (Fin) renaming (zero to fzero)
open import Data.Sum.Base using (inj₁)
open import Data.Product using (Σ; _,_)
open import Relation.Binary.PropositionalEquality using (cong)
import DASHI.Biology.SelfIndexingHyperfabricTetrationExact as Self
import DASHI.Mathematics.Complexity.PNPCostedFrontierClosureExact as Paid

anchor : (h : Nat) → Self.SelfIndexedCarrier h
anchor zero = tt
anchor (suc h) = λ _ → fzero

liftDigit : (h : Nat) → Fin 9 → Self.SelfIndexedCarrier (suc h)
liftDigit h d _ = d

readDigit : (h : Nat) → Self.SelfIndexedCarrier (suc h) → Fin 9
readDigit h f = f (anchor h)

digitRoundtrip : (h : Nat) (d : Fin 9) →
  readDigit h (liftDigit h d) ≡ d
digitRoundtrip h d = refl

-- An explicit address chart is a retraction, not an acquisition oracle.
record Chart (X I : Set) : Set where
  field
    encode : X → I
    decode : I → X
    roundtrip : ∀ x → decode (encode x) ≡ x
open Chart

pull : ∀ {X I : Set} → Chart X I → (X → Bool) → I → Bool
pull c p i = p (decode c i)

pullWitness : ∀ {X I : Set} (c : Chart X I) (p : X → Bool) →
  Σ X (λ x → p x ≡ true) → Σ I (λ i → pull c p i ≡ true)
pullWitness c p (x , hx) = encode c x , proof
  where
  proof : pull c p (encode c x) ≡ true
  proof rewrite roundtrip c x = hx

recoverWitness : ∀ {X I : Set} (c : Chart X I) (p : X → Bool) →
  Σ I (λ i → pull c p i ≡ true) → Σ X (λ x → p x ≡ true)
recoverWitness c p (i , hi) = decode c i , hi

digitChart : (h : Nat) → Chart (Fin 9) (Self.SelfIndexedCarrier (suc h))
digitChart h = record
  { encode = liftDigit h ; decode = readDigit h ; roundtrip = digitRoundtrip h }

-- Exact observation over a finite transcript. All-zero and an unqueried
-- singleton are indistinguishable; this applies to point-query access only.
trace : ∀ {I : Set} → (I → Bool) → List I → List Bool
trace p [] = []
trace p (i ∷ is) = p i ∷ trace p is

data Avoid {I : Set} (p : I → Bool) : List I → Set where
  nil : Avoid p []
  cons : ∀ {i is} → p i ≡ false → Avoid p is → Avoid p (i ∷ is)

zeroTrace : ∀ {I : Set} (p : I → Bool) (is : List I) →
  Avoid p is → trace p is ≡ trace (λ _ → false) is
zeroTrace p [] nil = refl
zeroTrace p (i ∷ is) (cons h hs) rewrite h | zeroTrace p is hs = refl

-- A certified candidate with original predicate true supplies exactly
-- the existing paid frontier's one-element Live consumer.
originalHit : ∀ {X I : Set} (c : Chart X I) (p : X → Bool)
  (i : I) → pull c p i ≡ true →
  Paid.Live (λ x → p x ≡ true) (decode c i ∷ [])
originalHit c p i hi = inj₁ hi
