module DASHI.ComputerScience.HyperfabricBoundedMidpointReachabilityExact where

-- Savitch (1970), Kuroda (1964), standard finite graph reachability.
-- DASHI integration under Johl Brown's geometry-first direction; classical
-- midpoint and finite search are not new priority claims. Reuse literal
-- standard transition payload and existing relational ReachIn.
-- Source written, kernel acceptance pending. No linear-space theorem.
open import DASHI.Core.Prelude
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Data.Fin.Base using (Fin) renaming (zero to fzero; suc to fsuc)
import Data.Vec.Base as V
open import Relation.Nullary using (Dec; yes; no)
import DASHI.Mathematics.Complexity.StandardSingleTapeMachineExact as TM
import DASHI.Mathematics.Complexity.ConcreteTapeMachineLocalityExact as L
open import DASHI.Biology.SpectralReachabilityComplexityExact using
  (ReachIn; reachZero; reachStep)

data Occurs {A : Set} (x : A) : List A → Set where
  here : ∀ {xs} → Occurs x (x ∷ xs)
  there : ∀ {y xs} → Occurs x xs → Occurs x (y ∷ xs)

-- Reject moves across endmarkers. Fixed positive tape length, no allocation.
weaken : ∀ {n} → Fin n → Fin (suc n)
weaken fzero = fzero
weaken (fsuc i) = fsuc (weaken i)

left : ∀ {n} → Fin (suc n) → Maybe (Fin (suc n))
left fzero = nothing
left (fsuc i) = just (weaken i)

right : ∀ {n} → Fin (suc n) → Maybe (Fin (suc n))
right {zero} fzero = nothing
right {zero} (fsuc ())
right {suc n} fzero = just (fsuc fzero)
right {suc n} (fsuc i) with right i
... | nothing = nothing
... | just j = just (fsuc j)

move : ∀ {n} → L.Direction → Fin (suc n) → Maybe (Fin (suc n))
move L.moveLeft i = left i
move L.stayPut i = just i
move L.moveRight i = right i

write : ∀ {A : Set} {n} → V.Vec A n → Fin n → A → V.Vec A n
write V.[] () b
write (a V.∷ as) fzero b = b V.∷ as
write (a V.∷ as) (fsuc i) b = a V.∷ write as i b

module Tape (Q A : Set) (n : Nat)
  (rules : Q → A → List (TM.StandardTransition Q A)) where

  record Config : Set where
    constructor cfg
    field
      control : Q
      head : Fin (suc n)
      cells : V.Vec A (suc n)
  open Config public

  apply : Config → TM.StandardTransition Q A → Maybe Config
  apply (cfg q i tape) (TM.standard-transition q′ b d) with move d i
  ... | nothing = nothing
  ... | just j = just (cfg q′ j (write tape i b))

  Step : Config → Config → Set
  Step x y = Σ (TM.StandardTransition Q A) λ t →
    Occurs t (rules (control x) (V.lookup (cells x) (head x))) ×
    (apply x t ≡ just y)

-- Exact splitting over the existing ReachIn carrier, no new path ontology.
appendReach : ∀ {S : Set} {E : S → S → Set} {a b c i j} →
  ReachIn E i a b → ReachIn E j b c → ReachIn E (i + j) a c
appendReach reachZero v = v
appendReach (reachStep e u) v = reachStep e (appendReach u v)

splitReach : ∀ {S : Set} {E : S → S → Set} (i j : Nat) {a b} →
  ReachIn E (i + j) a b →
  Σ S (λ m → ReachIn E i a m × ReachIn E j m b)
splitReach zero j {a = a} r = a , (reachZero , r)
splitReach (suc i) j (reachStep e r) with splitReach i j r
... | m , (u , v) = m , (reachStep e u , v)

-- Reflexive padding means exactly power(k) padded steps = at most that
-- many literal steps. It does not create new original machine transitions.
power : Nat → Nat
power zero = suc zero
power (suc k) = power k + power k

module Midpoint {S : Set} (E : S → S → Set) where
  Padded : S → S → Set
  Padded a b = (a ≡ b) ⊎ E a b

  R : Nat → S → S → Set
  R k a b = ReachIn Padded (power k) a b

  split : ∀ k {a b} → R (suc k) a b →
    Σ S (λ m → R k a m × R k m b)
  split k = splitReach (power k) (power k)

  join : ∀ k {a b} → Σ S (λ m → R k a m × R k m b) →
    R (suc k) a b
  join k (m , (u , v)) = appendReach u v

  leaf : ∀ {a b} → R zero a b → Padded a b
  leaf (reachStep e reachZero) = e

  leafBack : ∀ {a b} → Padded a b → R zero a b
  leafBack e = reachStep e reachZero

  weakenBound : ∀ {i j} → i ≤ j → i ≤ suc j
  weakenBound z≤n = z≤n
  weakenBound (s≤s p) = s≤s (weakenBound p)

  erase : ∀ {i a b} → ReachIn Padded i a b →
    Σ Nat (λ j → (j ≤ i) × ReachIn E j a b)
  erase reachZero = zero , (z≤n , reachZero)
  erase (reachStep (inj₁ refl) r) with erase r
  ... | j , (le , p) = j , (weakenBound le , p)
  erase (reachStep (inj₂ e) r) with erase r
  ... | j , (le , p) = suc j , (s≤s le , reachStep e p)

  pad : ∀ {i j a b} → i ≤ j → ReachIn E i a b →
    ReachIn Padded j a b
  pad {j = zero} z≤n reachZero = reachZero
  pad {j = suc j} z≤n reachZero =
    reachStep (inj₁ refl) (pad {j = j} z≤n reachZero)
  pad (s≤s le) (reachStep e r) = reachStep (inj₂ e) (pad le r)

  originalForward : ∀ {k a b} → R k a b →
    Σ Nat (λ j → (j ≤ power k) × ReachIn E j a b)
  originalForward = erase

  originalBackward : ∀ {k a b} →
    Σ Nat (λ j → (j ≤ power k) × ReachIn E j a b) → R k a b
  originalBackward (j , (le , r)) = pad le r

-- Complete enumeration is an explicit supplied obligation; no oracle is
-- silently obtained from a finite carrier or from consumer sufficiency.
scan : ∀ {S : Set} (P : S → Set) →
  ((s : S) → Dec (P s)) → (xs : List S) →
  Dec (Σ S (λ s → Occurs s xs × P s))
scan P dec [] = no (λ { (s , (() , p)) })
scan P dec (x ∷ xs) with dec x
... | yes p = yes (x , (here , p))
... | no np with scan P dec xs
...   | yes (s , (mem , p)) = yes (s , (there mem , p))
...   | no nr = no λ { (s , (here , p)) → np p
                     ; (s , (there mem , p)) → nr (s , (mem , p)) }

module Decide {S : Set} (E : S → S → Set)
  (universe : List S) (complete : (s : S) → Occurs s universe)
  (eq : (a b : S) → Dec (a ≡ b))
  (edge : (a b : S) → Dec (E a b)) where
  module M = Midpoint E

  leafDec : (a b : S) → Dec (M.Padded a b)
  leafDec a b with eq a b
  ... | yes p = yes (inj₁ p)
  ... | no np with edge a b
  ...   | yes p = yes (inj₂ p)
  ...   | no ne = no λ { (inj₁ p) → np p ; (inj₂ p) → ne p }

  both : ∀ {A B : Set} → Dec A → Dec B → Dec (A × B)
  both (no na) db = no (λ p → na (fst p))
  both (yes a) (no nb) = no (λ p → nb (snd p))
  both (yes a) (yes b) = yes (a , b)

  solve : (k : Nat) (a b : S) → Dec (M.R k a b)
  solve zero a b with leafDec a b
  ... | yes p = yes (M.leafBack p)
  ... | no np = no (λ r → np (M.leaf r))
  solve (suc k) a b with scan (λ m → M.R k a m × M.R k m b)
    (λ m → both (solve k a m) (solve k m b)) universe
  ... | yes (m , (mem , pair)) = yes (M.join k (m , pair))
  ... | no np = no λ r → reject np (M.split k r)
    where
      reject : (Σ S (λ m → Occurs m universe ×
                (M.R k a m × M.R k m b)) → ⊥) →
               Σ S (λ m → M.R k a m × M.R k m b) → ⊥
      reject deny (m , pair) = deny (m , (complete m , pair))

-- Proof-producing solve is not a claim about erased proof terms or a
-- physical call stack. See executable frame-layout diagnostic and roadmap.
