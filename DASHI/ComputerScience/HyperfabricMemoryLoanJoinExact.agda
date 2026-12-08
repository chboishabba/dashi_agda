{-# OPTIONS --safe #-}
module DASHI.ComputerScience.HyperfabricMemoryLoanJoinExact where

-- Classical forward may/must dataflow, not a new borrow checker theorem.
-- The coupled-state owner is HyperfabricTypedStateTransportExact; the
-- port separation donor is TypedHyperfabricCompositionExact (#1578).
-- Local Boolean transport laws for the Blaze finite CFG admission weld.
open import DASHI.Core.Prelude

and : Bool → Bool → Bool
and false b = false
and true b = b

or : Bool → Bool → Bool
or false b = b
or true b = true

not : Bool → Bool
not false = true
not true = false

andLeft : ∀ {a b} → and a b ≡ true → a ≡ true
andLeft {false} ()
andLeft {true} p = refl

andRight : ∀ {a b} → and a b ≡ true → b ≡ true
andRight {false} ()
andRight {true} p = p

orLeft : ∀ {a b} → a ≡ true → or a b ≡ true
orLeft {false} ()
orLeft {true} refl = refl

orRight : ∀ {a b} → b ≡ true → or a b ≡ true
orRight {false} p = p
orRight {true} p = refl

trueFalse : true ≡ false → ⊥
trueFalse ()

module Facts (K : Set) where
  Mask : Set
  Mask = K → Bool

  record Envelope : Set where
    constructor envelope
    field must may : Mask
  open Envelope public

  -- No fact from another path becomes a must permission; no outstanding
  -- possible loan from either path disappears.
  join : Envelope → Envelope → Envelope
  join a b = envelope
    (λ k → and (must a k) (must b k))
    (λ k → or (may a k) (may b k))

  record Covers (e : Envelope) (actual : Mask) : Set where
    constructor covers
    field
      mustSound : (k : K) → must e k ≡ true → actual k ≡ true
      maySound : (k : K) → actual k ≡ true → may e k ≡ true
  open Covers public

  exact : (m : Mask) → Covers (envelope m m) m
  exact m = covers (λ k p → p) (λ k p → p)

  leftPath : ∀ {a b actual} → Covers a actual → Covers (join a b) actual
  leftPath {a} {b} c = covers
    (λ k p → mustSound c k (andLeft {must a k} {must b k} p))
    (λ k p → orLeft {may a k} {may b k} (maySound c k p))

  rightPath : ∀ {a b actual} → Covers b actual → Covers (join a b) actual
  rightPath {a} {b} c = covers
    (λ k p → mustSound c k (andRight {must a k} {must b k} p))
    (λ k p → orRight {may a k} {may b k} (maySound c k p))

  -- A dereference permission must hold on the actual path.
  present : ∀ {e actual} → Covers e actual → (k : K) →
    must e k ≡ true → actual k ≡ true
  present = mustSound

  -- Absence of a possible conflicting loan implies actual absence.
  absent : ∀ {e actual} → Covers e actual → (k : K) →
    may e k ≡ false → actual k ≡ true → ⊥
  absent c k noMay yesActual =
    trueFalse (trans (sym (maySound c k yesActual)) noMay)

  keep : Mask → Mask → Mask
  keep killed m k = and (not (killed k)) (m k)

  remove : Mask → Envelope → Envelope
  remove killed e = envelope (keep killed (must e)) (keep killed (may e))

  keepSound : ∀ {a b c} → (a ≡ true → b ≡ true) →
    and c a ≡ true → and c b ≡ true
  keepSound {c = false} f ()
  keepSound {c = true} f p = f p

  removeSound : ∀ {e actual} (killed : Mask) →
    Covers e actual → Covers (remove killed e) (keep killed actual)
  removeSound {e} {actual} killed c = covers
    (λ k p → keepSound {must e k} {actual k} {not (killed k)} (mustSound c k) p)
    (λ k p → keepSound {actual k} {may e k} {not (killed k)} (maySound c k) p)

  add : Mask → Mask → Mask
  add issued m k = or (issued k) (m k)

  introduce : Mask → Envelope → Envelope
  introduce issued e = envelope (add issued (must e)) (add issued (may e))

  addSound : ∀ {a b c} → (a ≡ true → b ≡ true) →
    or c a ≡ true → or c b ≡ true
  addSound {c = false} f p = f p
  addSound {c = true} f p = refl

  introduceSound : ∀ {e actual} (issued : Mask) →
    Covers e actual → Covers (introduce issued e) (add issued actual)
  introduceSound {e} {actual} issued c = covers
    (λ k p → addSound {must e k} {actual k} {issued k} (mustSound c k) p)
    (λ k p → addSound {actual k} {may e k} {issued k} (maySound c k) p)

  -- The caller supplies the actual per-path semantic transfer and its
  -- soundness, not a guessed join representative. This composes local
  -- facts through every finite prefix, including repeated back edges.
  data Path : Envelope → Mask → Set where
    seed : (m : Mask) → Path (envelope m m) m
    joinL : ∀ {a b actual} → Path a actual → Path (join a b) actual
    joinR : ∀ {a b actual} → Path b actual → Path (join a b) actual
    kill : ∀ {e actual} → (mask : Mask) → Path e actual →
      Path (remove mask e) (keep mask actual)
    issue : ∀ {e actual} → (mask : Mask) → Path e actual →
      Path (introduce mask e) (add mask actual)

  pathSound : ∀ {e actual} → Path e actual → Covers e actual
  pathSound (seed m) = exact m
  pathSound (joinL p) = leftPath (pathSound p)
  pathSound (joinR p) = rightPath (pathSound p)
  pathSound (kill mask p) = removeSound mask (pathSound p)
  pathSound (issue mask p) = introduceSound mask (pathSound p)


  -- Physical 0/1 token for a single admitted noncopyable loan. The
  -- actual source-to-key map and generated guard refinement are separate.
  token : Mask → K → Nat
  token m k with m k
  ... | false = zero
  ... | true = suc zero

  tokenLive : (m : Mask) (k : K) → m k ≡ true →
    token m k ≡ suc zero
  tokenLive m k p rewrite p = refl

  tokenDead : (m : Mask) (k : K) → m k ≡ false →
    token m k ≡ zero
  tokenDead m k p rewrite p = refl

  issuedToken : (issued actual : Mask) (k : K) →
    issued k ≡ true → token (add issued actual) k ≡ suc zero
  issuedToken issued actual k p =
    tokenLive (add issued actual) k (orLeft {issued k} {actual k} p)

  retiredToken : (killed actual : Mask) (k : K) →
    killed k ≡ true → token (keep killed actual) k ≡ zero
  retiredToken killed actual k p =
    tokenDead (keep killed actual) k proof
    where
    proof : keep killed actual k ≡ false
    proof rewrite p = refl

  pathTokenLive : ∀ {e actual} → Path e actual → (k : K) →
    must e k ≡ true → token actual k ≡ suc zero
  pathTokenLive {actual = actual} p k proof =
    tokenLive actual k (present (pathSound p) k proof)
