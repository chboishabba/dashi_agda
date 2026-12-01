module DASHI.ComputerScience.HyperfabricFiniteNetworkCertificateExact where

-- Finite certificate acquisition for a declared network target.
-- Classical invariant verification and finite-state reachability are
-- prior art; DASHI integration uses the actual whole-history network.
-- Johl Brown discussion direction 2026-12-01; attribution inherited
-- from HyperfabricNetworkDecidabilityExact. No universal total decider.

open import DASHI.Core.Prelude
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
import DASHI.ComputerScience.HyperfabricNetworkDecidabilityExact as D

module Search (S : Set) (step : S → S) (target : S → Bool)
  (equal : (x y : S) → (x ≡ y) ⊎ (x ≡ y → ⊥)) where

  module N = D.Network S step

  Target : S → Set
  Target x = target x ≡ true

  data In (x : S) : List S → Set where
    here : ∀ {xs} → In x (x ∷ xs)
    there : ∀ {y xs} → In x xs → In x (y ∷ xs)

  member : (x : S) (xs : List S) → In x xs ⊎ (In x xs → ⊥)
  member x [] = inj₂ (λ ())
  member x (y ∷ ys) with equal x y
  ... | inj₁ refl = inj₁ here
  ... | inj₂ different with member x ys
  ...   | inj₁ yes = inj₁ (there yes)
  ...   | inj₂ no = inj₂ (λ { here → different refl ; (there p) → no p })

  falseNotTrue : false ≡ true → ⊥
  falseNotTrue ()

  targetDec : (x : S) → Target x ⊎ (Target x → ⊥)
  targetDec x with target x in eq
  ... | true = inj₁ eq
  ... | false = inj₂ (λ hit → falseNotTrue (trans (sym eq) hit))

  All : (S → Set) → List S → Set
  All P [] = ⊤
  All P (x ∷ xs) = P x × All P xs

  lookupAll : ∀ {P : S → Set} {x xs} → All P xs → In x xs → P x
  lookupAll (p , ps) here = p
  lookupAll (p , ps) (there ix) = lookupAll ps ix

  checkAll : (P : S → Set) →
    ((x : S) → P x ⊎ (P x → ⊥)) →
    (xs : List S) → All P xs ⊎ (All P xs → ⊥)
  checkAll P dec [] = inj₁ tt
  checkAll P dec (x ∷ xs) with dec x
  ... | inj₂ no = inj₂ (λ p → no (proj₁ p))
  ... | inj₁ yes with checkAll P dec xs
  ...   | inj₁ rest = inj₁ (yes , rest)
  ...   | inj₂ no = inj₂ (λ p → no (proj₂ p))

  notTargetDec : (x : S) → (Target x → ⊥) ⊎ ((Target x → ⊥) → ⊥)
  notTargetDec x with targetDec x
  ... | inj₁ yes = inj₂ (λ no → no yes)
  ... | inj₂ no = inj₁ no

  record Certificate (seed : S) (xs : List S) : Set where
    field
      initial : In seed xs
      transitions : All (λ x → In (step x) xs) xs
      misses : All (λ x → Target x → ⊥) xs

  checkCertificate : (seed : S) (xs : List S) →
    Certificate seed xs ⊎ (Certificate seed xs → ⊥)
  checkCertificate seed xs with member seed xs
  ... | inj₂ no = inj₂ (λ c → no (Certificate.initial c))
  ... | inj₁ initial with checkAll (λ x → In (step x) xs) (λ x → member (step x) xs) xs
  ...   | inj₂ no = inj₂ (λ c → no (Certificate.transitions c))
  ...   | inj₁ closed with checkAll (λ x → Target x → ⊥) notTargetDec xs
  ...     | inj₂ no = inj₂ (λ c → no (Certificate.misses c))
  ...     | inj₁ misses = inj₁ (record
          { initial = initial ; transitions = closed ; misses = misses })

  region : ∀ {seed xs} → Certificate seed xs → N.ClosedRegion Target seed
  region {xs = xs} cert = record
    { region = λ x → In x xs
    ; initial = Certificate.initial cert
    ; closed = λ x ix → lookupAll (Certificate.transitions cert) ix
    ; excludes = λ x ix → lookupAll (Certificate.misses cert) ix }

  certifyExclusion : ∀ {seed xs} → Certificate seed xs → N.Avoids Target seed
  certifyExclusion cert = N.regionExcludesTarget (region cert)

  -- Candidate set acquisition may stop at a repeated state, but exclusion
  -- is returned ONLY if the independent closed-set checker succeeds.
  -- The list is merely a region candidate, not a replacement for the
  -- time-indexed history or its ordered transition receipts.
  collect : Nat → S → List S → List S
  collect zero x xs = x ∷ xs
  collect (suc fuel) x xs with member x xs
  ... | inj₁ repeat = xs
  ... | inj₂ new = collect fuel (step x) (x ∷ xs)

  candidate : S → Nat → List S
  candidate seed n = collect n seed []

  observe : (seed : S) (n : Nat) → N.Observation Target seed
  observe seed n with N.prefixCheck Target targetDec seed n
  ... | inj₁ hit = N.reached hit
  ... | inj₂ miss with checkCertificate seed (candidate seed n)
  ...   | inj₁ cert = N.excluded (certifyExclusion cert)
  ...   | inj₂ no = N.unresolved n miss

  -- Explicit finite barrier extraction; no unbounded Markov principle.
  finiteBarrier : (seed : S) (n : Nat) →
    (N.NoHitThrough Target seed n → ⊥) → N.Reaches Target seed
  finiteBarrier seed n barrier with N.prefixCheck Target targetDec seed n
  ... | inj₁ hit = hit
  ... | inj₂ miss = ⊥-elim (barrier miss)

  -- An all-horizon negation by itself pays only double negation.
  noAvoidanceDoubleNegation : (seed : S) →
    (N.Avoids Target seed → ⊥) → (N.Reaches Target seed → ⊥) → ⊥
  noAvoidanceDoubleNegation seed noAvoid noReach =
    noAvoid (N.noReachToAvoids noReach)
