module DASHI.ComputerScience.HyperfabricWideAffineRadixExact where

-- Local arithmetic and arbitrary-count original-step refinement.
-- Conway ordered FRACTRAN, classical radix/affine loop laws; DASHI weld.
-- The generic fire premise is paid by a concrete priority table proof,
-- not inferred from the native first/last experiments.
open import DASHI.Core.Prelude
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
import Data.Nat.DivMod as D
open D using (_/_; _%_)

module Radix (k : Nat) where
  base : Nat
  base = suc k

  push : Nat → Nat → Nat
  push s d = d + s * base

  pop : Nat → Nat × Nat
  pop x = x / base , x % base

  remainderPush : (s d : Nat) → d < base → push s d % base ≡ d
  remainderPush s d bound =
    trans (D.[m+kn]%n≡m%n d s base) (D.m<n⇒m%n≡m bound)

  quotientPush : (s d : Nat) → d < base → push s d / base ≡ s
  quotientPush s d bound =
    trans (D.+-distrib-/ d (s * base) {base} small)
      (trans (cong₂ _+_ (D.m<n⇒m/n≡0 bound) (D.m*n/n≡m s base)) refl)
    where
    small : d % base + (s * base) % base < base
    small = subst (λ x → x < base)
      (sym (trans (cong₂ _+_ (D.m<n⇒m%n≡m bound)
        (D.m*n%n≡0 s base)) (+-identityʳ d))) bound

  popPush : (s d : Nat) → d < base → pop (push s d) ≡ (s , d)
  popPush s d bound rewrite quotientPush s d bound | remainderPush s d bound = refl

  pushPop : (x : Nat) → push (proj₁ (pop x)) (proj₂ (pop x)) ≡ x
  pushPop x = sym (D.m≡m%n+[m/n]*n x base)

  popDigitBound : (x : Nat) → proj₂ (pop x) < base
  popDigitBound x = D.m%n<n x base

-- A finite run of a partial original operation.
run : ∀ {S : Set} → Nat → (S → Maybe S) → S → Maybe S
run zero f s = just s
run (suc n) f s with f s
... | nothing = nothing
... | just t = run n f t

pair : ∀ {S : Set} → (S → Maybe S) → S → Maybe S
pair f s with f s
... | nothing = nothing
... | just t = f t

double : Nat → Nat
double zero = zero
double (suc n) = suc (suc (double n))

pairRun : ∀ {S : Set} (n : Nat) (f : S → Maybe S) (s : S) →
  run (double n) f s ≡ run n (pair f) s
pairRun zero f s = refl
pairRun (suc n) f s with f s
... | nothing = refl
... | just t with f t
...   | nothing = refl
...   | just u = pairRun n f u

-- The embedding includes the actual control tag, unchanged lanes and
-- the two varying valuations; intermediate microstates need not be pairs.
module Transfer (S : Set) (embed : Nat → Nat → S)
  (a b : Nat) (scanPair : S → Maybe S)
  (fire : (s d : Nat) → scanPair (embed (a + s) d) ≡ just (embed s (b + d))) where

  -- The whole repeated word is constructive; no machine-word bound.
  transfer : (n r d : Nat) →
    run n scanPair (embed (n * a + r) d) ≡ just (embed r (n * b + d))
  transfer zero r d = refl
  transfer (suc n) r d rewrite +-assoc a (n * a) r | fire (n * a + r) d
    | transfer n r (b + d) | sym (+-assoc (n * b) b d)
    | +-comm (n * b) b = refl

  -- Exact reopening after any chosen prefix: the unexecuted repetition
  -- count is retained rather than replaced by a rounded endpoint.
  prefix : (n m r d : Nat) →
    run n scanPair (embed ((n + m) * a + r) d) ≡
    just (embed (m * a + r) (n * b + d))
  prefix n m r d rewrite *-distribʳ-+ a n m
    | +-assoc (n * a) (m * a) r = transfer n (m * a + r) d

next : ∀ {S : Set} → (S → Maybe S) → Maybe S → Maybe S
next f nothing = nothing
next f (just s) = f s

runNext : ∀ {S : Set} (n : Nat) (f : S → Maybe S) (s : S) →
  run (suc n) f s ≡ next f (run n f s)
runNext zero f s with f s
... | nothing = refl
... | just t = refl
runNext (suc n) f s with f s
... | nothing = refl
... | just t = runNext n f t

module OriginalPair (S : Set) (embed : Nat → Nat → S)
  (a b : Nat) (scan : S → Maybe S)
  (fire : (s d : Nat) → pair scan (embed (a + s) d) ≡ just (embed s (b + d))) where

  module T = Transfer S embed a b (pair scan) fire

  originalClock : (n r d : Nat) →
    run (double n) scan (embed (n * a + r) d) ≡ just (embed r (n * b + d))
  originalClock n r d = trans (pairRun n scan (embed (n * a + r) d))
    (T.transfer n r d)

  originalPrefix : (n m r d : Nat) →
    run (double n) scan (embed ((n + m) * a + r) d) ≡
    just (embed (m * a + r) (n * b + d))
  originalPrefix n m r d =
    trans (pairRun n scan (embed ((n + m) * a + r) d)) (T.prefix n m r d)

  -- Odd original clocks reopen the actual intermediate control state,
  -- not a fabricated pair-boundary interpolation.
  originalOddPrefix : (n m r d : Nat) →
    run (suc (double n)) scan (embed ((n + m) * a + r) d) ≡
    scan (embed (m * a + r) (n * b + d))
  originalOddPrefix n m r d =
    trans (runNext (double n) scan (embed ((n + m) * a + r) d))
      (cong (next scan) (originalPrefix n m r d))

-- Shared binary multiplication macro: one iteration retains the product
-- residual. The proof is natural arithmetic, so it also projects through
-- any positive fixed-width residue chart. Classical shift/add identity.
shiftAddResidual : (p a e q : Nat) →
  p + a * (e + q * 2) ≡ (p + a * e) + (a * 2) * q
shiftAddResidual p a e q =
  trans (cong (p +_) (*-distribˡ-+ a e (q * 2)))
    (trans (cong (λ x → p + (a * e + x))
      (trans (cong (a *_) (*-comm q 2)) (sym (*-assoc a 2 q))))
      (sym (+-assoc p (a * e) ((a * 2) * q))))

-- Specialize the exact same equation to any positive-width radix.
shiftAddResidue : (k p a e q : Nat) →
  (p + a * (e + q * 2)) % suc k ≡ ((p + a * e) + (a * 2) * q) % suc k
shiftAddResidue k p a e q = cong (λ x → x % suc k) (shiftAddResidual p a e q)
