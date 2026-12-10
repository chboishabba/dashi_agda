module DASHI.ComputerScience.HyperfabricFinitePrimeRuleExact where

-- Arbitrary finite prime-factor carriers, not just the CM2 two lanes.
-- Conway FRACTRAN, classical multiset subtraction and unique prime
-- factorisation; DASHI/FRACDASH integration. Reuses the existing prime
-- multiplicity owner. Factor lists are mathematical witnesses, NOT the
-- production representation for huge valuation counts.
open import DASHI.Core.Prelude
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Data.Nat.Base using (≢-nonZero)
open import Data.Nat.Divisibility using (_∣_; _∣?_; divides; m∣n⇒n≡m*quotient)
open import Relation.Nullary.Decidable.Core using (yes; no)
import Data.Nat.Primality as P
import Data.Nat.ListAction as Prod
import Data.List.Relation.Unary.All as All
import DASHI.ComputerScience.HyperfabricPrimeMultiplicityExact as V
import DASHI.ComputerScience.HyperfabricWideAffineRadixExact as A
import DASHI.ComputerScience.HyperfabricFreshPrimeAtlasExact as Atlas

swapAdd : (a b c : Nat) → a + (b + c) ≡ b + (a + c)
swapAdd a b c = trans (sym (+-assoc a b c))
  (trans (cong (_+ c) (+-comm a b)) (+-assoc b a c))

swapMul : (a b c : Nat) → a * (b * c) ≡ b * (a * c)
swapMul a b c = trans (sym (*-assoc a b c))
  (trans (cong (_* c) (*-comm a b)) (*-assoc b a c))

addLeftLt : (a : Nat) → ∀ {b c} → b < c → a + b < a + c
addLeftLt zero h = h
addLeftLt (suc a) h = s≤s (addLeftLt a h)

record One (d : Nat) (xs : List Nat) : Set where
  constructor one
  field
    rest : List Nat
    productLaw : Prod.product xs ≡ d * Prod.product rest
    countLaw : (p : Nat) → V.count p xs ≡ V.mark p d + V.count p rest
    primeLaw : All.All P.Prime xs → All.All P.Prime rest

-- Exact constructive removal, or an arithmetic absence witness.
removeOne : (d : Nat) (xs : List Nat) → One d xs ⊎ (V.count d xs ≡ zero)
removeOne d [] = inj₂ refl
removeOne d (x ∷ xs) with d ≟ x
... | yes refl = inj₁ (one xs refl (λ p → refl) (λ { (All._∷_ h t) → t }))
... | no apart with removeOne d xs
...   | inj₂ absent rewrite V.markApart d x apart | absent = inj₂ refl
...   | inj₁ (one ys eq counts primes) = inj₁
    (one (x ∷ ys)
      (trans (cong (x *_) eq) (swapMul x d (Prod.product ys)))
      (λ p → trans (cong (V.mark p x +_) (counts p))
        (swapAdd (V.mark p x) (V.mark p d) (V.count p ys)))
      (λ { (All._∷_ h t) → All._∷_ h (primes t) }))

record Removal (ds xs : List Nat) : Set where
  constructor removed
  field
    rest : List Nat
    productLaw : Prod.product xs ≡ Prod.product ds * Prod.product rest
    countLaw : (p : Nat) → V.count p xs ≡ V.count p ds + V.count p rest
    primeLaw : All.All P.Prime xs → All.All P.Prime rest

Deficit : List Nat → List Nat → Set
Deficit ds xs = Σ Nat (λ p → V.count p xs < V.count p ds)

-- Every failed guard has a SPECIFIC deficient prime, not merely a
-- negative boolean. Every successful guard retains the full residual.
removeAll : (ds xs : List Nat) → Removal ds xs ⊎ Deficit ds xs
removeAll [] xs = inj₁ (removed xs (sym (*-identityˡ (Prod.product xs)))
  (λ p → refl) (λ h → h))
removeAll (d ∷ ds) xs with removeOne d xs
... | inj₂ absent = inj₂ (d , subst (λ n → n < V.count d (d ∷ ds))
    (sym absent) small)
  where
  small : zero < V.count d (d ∷ ds)
  small rewrite V.markSelf d = s≤s z≤n
... | inj₁ (one ys eq counts primes) with removeAll ds ys
...   | inj₂ (p , bad) = inj₂ (p , subst (λ n → n < V.count p (d ∷ ds))
      (sym (counts p)) (addLeftLt (V.mark p d) bad))
...   | inj₁ (removed zs eq₂ counts₂ primes₂) = inj₁
    (removed zs
      (trans eq (trans (cong (d *_) eq₂)
        (sym (*-assoc d (Prod.product ds) (Prod.product zs)))))
      (λ p → trans (counts p)
        (trans (cong (V.mark p d +_) (counts₂ p))
          (sym (+-assoc (V.mark p d) (V.count p ds) (V.count p zs)))))
      (λ h → primes₂ (primes h)))

record State : Set where
  constructor state
  field
    factors : List Nat
    certified : All.All P.Prime factors
open State public

raw : State → Nat
raw s = Prod.product (factors s)

record Rule : Set where
  constructor rule
  field
    den num : List Nat
    denPrime : All.All P.Prime den
    numPrime : All.All P.Prime num
    -- Fresh control stage and one polarity per lane supply this for the
    -- actual generated table. Without it literal cancellation loses guards.
    apart : (p : Nat) → 0 < V.count p den → V.count p num ≡ zero
open Rule public

nativeTry : Rule → State → Maybe State
nativeTry r s with removeAll (den r) (factors s)
... | inj₂ bad = nothing
... | inj₁ w = just (state (V.append (Removal.rest w) (num r))
  (V.allAppend (Removal.primeLaw w (certified s)) (numPrime r)))

literalTry : Rule → Nat → Maybe Nat
literalTry r n with Prod.product (den r) ∣? (n * Prod.product (num r))
... | yes d = just (_∣_.quotient d)
... | no _ = nothing

mapRaw : Maybe State → Maybe Nat
mapRaw nothing = nothing
mapRaw (just s) = just (raw s)

acceptedBalance : (r : Rule) (s : State) (w : Removal (den r) (factors s)) →
  raw s * Prod.product (num r) ≡
  Prod.product (V.append (Removal.rest w) (num r)) * Prod.product (den r)
acceptedBalance r s w =
  trans (cong (_* Prod.product (num r)) (Removal.productLaw w))
    (trans (*-assoc (Prod.product (den r)) (Prod.product (Removal.rest w))
      (Prod.product (num r)))
      (trans (*-comm (Prod.product (den r))
        (Prod.product (Removal.rest w) * Prod.product (num r)))
        (cong (_* Prod.product (den r))
          (sym (V.productAppend (Removal.rest w) (num r))))))

blocked : (r : Rule) (s : State) → Deficit (den r) (factors s) →
  Prod.product (den r) ∣ (raw s * Prod.product (num r)) → ⊥
blocked r s (p , bad) div = <⇒≱ bad bound
  where
  xs = factors s
  ds = den r
  ns = num r
  zeroNum : V.count p ns ≡ zero
  zeroNum = apart r p (≤-trans (s≤s z≤n) bad)
  listDiv : Prod.product ds ∣ Prod.product (V.append xs ns)
  listDiv = subst (Prod.product ds ∣_) (sym (V.productAppend xs ns)) div
  countEq : V.count p (V.append xs ns) ≡ V.count p xs
  countEq = trans (V.countAppend p xs ns)
    (trans (cong (V.count p xs +_) zeroNum) (+-identityʳ (V.count p xs)))
  bound : V.count p ds ≤ V.count p xs
  bound = subst (V.count p ds ≤_) countEq
    (V.dividesCount p ds (V.append xs ns) (denPrime r)
      (V.allAppend (certified s) (numPrime r)) listDiv)

-- Both directions of rule enablement and exact literal quotient, now
-- for ANY number of prime coordinates. No CM2 restriction or test bound.
tryExact : (r : Rule) (s : State) → literalTry r (raw s) ≡ mapRaw (nativeTry r s)
tryExact r s with removeAll (den r) (factors s)
... | inj₂ bad with Prod.product (den r) ∣? (raw s * Prod.product (num r))
...   | yes d = ⊥-elim (blocked r s bad d)
...   | no _ = refl
tryExact r s | inj₁ w with Prod.product (den r) ∣? (raw s * Prod.product (num r))
... | no notDiv = ⊥-elim (notDiv (divides
    (Prod.product (V.append (Removal.rest w) (num r))) (acceptedBalance r s w)))
... | yes d = cong just
    (*-cancelˡ-≡ (_∣_.quotient d)
      (Prod.product (V.append (Removal.rest w) (num r))) (Prod.product (den r))
      {{≢-nonZero (V.productNonzero (den r) (denPrime r))}}
      (trans (sym (m∣n⇒n≡m*quotient d))
        (trans (acceptedBalance r s w)
          (*-comm (Prod.product (V.append (Removal.rest w) (num r)))
            (Prod.product (den r))))))

scan : ∀ {S : Set} → (Rule → S → Maybe S) → List Rule → Nat → S → Maybe (Nat × S)
scan fire [] i s = nothing
scan fire (r ∷ rs) i s with fire r s
... | nothing = scan fire rs (suc i) s
... | just t = just (i , t)

mapEvent : Maybe (Nat × State) → Maybe (Nat × Nat)
mapEvent nothing = nothing
mapEvent (just (i , s)) = just (i , raw s)

-- Preserve first-applicable original ordinal, not just endpoint.
scanExact : (rs : List Rule) (i : Nat) (s : State) →
  scan literalTry rs i (raw s) ≡ mapEvent (scan nativeTry rs i s)
scanExact [] i s = refl
scanExact (r ∷ rs) i s rewrite tryExact r s with nativeTry r s
... | nothing = scanExact rs (suc i) s
... | just t = refl

-- Reopening in either representation preserves every valuation query.
sameValuations : (s t : State) → raw s ≡ raw t →
  (p : Nat) → V.count p (factors s) ≡ V.count p (factors t)
sameValuations s t eq p =
  V.sameProductCount p (factors s) (factors t) (certified s) (certified t) eq

-- Compose with the existing original-clock recursion, retaining failure.
strip : ∀ {S : Set} → Maybe (Nat × S) → Maybe S
strip nothing = nothing
strip (just (i , s)) = just s

stripMap : (e : Maybe (Nat × State)) → strip (mapEvent e) ≡ mapRaw (strip e)
stripMap nothing = refl
stripMap (just (i , s)) = refl

nativeStep : List Rule → State → Maybe State
nativeStep rs s = strip (scan nativeTry rs zero s)

literalStep : List Rule → Nat → Maybe Nat
literalStep rs n = strip (scan literalTry rs zero n)

stepExact : (rs : List Rule) (s : State) →
  literalStep rs (raw s) ≡ mapRaw (nativeStep rs s)
stepExact rs s = trans (cong strip (scanExact rs zero s))
  (stripMap (scan nativeTry rs zero s))

runExact : (rs : List Rule) (n : Nat) (s : State) →
  A.run n (literalStep rs) (raw s) ≡ mapRaw (A.run n (nativeStep rs) s)
runExact rs zero s = refl
runExact rs (suc n) s rewrite stepExact rs s with nativeStep rs s
... | nothing = refl
... | just t = runExact rs n t


-- The emitted coordinate table uses a disjoint control/lane atlas.
-- Repeated coordinates stand for repeated positive multiplicities.
-- Convert its checked support separation into the existing Rule.apart
-- premise, rather than treating prime non-cancellation as an oracle.
data Member (p : Nat) : List Nat → Set where
  here : ∀ {xs} → Member p (p ∷ xs)
  there : ∀ {q xs} → Member p xs → Member p (q ∷ xs)

positiveMember : (p : Nat) (xs : List Nat) →
  0 < V.count p xs → Member p xs
positiveMember p [] ()
positiveMember p (q ∷ qs) h with p ≟ q
... | yes refl = here
... | no apart rewrite V.markApart p q apart = there (positiveMember p qs h)

absentCount : (p : Nat) (xs : List Nat) →
  (Member p xs → ⊥) → V.count p xs ≡ zero
absentCount p [] absent = refl
absentCount p (q ∷ qs) absent with p ≟ q
... | yes refl = ⊥-elim (absent here)
... | no apart rewrite V.markApart p q apart
  | absentCount p qs (λ ix → absent (there ix)) = refl

module CoordinateAtlas (primeAt : Nat → Nat)
  (isPrime : (i : Nat) → P.Prime (primeAt i))
  (injective : (i j : Nat) → primeAt i ≡ primeAt j → i ≡ j) where

  factorsAt : List Nat → List Nat
  factorsAt [] = []
  factorsAt (i ∷ is) = primeAt i ∷ factorsAt is

  factorsPrime : (is : List Nat) → All.All P.Prime (factorsAt is)
  factorsPrime [] = All.[]
  factorsPrime (i ∷ is) = All._∷_ (isPrime i) (factorsPrime is)

  preimage : (is : List Nat) {p : Nat} → Member p (factorsAt is) →
    Σ Nat (λ i → Member i is × (primeAt i ≡ p))
  preimage [] ()
  preimage (i ∷ is) here = i , (here , refl)
  preimage (i ∷ is) (there ix) with preimage is ix
  ... | j , (member , eq) = j , (there member , eq)

  separated : (ds ns : List Nat) →
    ((i : Nat) → Member i ds → Member i ns → ⊥) →
    (p : Nat) → 0 < V.count p (factorsAt ds) →
    V.count p (factorsAt ns) ≡ zero
  separated ds ns apart p positive = absentCount p (factorsAt ns) impossible
    where
    impossible : Member p (factorsAt ns) → ⊥
    impossible member with preimage ds (positiveMember p (factorsAt ds) positive)
                           | preimage ns member
    ... | i , (di , pi) | j , (nj , pj) =
      apart i di (subst (λ k → Member k ns)
        (sym (injective i j (trans pi (sym pj)))) nj)

  emittedRule : (ds ns : List Nat) →
    ((i : Nat) → Member i ds → Member i ns → ⊥) → Rule
  emittedRule ds ns apart = rule (factorsAt ds) (factorsAt ns)
    (factorsPrime ds) (factorsPrime ns) (separated ds ns apart)

  -- Instantiates the arbitrary finite prime theorem on the actual
  -- denominator/numerator coordinate supports, including controls.
  emittedExact : (ds ns : List Nat)
    (apart : (i : Nat) → Member i ds → Member i ns → ⊥) (s : State) →
    literalTry (emittedRule ds ns apart) (raw s) ≡
    mapRaw (nativeTry (emittedRule ds ns apart) s)
  emittedExact ds ns apart = tryExact (emittedRule ds ns apart)


-- Exactly the native graph_fractran_literal.hpp coordinate layout:
-- control q uses coordinate q; lane l uses controls + l.
-- A distinct target and disjoint lane polarities are sufficient to
-- prevent all cross-control, cross-lane and same-lane cancellation.
module ControlAndLanes (controls : Nat) where
  laneCoordinates : List Nat → List Nat
  laneCoordinates [] = []
  laneCoordinates (l ∷ ls) = (controls + l) ∷ laneCoordinates ls

  lanePreimage : (ls : List Nat) {p : Nat} → Member p (laneCoordinates ls) →
    Σ Nat (λ l → Member l ls × (controls + l ≡ p))
  lanePreimage [] ()
  lanePreimage (l ∷ ls) here = l , (here , refl)
  lanePreimage (l ∷ ls) (there ix) with lanePreimage ls ix
  ... | j , (member , eq) = j , (there member , eq)

  controlNotLane : (q : Nat) → q < controls →
    (ls : List Nat) → Member q (laneCoordinates ls) → ⊥
  controlNotLane q below ls member with lanePreimage ls member
  ... | l , (ix , eq) =
    <⇒≱ below (subst (controls ≤_) eq (m≤m+n controls l))

  splitMember : ∀ {p q : Nat} {ls : List Nat} →
    Member p (q ∷ ls) → (p ≡ q) ⊎ Member p ls
  splitMember here = inj₁ refl
  splitMember (there ix) = inj₂ ix

  cancelOffset : (n : Nat) {i j : Nat} → n + i ≡ n + j → i ≡ j
  cancelOffset zero eq = eq
  cancelOffset (suc n) eq = cancelOffset n (suc-injective eq)

  separate : (q t : Nat) → q < controls → t < controls →
    (q ≡ t → ⊥) → (ds ns : List Nat) →
    ((l : Nat) → Member l ds → Member l ns → ⊥) →
    (p : Nat) → Member p (q ∷ laneCoordinates ds) →
    Member p (t ∷ laneCoordinates ns) → ⊥
  separate q t qBound tBound distinct ds ns apart p denMem numMem
    with splitMember denMem | splitMember numMem
  ... | inj₁ refl | inj₁ eq = distinct eq
  ... | inj₁ refl | inj₂ ix = controlNotLane q qBound ns ix
  ... | inj₂ ix | inj₁ refl = controlNotLane t tBound ds ix
  ... | inj₂ di | inj₂ ni with lanePreimage ds di | lanePreimage ns ni
  ...   | i , (im , ie) | j , (jm , je) =
    apart i im (subst (λ l → Member l ns)
      (sym (cancelOffset controls (trans ie (sym je)))) jm)

  -- Constructively available certified atlas; the production trial
  -- division atlas may use other prime values with the same proof.
  module Canonical = CoordinateAtlas Atlas.primeAt Atlas.primeAtPrime Atlas.primeAtInjective

  emit : (q t : Nat) → q < controls → t < controls →
    (q ≡ t → ⊥) → (ds ns : List Nat) →
    ((l : Nat) → Member l ds → Member l ns → ⊥) → Rule
  emit q t qb tb distinct ds ns apart =
    Canonical.emittedRule (q ∷ laneCoordinates ds) (t ∷ laneCoordinates ns)
      (separate q t qb tb distinct ds ns apart)
