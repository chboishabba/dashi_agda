module DASHI.Crypto.GRHPublicPrimeConsumerExact where

-- Public parameter arithmetic only. Reuse the original proof-bearing
-- prime counter, concrete Nat primality and native modulo operation.
-- Like TwinPrimeCertifiedEnumeratorExact, refine the existing predicate.
-- No GRH premise is instantiated here; no key generation distribution,
-- secret recovery, efficient search, or cryptographic security theorem.
-- Source-written: native Agda elaboration is pending.

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.List using (List)
open import Data.Nat.Base using (_≤_; z≤n; s≤s)
import Data.Nat.Properties as NatP
open import Data.Nat.Primality as NP using (Prime; prime?)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product using (_×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (cong)
open import DASHI.Foundations.Base369Nat using (_%_; nonZero)
import DASHI.Analysis.PrimeCountingFunction as P

-- q indexes the strictly positive modulus suc q. The residue argument
-- is normalized with the original native remainder, including modulus 1.
PublicPrimeAt : Nat → Nat → Nat → Set
PublicPrimeAt q a p =
  Prime p × (p % (suc q) ≡ a % (suc q))

publicPrimeAt? : (q a p : Nat) → Dec (PublicPrimeAt q a p)
publicPrimeAt? q a p
  with NP.prime? p | NatP._≟_ (p % (suc q)) (a % (suc q))
... | yes prime | yes residue = yes (prime , residue)
... | no reject | _ = no (λ { (prime , residue) → reject prime })
... | yes _ | no reject = no (λ { (prime , residue) → reject residue })

publicPredicate : Nat → Nat → P.PrimePredicate
publicPredicate q a = record
  { Prime = PublicPrimeAt q a
  ; prime? = publicPrimeAt? q a
  }

publicPrimeCount : Nat → Nat → Nat → Nat
publicPrimeCount q a = P.primeCountLE (publicPredicate q a)

publicPrimesUpTo : Nat → Nat → Nat → List Nat
publicPrimesUpTo q a = P.primesUpTo (publicPredicate q a)

publicCountExact : (q a x : Nat) →
  P.listLength (publicPrimesUpTo q a x) ≡ publicPrimeCount q a x
publicCountExact q a = P.primeListCountExact (publicPredicate q a)

record BoundedPublicPrime (q a x : Nat) : Set where
  constructor certified
  field
    value : Nat
    actualPrime : Prime value
    sameResidue : value % (suc q) ≡ a % (suc q)
    atLeastTwo : 2 ≤ value
    atMostCutoff : value ≤ x

widen≤ : ∀ {m n} → m ≤ n → m ≤ suc n
widen≤ z≤n = z≤n
widen≤ (s≤s proof) = s≤s (widen≤ proof)

widen : ∀ {q a x} → BoundedPublicPrime q a x →
  BoundedPublicPrime q a (suc x)
widen (certified p prime residue lower upper) =
  certified p prime residue lower (widen≤ upper)

-- Actual recursive witness, rather than existence asserted from a label.
-- This is bounded finite enumeration, NOT a polynomial bit-cost claim.
countHasWitness : (q a x : Nat) →
  (publicPrimeCount q a x ≡ zero → ⊥) → BoundedPublicPrime q a x
countHasWitness q a zero nonempty = ⊥-elim (nonempty refl)
countHasWitness q a (suc zero) nonempty = ⊥-elim (nonempty refl)
countHasWitness q a (suc (suc x)) nonempty
  with publicPrimeAt? q a (suc (suc x))
... | yes (prime , residue) =
  certified (suc (suc x)) prime residue (s≤s (s≤s z≤n)) NatP.≤-refl
... | no _ = widen (countHasWitness q a (suc x) nonempty)

-- Reverse direction: a genuine bounded prime forces the SAME count to
-- be nonzero. Split the actual upper bound at its final integer.
dropOrEqual : ∀ {p n} → p ≤ suc n → (p ≡ suc n) ⊎ (p ≤ n)
dropOrEqual {zero} z≤n = inj₂ z≤n
dropOrEqual {suc p} {zero} (s≤s z≤n) = inj₁ refl
dropOrEqual {suc p} {suc n} (s≤s upper) with dropOrEqual upper
... | inj₁ eq = inj₁ (cong suc eq)
... | inj₂ below = inj₂ (s≤s below)

witnessCountNonzero : (q a x : Nat) → BoundedPublicPrime q a x →
  publicPrimeCount q a x ≡ zero → ⊥
witnessCountNonzero q a x (certified zero _ _ () _)
witnessCountNonzero q a x (certified (suc zero) _ _ (s≤s ()) _)
witnessCountNonzero q a zero (certified (suc (suc p)) _ _ _ ())
witnessCountNonzero q a (suc zero)
  (certified (suc (suc p)) _ _ _ (s≤s ()))
witnessCountNonzero q a (suc (suc x))
  (certified (suc (suc p)) prime residue lower upper)
  with publicPrimeAt? q a (suc (suc x))
... | yes _ = λ ()
... | no reject with dropOrEqual upper
...   | inj₁ refl = ⊥-elim (reject (prime , residue))
...   | inj₂ below = witnessCountNonzero q a (suc x)
    (certified (suc (suc p)) prime residue lower below)

-- Only the same-count positivity premise can enter countHasWitness.
-- An external analytic theorem must separately prove that premise for
-- this literal predicate, modulus, residue and cutoff. In particular
-- positive von Mangoldt mass can consist solely of proper prime powers.

------------------------------------------------------------------------
-- Shared arithmetic recurrence; the Lean publicCount uses exactly this
-- selected-prime indicator and starts at zero (1 is nonprime).
-- The stdlib remainder and Base369Nat are both mod-helper at suc q.
------------------------------------------------------------------------

import Data.Nat.DivMod as Div
open import Agda.Builtin.Nat using (_+_)

nativeRemainderAgreement : (q n : Nat) →
  n % suc q ≡ Div._%_ n (suc q)
nativeRemainderAgreement q n = refl

publicCountRecurrence : (q a n : Nat) →
  publicPrimeCount q a (suc (suc n)) ≡
    P.primeIndicator (publicPredicate q a) (suc (suc n))
    + publicPrimeCount q a (suc n)
publicCountRecurrence q a = P.primeCountStep (publicPredicate q a)

publicCountSelectedStep : (q a n : Nat) →
  PublicPrimeAt q a (suc (suc n)) →
  publicPrimeCount q a (suc (suc n)) ≡ suc (publicPrimeCount q a (suc n))
publicCountSelectedStep q a = P.primeCountAtPrime (publicPredicate q a)

publicCountRejectedStep : (q a n : Nat) →
  (PublicPrimeAt q a (suc (suc n)) → ⊥) →
  publicPrimeCount q a (suc (suc n)) ≡ publicPrimeCount q a (suc n)
publicCountRejectedStep q a = P.primeCountAtNonprime (publicPredicate q a)


------------------------------------------------------------------------
-- Public RSA exponent, same native counter. This is a public arithmetic
-- parameter check; it is NOT a generator for RSA private primes, a source
-- of random key material, or a producer of factors of publicModulus.
------------------------------------------------------------------------

import DASHI.Crypto.RSAArithmeticCore as RSA

rsaExponentClassCount : RSA.RSAPublicState → Nat → Nat → Nat
rsaExponentClassCount (RSA.mkRSAPublicState _ _ zero _ _) a x = zero
rsaExponentClassCount (RSA.mkRSAPublicState _ _ (suc q) _ _) a x =
  publicPrimeCount q a x

RSAExponentClassPrime : RSA.RSAPublicState → Nat → Nat → Set
RSAExponentClassPrime (RSA.mkRSAPublicState _ _ zero _ _) a x = ⊥
RSAExponentClassPrime (RSA.mkRSAPublicState _ _ (suc q) _ _) a x =
  BoundedPublicPrime q a x

-- Consume the actual public exponent, not a detached modulus chosen by a
-- caller. Zero exponent is refused; positive exponent alone is not a key
-- validity assertion.
rsaExponentClassHasWitness : (s : RSA.RSAPublicState) (a x : Nat) →
  (rsaExponentClassCount s a x ≡ zero → ⊥) →
  RSAExponentClassPrime s a x
rsaExponentClassHasWitness (RSA.mkRSAPublicState _ _ zero _ _) a x h =
  ⊥-elim (h refl)
rsaExponentClassHasWitness (RSA.mkRSAPublicState _ _ (suc q) _ _) a x h =
  countHasWitness q a x h

rsaExponentClassWitnessNonzero : (s : RSA.RSAPublicState) (a x : Nat) →
  RSAExponentClassPrime s a x → rsaExponentClassCount s a x ≡ zero → ⊥
rsaExponentClassWitnessNonzero (RSA.mkRSAPublicState _ _ zero _ _) a x ()
rsaExponentClassWitnessNonzero (RSA.mkRSAPublicState _ _ (suc q) _ _) a x w =
  witnessCountNonzero q a x w
