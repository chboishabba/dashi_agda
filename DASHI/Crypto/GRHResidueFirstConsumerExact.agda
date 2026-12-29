module DASHI.Crypto.GRHResidueFirstConsumerExact where

-- Johl Brown / DASHI: consumer-specific acquisition on the original
-- public prime predicate. Classical congruence filtering; stdlib owners
-- retained. No GRH, cryptographic key generation or complexity premise.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.List using (List; []; _∷_)
open import Data.Empty using (⊥-elim)
open import Data.Product using (_,_)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (cong)
import Data.Nat.Properties as N
import Data.Nat.Primality as NP
open import DASHI.Foundations.Base369Nat using (_%_)
import DASHI.Analysis.PrimeCountingFunction as P
import DASHI.Crypto.GRHPublicPrimeConsumerExact as G

residueFirst? : (q a n : Nat) → Dec (G.PublicPrimeAt q a n)
residueFirst? q a n with N._≟_ (n % suc q) (a % suc q)
... | no reject = no (λ { (_ , residue) → reject residue })
... | yes residue with NP.prime? n
...   | yes prime = yes (prime , residue)
...   | no reject = no (λ { (prime , _) → reject prime })

predicate : Nat → Nat → P.PrimePredicate
predicate q a = record { Prime = G.PublicPrimeAt q a ; prime? = residueFirst? q a }

-- Generic decision-order invariance for the *same* proposition.
indicatorSame : (A B : P.PrimePredicate) →
  (∀ n → P.PrimePredicate.Prime A n → P.PrimePredicate.Prime B n) →
  (∀ n → P.PrimePredicate.Prime B n → P.PrimePredicate.Prime A n) →
  ∀ n → P.primeIndicator A n ≡ P.primeIndicator B n
indicatorSame A B forward backward n
  with P.PrimePredicate.prime? A n | P.PrimePredicate.prime? B n
... | yes _ | yes _ = refl
... | no _ | no _ = refl
... | yes p | no reject = ⊥-elim (reject (forward n p))
... | no reject | yes p = ⊥-elim (reject (backward n p))

countExact : (q a x : Nat) →
  P.primeCountLE (predicate q a) x ≡ G.publicPrimeCount q a x
countExact q a zero = refl
countExact q a (suc zero) = refl
countExact q a (suc (suc x))
  rewrite indicatorSame (predicate q a) (G.publicPredicate q a)
    (λ _ p → p) (λ _ p → p) (suc (suc x))
  | countExact q a (suc x) = refl

listExact : (q a x : Nat) →
  P.primesUpTo (predicate q a) x ≡ G.publicPrimesUpTo q a x
listExact q a zero = refl
listExact q a (suc zero) = refl
listExact q a (suc (suc x))
  with residueFirst? q a (suc (suc x)) | G.publicPrimeAt? q a (suc (suc x))
... | yes _ | yes _ = cong (λ xs → suc (suc x) ∷ xs) (listExact q a (suc x))
... | no _ | no _ = listExact q a (suc x)
... | yes p | no reject = ⊥-elim (reject p)
... | no reject | yes p = ⊥-elim (reject p)
