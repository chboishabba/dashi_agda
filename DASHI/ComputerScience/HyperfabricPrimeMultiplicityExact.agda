module DASHI.ComputerScience.HyperfabricPrimeMultiplicityExact where

-- Exact finite prime multiplicities from the existing constructive
-- factorisation uniqueness theorem. A valuation is an observer of the
-- product, not a fuel-bounded approximation or a fixed SSP dictionary.
-- Classical fundamental theorem of arithmetic; Agda stdlib factorise
-- and factorisationUnique; DASHI application weld.

open import DASHI.Core.Prelude
open import Data.Nat.Base using (NonZero; ≢-nonZero)
open import Data.Nat.Divisibility using (_∣_; m∣n⇒n≡m*quotient)
import Data.Nat.Primality as P
import Data.Nat.Primality.Factorisation as Fact
import Data.Nat.ListAction as Prod
import Data.List.Relation.Unary.All as All
import Data.List.Relation.Binary.Permutation.Propositional as Perm
import DASHI.ComputerScience.HyperfabricFractranCompilerExact as F
import DASHI.ComputerScience.HyperfabricFreshPrimeAtlasExact as Atlas

append : List Nat → List Nat → List Nat
append [] ys = ys
append (x ∷ xs) ys = x ∷ append xs ys

repeat : Nat → Nat → List Nat
repeat p zero = []
repeat p (suc n) = p ∷ repeat p n

mark : Nat → Nat → Nat
mark p q = F.bit (F.natEq p q)

markSelf : (p : Nat) → mark p p ≡ 1
markSelf p rewrite F.natRefl p = refl

markApart : (p q : Nat) → (p ≡ q → ⊥) → mark p q ≡ zero
markApart p q apart with F.natEq p q in eq
... | true = ⊥-elim (apart (F.natSound eq))
... | false = refl

markPositive : (p q : Nat) → 1 ≤ mark p q → p ≡ q
markPositive p q h with F.natEq p q in eq
... | true = F.natSound eq
... | false with h
...   | ()

count : Nat → List Nat → Nat
count p [] = zero
count p (q ∷ qs) = mark p q + count p qs

countAppend : (p : Nat) (xs ys : List Nat) →
  count p (append xs ys) ≡ count p xs + count p ys
countAppend p [] ys = refl
countAppend p (x ∷ xs) ys
  rewrite countAppend p xs ys | +-assoc (mark p x) (count p xs) (count p ys) = refl

countRepeatSelf : (p n : Nat) → count p (repeat p n) ≡ n
countRepeatSelf p zero = refl
countRepeatSelf p (suc n) rewrite markSelf p | countRepeatSelf p n = refl

countRepeatApart : (p q n : Nat) → (p ≡ q → ⊥) → count p (repeat q n) ≡ zero
countRepeatApart p q zero apart = refl
countRepeatApart p q (suc n) apart rewrite markApart p q apart | countRepeatApart p q n apart = refl

countPerm : (p : Nat) → ∀ {xs ys} → Perm._↭_ xs ys → count p xs ≡ count p ys
countPerm p Perm.refl = refl
countPerm p (Perm.prep x eq) = cong (mark p x +_) (countPerm p eq)
countPerm p (Perm.swap x y eq) =
  trans (cong (λ n → mark p x + (mark p y + n)) (countPerm p eq))
    (swapCounts (mark p x) (mark p y) _)
  where
  swapCounts : (a b c : Nat) → a + (b + c) ≡ b + (a + c)
  swapCounts a b c = trans (sym (+-assoc a b c))
    (trans (cong (_+ c) (+-comm a b)) (+-assoc b a c))
countPerm p (Perm.trans x y) = trans (countPerm p x) (countPerm p y)

productAppend : (xs ys : List Nat) →
  Prod.product (append xs ys) ≡ Prod.product xs * Prod.product ys
productAppend [] ys = sym (*-identityˡ (Prod.product ys))
productAppend (x ∷ xs) ys
  rewrite productAppend xs ys | *-assoc x (Prod.product xs) (Prod.product ys) = refl

allAppend : ∀ {xs ys} → All.All P.Prime xs → All.All P.Prime ys →
  All.All P.Prime (append xs ys)
allAppend All.[] ys = ys
allAppend (All._∷_ x xs) ys = All._∷_ x (allAppend xs ys)

allRepeat : (p n : Nat) → P.Prime p → All.All P.Prime (repeat p n)
allRepeat p zero pr = All.[]
allRepeat p (suc n) pr = All._∷_ pr (allRepeat p n pr)

productNonzero : (xs : List Nat) → All.All P.Prime xs → Prod.product xs ≡ zero → ⊥
productNonzero [] All.[] ()
productNonzero (x ∷ xs) (All._∷_ pr prs) eq
  with m*n≡0⇒m≡0∨n≡0 x eq
... | inj₁ bad = Atlas.primeNonzero pr bad
... | inj₂ bad = productNonzero xs prs bad

-- Two certified lists with the same integer product have the same
-- multiplicity at EVERY arithmetic prime (indeed every Nat query).
sameProductCount : (p : Nat) (xs ys : List Nat) →
  All.All P.Prime xs → All.All P.Prime ys →
  Prod.product xs ≡ Prod.product ys → count p xs ≡ count p ys
sameProductCount p xs ys px py eq = countPerm p
  (Fact.factorisationUnique
    (record { factors = xs ; isFactorisation = refl ; factorsPrime = px })
    (record { factors = ys ; isFactorisation = eq ; factorsPrime = py }))

-- Divisibility implies componentwise valuation order. The quotient is
-- itself factorised constructively, and its multiplicity is retained.
dividesCount : (p : Nat) (xs ys : List Nat) →
  All.All P.Prime xs → All.All P.Prime ys →
  Prod.product xs ∣ Prod.product ys → count p xs ≤ count p ys
dividesCount p xs ys px py div =
  subst (count p xs ≤_) (sym totalCount)
    (m≤m+n (count p xs) (count p qs))
  where
  q : Nat
  q = _∣_.quotient div

  equation : Prod.product ys ≡ Prod.product xs * q
  equation = m∣n⇒n≡m*quotient div

  qNonzero : q ≡ zero → ⊥
  qNonzero zeroQ = productNonzero ys py
    (trans equation (trans (cong (Prod.product xs *_) zeroQ) (*-zeroʳ (Prod.product xs))))

  fac : Fact.PrimeFactorisation q
  fac = Fact.factorise q {{≢-nonZero qNonzero}}

  qs : List Nat
  qs = Fact.PrimeFactorisation.factors fac

  combined : Prod.product ys ≡ Prod.product (append xs qs)
  combined = trans equation
    (trans (cong (Prod.product xs *_) (Fact.PrimeFactorisation.isFactorisation fac))
      (sym (productAppend xs qs)))

  totalCount : count p ys ≡ count p xs + count p qs
  totalCount = trans
    (sameProductCount p ys (append xs qs) py
      (allAppend px (Fact.PrimeFactorisation.factorsPrime fac)) combined)
    (countAppend p xs qs)
