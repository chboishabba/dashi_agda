module DASHI.Foundations.Paper9SPVNTTRootFactorCoverExact where

-- Johl Brown / DASHI. Compact factor certificate: check only maximal
-- proper divisors n/p. No assumption of full-period discrimination.
open import DASHI.Core.Prelude
open import Data.Nat.Primality using (Prime; euclidsLemma)
open import Data.Nat.Divisibility using (_∣_; divides)
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; con; _:=_)
import DASHI.Foundations.Paper9SPVNTTArbitraryPeriodExact as Period

data Factors : Nat → Set where
  unit : Factors 1
  factor : ∀ {p n} → Prime (suc p) → Factors n → Factors (suc p * n)

data Cofactor : ∀ {n} → Factors n → Nat → Set where
  head : ∀ {p n} {pr : Prime (suc p)} {fs : Factors n} →
    Cofactor (factor pr fs) n
  tail : ∀ {p n m} {pr : Prime (suc p)} {fs : Factors n} →
    Cofactor fs m → Cofactor (factor pr fs) (suc p * m)

moveLeft : ∀ p r g → (r * p) * g ≡ p * (r * g)
moveLeft p r g = solve 3 (λ p r g → (r :* p) :* g := p :* (r :* g)) refl p r g

moveRight : ∀ p q r → q * (r * p) ≡ p * (q * r)
moveRight p q r = solve 3 (λ p q r → q :* (r :* p) := p :* (q :* r)) refl p q r

zeroNotPositive : zero < zero → ⊥
zeroNotPositive ()

-- Descend through the actual certified factor list. A prime factor of
-- q*g divides q or g. In the latter case cancel it from g and n.
cover : ∀ {n} (fs : Factors n) g q → n ≡ q * g →
  zero < g → g < n → Σ Nat (λ m → Cofactor fs m × Period.Multiple g m)
cover unit zero q eq () bound
cover unit (suc g) q eq positive (s≤s ())
cover (factor {p} {n} pr fs) g q eq positive bound with
  euclidsLemma q g pr (divides n (trans (sym eq) (*-comm (suc p) n)))
... | inj₁ (divides r qr) =
  n , head , (r ,
    *-cancelˡ-≡ n (r * g) (suc p)
      (trans eq (trans (cong (_* g) qr) (moveLeft (suc p) r g))))
... | inj₂ (divides zero gr) =
  ⊥-elim (zeroNotPositive (subst (zero <_) gr positive))
... | inj₂ (divides (suc r) gr) with
  cover fs (suc r) q
    (*-cancelˡ-≡ n (q * suc r) (suc p)
      (trans eq (trans (cong (q *_) gr) (moveRight (suc p) q (suc r)))))
    (s≤s z≤n)
    (*-cancelˡ-< (suc p) (suc r) n
      (subst (_< suc p * n) (trans gr (*-comm (suc r) (suc p))) bound))
...   | m , witness , (t , mt) =
  suc p * m , tail witness , (t ,
    trans (cong (suc p *_) mt)
      (trans (sym (moveRight (suc p) t (suc r))) (cong (t *_) (sym gr))))

module Character (pPred : Nat) (prime : Prime (suc (suc pPred))) where
  module P = Period.Character pPred prime
  module F = P.F
  module N = P.N

  CofactorWords : ∀ {n} → Factors n → F.Residue → Set
  CofactorWords fs w = ∀ m → Cofactor fs m → N.pow w m ≡ F.oneR → ⊥

  -- The compact certificate can be assembled by head/tail, with binary
  -- word comparisons at the original n/p exponents.
  cofactorCases : ∀ {n p} {pr : Prime (suc p)} {fs : Factors n} {w} →
    (N.pow w n ≡ F.oneR → ⊥) →
    (∀ m → Cofactor fs m → N.pow w (suc p * m) ≡ F.oneR → ⊥) →
    CofactorWords (factor pr fs) w
  cofactorCases h t ._ head = h
  cofactorCases h t ._ (tail v) = t _ v

  properWords : ∀ {n} (fs : Factors n) w →
    CofactorWords fs w → P.ProperDivisorWords n w
  properWords fs w excluded g q eq pos bound period with cover fs g q eq pos bound
  ... | m , cf , (t , mt) =
    excluded m cf
      (trans (cong (N.pow w) (trans mt (*-comm t g)))
        (trans (sym (N.powIter w g t))
          (trans (cong (λ x → N.pow x t) period) (N.powOne t))))

  exactOrder : ∀ d (fs : Factors (suc d)) w →
    N.pow w (suc d) ≡ F.oneR → CofactorWords fs w →
    ∀ k → (k ≡ zero → ⊥) → k < suc d → N.pow w k ≡ F.oneR → ⊥
  exactOrder d fs w full excluded = P.separate d w full (properWords fs w excluded)
