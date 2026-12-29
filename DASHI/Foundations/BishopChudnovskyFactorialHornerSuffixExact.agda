module DASHI.Foundations.BishopChudnovskyFactorialHornerSuffixExact where

-- Source-written; kernel pending. Integer factorial numerator chart.
-- Classical Chudnovsky factorial coefficients; DASHI retained suffix
-- geometry. No claim about real decimal normality or source equality
-- until the original projective cross-ratio proof is accepted.

open import Agda.Builtin.Nat using (Nat; zero; suc)
import Data.Nat.Base as N
import Data.Nat.Properties as NP
import Data.Nat.Combinatorics as Comb
import DASHI.Foundations.BishopChudnovskyFactorialSourceExact as F
open import Data.Integer.Base using (ℤ; +_; _+_; _*_; -_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; sym; trans)
open import Data.Integer.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; con; _:=_)

C : ℤ
C = + 262537412640768000

unit : ℤ
unit = + 262537412640768

-- (6i)! / ((3i)! (i!)³) in a finite Nat product of binomials.
multinomial : Nat → Nat
multinomial i =
  ((6 N.* i) Comb.C (3 N.* i)) N.*
  (((3 N.* i) Comb.C i) N.* ((2 N.* i) Comb.C i))

sign : Nat → ℤ
sign = F.sign

term : Nat → ℤ
term i = sign i * (+ multinomial i) *
  (+ (13591409 N.+ 545140134 N.* i))

pow : ℤ → Nat → ℤ
pow c zero = + 1
pow c (suc r) = c * pow c r

advance : ℤ → Nat → Nat → ℤ
advance x k zero = x
advance x k (suc r) = C * advance x k r + term (k N.+ r)

H : Nat → ℤ
H n = advance (+ 0) zero n

affine : ∀ x k r →
  advance x k r ≡ pow C r * x + advance (+ 0) k r
affine x k zero =
  solve 1 (λ x → x := con (+ 1) :* x :+ con (+ 0)) refl x
affine x k (suc r) =
  trans (cong (λ a → C * a + term (k N.+ r)) (affine x k r))
    (solve 5 (λ c p x y t →
      c :* (p :* x :+ y) :+ t :=
      (c :* p) :* x :+ (c :* y :+ t))
      refl C (pow C r) x (advance (+ 0) k r) (term (k N.+ r)))

splice : ∀ x k n r →
  advance x k (n N.+ r) ≡ advance (advance x k n) (k N.+ n) r
splice x k n zero rewrite NP.+-identityʳ n = refl
splice x k n (suc r) rewrite NP.+-suc n r =
  cong₂ _+_ (cong (C *_) (splice x k n r))
    (cong term (sym (NP.+-assoc k n r)))

powerProduct : ∀ a b r → pow (a * b) r ≡ pow a r * pow b r
powerProduct a b zero = refl
powerProduct a b (suc r) =
  trans (cong ((a * b) *_) (powerProduct a b r))
    (solve 4 (λ a b x y → (a :* b) :* (x :* y) :=
      (a :* x) :* (b :* y)) refl a b (pow a r) (pow b r))

-- Exact witness of congruence, rather than a modular inverse of a
-- nonunit. 1000^r divides the contribution from the discarded prefix.
suffixExact : ∀ n r →
  H (n N.+ r) ≡
  pow (+ 1000) r * (pow unit r * H n) + advance (+ 0) n r
suffixExact n r =
  trans (splice (+ 0) zero n r)
    (trans (affine (H n) n r)
      (trans (cong (λ p → p * H n + advance (+ 0) n r)
        (powerProduct (+ 1000) unit r))
        (solve 4 (λ a b x y → (a :* b) :* x :+ y :=
          a :* (b :* x) :+ y)
          refl (pow (+ 1000) r) (pow unit r) (H n) (advance (+ 0) n r))))
