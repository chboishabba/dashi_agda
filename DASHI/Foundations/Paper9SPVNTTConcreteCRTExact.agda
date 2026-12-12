module DASHI.Foundations.Paper9SPVNTTConcreteCRTExact where

-- Literal two-prime reconstruction used by limb_ntt_crt_group_u32.
open import DASHI.Core.Prelude
open import Data.Nat.DivMod using (_%_; m%n<n; m<n⇒m%n≡m; [m+kn]%n≡m%n)
open import Relation.Nullary using (yes; no)
open import Relation.Nullary.Decidable using (from-yes)
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; con; _:=_)
import DASHI.NumberTheory.Collatz.SyracuseNatModCongruenceExact as M
import DASHI.Foundations.Paper9SPVNTTCRTExact as C
open C using (p0; p1)

inverse : Nat
inverse = 669690699

inverseExact : (p0 * inverse) % p1 ≡ 1 % p1
inverseExact = refl

diff : Nat → Nat → Nat
diff a b with a ≤? b
... | yes _ = b ∸ a
... | no _ = (b + p1) ∸ a

diffCong : ∀ a b → a < p0 → (a + diff a b) % p1 ≡ b % p1
diffCong a b bound with a ≤? b
... | yes le = cong (_% p1) (m+[n∸m]≡n le)
... | no _ =
  trans (cong (_% p1) (m+[n∸m]≡n (≤-trans (<⇒≤ bound)
    (≤-trans (p0≤p1) (m≤n+m p1 b)))))
    (trans (cong (_% p1) (cong (b +_) (sym (*-identityˡ p1))))
      ([m+kn]%n≡m%n b 1 p1))
  where
  p0≤p1 : p0 ≤ p1
  p0≤p1 = from-yes (p0 ≤? p1)

lift : Nat → Nat → Nat
lift a b = a + p0 * ((diff a b * inverse) % p1)

lane0 : ∀ a b → a < p0 → lift a b % p0 ≡ a
lane0 a b bound =
  trans (cong (_% p0) (cong (a +_) (*-comm p0 ((diff a b * inverse) % p1))))
    (trans ([m+kn]%n≡m%n a ((diff a b * inverse) % p1) p0)
      (m<n⇒m%n≡m bound))

lane1 : ∀ a b → a < p0 → b < p1 → lift a b % p1 ≡ b
lane1 a b ab bb =
  trans (M.addCongruence {modulus = p1} refl scaled)
    (trans (diffCong a b ab) (m<n⇒m%n≡m bb))
  where
  reduced : ((diff a b * inverse) % p1) % p1 ≡ (diff a b * inverse) % p1
  reduced = m<n⇒m%n≡m (m%n<n (diff a b * inverse) p1)

  scaled : (p0 * ((diff a b * inverse) % p1)) % p1 ≡ diff a b % p1
  scaled =
    trans (M.mulCongruence {modulus = p1} refl reduced)
      (trans (cong (_% p1)
        (solve 3 (λ p d i → p :* (d :* i) := d :* (p :* i)) refl p0 (diff a b) inverse))
        (trans (M.mulCongruence {modulus = p1} refl inverseExact)
          (cong (_% p1) (*-identityʳ (diff a b)))))

-- The lift fits the CRT product. Each physical u32 limb pair must
-- encode this value; canonical residue and coefficient bounds are
-- checked independently before normalization.
liftBound : ∀ a b → a < p0 → lift a b < p0 * p1
liftBound a b ab =
  <-≤-trans (+-mono-<-≤ ab ≤-refl)
    (subst (λ v → p0 + p0 * ((diff a b * inverse) % p1) ≤ v)
      (*-comm p1 p0)
      (subst (_≤ p1 * p0)
        (sym (solve 2 (λ a h → a :+ a :* h := (con 1 :+ h) :* a)
          refl p0 ((diff a b * inverse) % p1)))
        (*-monoˡ-≤ p0 (m%n<n (diff a b * inverse) p1))))

exact : ∀ a b x → a < p0 → b < p1 → x < p0 * p1 →
  x % p0 ≡ a → x % p1 ≡ b → lift a b ≡ x
exact a b x ab bb xb e₀ e₁ =
  C.coefficientUnique (lift a b) x (liftBound a b ab) xb
    (trans (lane0 a b ab) (sym e₀)) (trans (lane1 a b ab bb) (sym e₁))
