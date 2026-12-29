module DASHI.Arithmetic.MonsterCRTExactDivisionLift where

-- Classical Euclidean division and CRT; Conway FRACTRAN.
-- JMD Monster-CRT codec is the external finite fixture.
-- Reuses the original consumer sufficiency relation and stdlib DivMod,
-- following X369RadixHistoryExact. No prime-specific or finite-depth premise.
-- Kernel acceptance pending.

open import Agda.Builtin.Nat using (Nat; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_)
open import Data.Nat.DivMod using
  (_/_; _%_; [m+kn]%n≡m%n; m%n<n; m<n⇒m%n≡m;
   m*n/n≡m; m≡m%n+[m/n]*n)
import Data.Nat.Properties as N
open import Relation.Binary.PropositionalEquality using (cong; trans; sym)
import DASHI.Core.ConsumerIndexedResidualRefinementExact as R

-- q and d encode positive modulus suc q and positive divisor suc d.
-- x is the quotient; x * suc d is the admitted divisible source.
scaledRemainder :
  (x q d : Nat) →
  ((x * suc d) % (suc q * suc d)) ≡ (x % suc q) * suc d
scaledRemainder x q d =
  trans
    (cong (λ z → (z * suc d) % (suc q * suc d))
      (m≡m%n+[m/n]*n x (suc q)))
    (trans
      (cong (λ z → z % (suc q * suc d))
        (N.*-distribʳ-+ (suc d) (x % suc q) ((x / suc q) * suc q)))
      (trans
        (cong (λ z → (((x % suc q) * suc d) + z) % (suc q * suc d))
          (N.*-assoc (x / suc q) (suc q) (suc d)))
        (trans
          ([m+kn]%n≡m%n ((x % suc q) * suc d) (x / suc q)
            (suc q * suc d))
          (m<n⇒m%n≡m
            (N.*-monoʳ-< (suc d) (m%n<n x (suc q)))))))

divisionLiftReadout :
  (x q d : Nat) →
  (((x * suc d) % (suc q * suc d)) / suc d) ≡ x % suc q
divisionLiftReadout x q d =
  trans (cong (λ z → z / suc d) (scaledRemainder x q d))
    (m*n/n≡m (x % suc q) (suc d))

liftedConsumerSufficient :
  (q d : Nat) →
  R.ConsumerSufficient
    (λ x → (x * suc d) % (suc q * suc d))
    (λ x → x % suc q)
liftedConsumerSufficient q d x y same =
  trans (sym (divisionLiftReadout x q d))
    (trans (cong (λ z → z / suc d) same)
      (divisionLiftReadout y q d))
