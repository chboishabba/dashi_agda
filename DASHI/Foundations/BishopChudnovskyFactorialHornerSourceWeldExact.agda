module DASHI.Foundations.BishopChudnovskyFactorialHornerSourceWeldExact where

-- Literal original factorial-prefix weld, not a second analytic source.
-- Source-written; all dependent native kernels remain to be checked.
-- Classical Chudnovsky and finite factorial/binomial identities;
-- DASHI indexed affine chart; JMD architecture separately attributed.

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Nat.Base using (_≤_; _∸_; _!; _^_; NonZero)
import Data.Nat.Properties as NP
import Data.Nat.Combinatorics as Comb
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; con; _:=_)
open import Relation.Binary.PropositionalEquality using (cong; sym; trans; subst)
import Data.Integer.Base as Z
import Data.Integer.Properties as I
import Data.Integer.Solver renaming (module +-*-Solver to ZSolver)
open ZSolver using () renaming
  (solve to zs; _:+_ to _⊕_; _:*_ to _⊗_; con to zk; _:=_ to _⊜_)
import Data.Rational.Unnormalised as Q
import Data.Rational.Unnormalised.Properties as QP
import DASHI.Mathematics.NumberTheory.FiniteBinomialInverseFactorialExact as Bin
import DASHI.Foundations.BishopChudnovskyFactorialSourceExact as F
import DASHI.Foundations.BishopChudnovskyFactorialHornerSuffixExact as H
import DASHI.Foundations.BishopChudnovskyPrefixSemanticsExact as P
import DASHI.Foundations.BishopChudnovskyRationalMidpointExact as CH
import DASHI.Foundations.BishopChudnovskyIndexedEdgeAlgebraExact as E

chooseSplit : ∀ n a b → n ≡ a + b →
  (n Comb.C b) * (b ! * a !) ≡ n !
chooseSplit n a b eq =
  subst (λ k → (n Comb.C b) * (b ! * k !) ≡ n !)
    (trans (cong (_∸ b) eq) (NP.m+n∸n≡m a b))
    (Bin.chooseFactorialProduct
      (subst (b ≤_) (sym eq) (NP.m≤n+m b a)))

part2 : ∀ i → ((2 * i) Comb.C i) * (i ! * i !) ≡ (2 * i) !
part2 i = chooseSplit (2 * i) i i
  (solve 1 (λ i → con 2 :* i := i :+ i) refl i)

part3 : ∀ i → ((3 * i) Comb.C i) * (i ! * (2 * i) !) ≡ (3 * i) !
part3 i = chooseSplit (3 * i) (2 * i) i
  (solve 1 (λ i → con 3 :* i := con 2 :* i :+ i) refl i)

part6 : ∀ i → ((6 * i) Comb.C (3 * i)) * ((3 * i) ! * (3 * i) !) ≡ (6 * i) !
part6 i = chooseSplit (6 * i) (3 * i) (3 * i)
  (solve 1 (λ i → con 6 :* i := con 3 :* i :+ con 3 :* i) refl i)

denPart : Nat → Nat
denPart i = (3 * i) ! * ((i !) ^ 3)

denPartNZ : ∀ i → NonZero (denPart i)
denPartNZ i = P.prodNZ ((3 * i) !) ((i !) ^ 3)
  (NP._!≢0 (3 * i)) (NP.m^n≢0 (i !) 3 {{NP._!≢0 i}})

multinomialFactorial : ∀ i → H.multinomial i * denPart i ≡ (6 * i) !
multinomialFactorial i =
  let a = (6 * i) Comb.C (3 * i)
      b = (3 * i) Comb.C i
      c = (2 * i) Comb.C i
      p = i !
      q = (3 * i) !
  in trans
    (solve 5 (λ a b c p q →
      (a :* (b :* c)) :* (q :* (p :* (p :* (p :* con 1)))) :=
      a :* (q :* (b :* (p :* (c :* (p :* p))))))
      refl a b c p q)
    (trans (cong (λ z → a * (q * (b * (p * z)))) (part2 i))
      (trans (cong (λ z → a * (q * z)) (part3 i)) (part6 i)))

fracCong : ∀ {a b d e} (hd : NonZero d) (he : NonZero e) →
  a ≡ b → d ≡ e → P.frac a d hd Q.≃ P.frac b e he
fracCong hd he refl refl = QP.≃-refl

powNZ : ∀ n → NonZero (CH.C ^ n)
powNZ n = NP.m^n≢0 CH.C n

normalizedTerm : Nat → Q.ℚᵘ
normalizedTerm i =
  P.frac (Z._*_ (F.sign i) (Z.+_ (H.multinomial i))) (CH.C ^ i) (powNZ i)

numeratorWeld : ∀ i →
  Z._*_ (Z._*_ (F.sign i) (Z.+_ (H.multinomial i))) (Z.+_ (denPart i))
  ≡ F.signedNumerator i
numeratorWeld i = trans
  (I.*-assoc (F.sign i) (Z.+_ (H.multinomial i)) (Z.+_ (denPart i)))
  (cong (Z._*_ (F.sign i)) (cong Z.+_ (multinomialFactorial i)))

denominatorWeld : ∀ i → (CH.C ^ i) * denPart i ≡ F.fullDenominator i
denominatorWeld i = solve 3 (λ c p q →
  c :* (q :* p) := (c :* p) :* q)
  refl (CH.C ^ i) ((i !) ^ 3) ((3 * i) !)

termWeld : ∀ i → normalizedTerm i Q.≃ F.factorialTerm i
termWeld i = QP.≃-trans
  (F.scaleFrac (Z._*_ (F.sign i) (Z.+_ (H.multinomial i)))
    (CH.C ^ i) (denPart i) (powNZ i) (denPartNZ i))
  (fracCong (P.prodNZ (CH.C ^ i) (denPart i) (powNZ i) (denPartNZ i))
    (F.fullDenNonZero i) (numeratorWeld i) (denominatorWeld i))

-- Index n denotes a nonempty prefix of length suc n.
normalizedPrefix : Nat → Q.ℚᵘ
normalizedPrefix n = P.frac (H.H (suc n)) (CH.C ^ n) (powNZ n)

powerStep : ∀ n → CH.C ^ suc n ≡ (CH.C ^ n) * CH.C
powerStep n = NP.*-comm CH.C (CH.C ^ n)

weightedTerm : ∀ i → P.frac (H.term i) (CH.C ^ i) (powNZ i)
  Q.≃ (normalizedTerm i Q.* P.weight i)
weightedTerm i = P.fracWeight
  (Z._*_ (F.sign i) (Z.+_ (H.multinomial i))) (E.a i) (CH.C ^ i) (powNZ i)

normalizedStep : ∀ n → normalizedPrefix (suc n) Q.≃
  (normalizedPrefix n Q.+ (normalizedTerm (suc n) Q.* P.weight (suc n)))
normalizedStep n =
  let d = CH.C ^ n
      c = CH.C
      t = H.H (suc n)
      v = H.term (suc n)
      nz = P.prodNZ d c (powNZ n) (powNZ 1)
      num : H.H (suc (suc n)) ≡ Z._+_ (Z._*_ t (Z.+_ c)) v
      num = zs 3 (λ c t v → (c ⊗ t) ⊕ v ⊜ (t ⊗ c) ⊕ v)
        refl (Z.+_ c) t v
  in QP.≃-trans (fracCong (powNZ (suc n)) nz num (powerStep n))
    (QP.≃-trans (P.fracAddEdge t v d c (powNZ n) (powNZ 1))
      (QP.+-cong QP.≃-refl
        (QP.≃-trans (fracCong nz (powNZ (suc n)) refl (sym (powerStep n)))
          (weightedTerm (suc n)))))

prefixWeld : ∀ n → normalizedPrefix n Q.≃ F.factorialPrefix (suc n)
prefixWeld zero = QP.≃-refl
prefixWeld (suc n) = QP.≃-trans (normalizedStep n)
  (QP.+-cong (prefixWeld n)
    (QP.*-cong (termWeld (suc n)) QP.≃-refl))

originalPrefixWeld : ∀ n → normalizedPrefix n Q.≃ P.rawSum (suc n)
originalPrefixWeld n = QP.≃-trans (prefixWeld n) (QP.≃-sym (F.sumFactorial (suc n)))
