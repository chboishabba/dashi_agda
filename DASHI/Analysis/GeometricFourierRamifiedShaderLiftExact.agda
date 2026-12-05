module DASHI.Analysis.GeometricFourierRamifiedShaderLiftExact where

-- Literal fixed-depth normalized digit recurrence of the existing shader,
-- interpreted over integers before unsigned machine-instruction transport.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
import Agda.Builtin.Nat as N
open import Data.Integer using (ℤ; +_; _+_; _*_)
open import Data.Integer.DivMod using (_/ℕ_; n%ℕd<d; a≡a%ℕn+[a/ℕn]*n)
open import Data.Fin.Base using (Fin; fromℕ<)
import Data.Fin.Properties as FP
import Data.Nat.Properties as NP
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Vec using (Vec; []; _∷_)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; sym; trans)
open import Data.Integer.Solver using (module +-*-Solver)
open +-*-Solver using (solve; con; _:+_; _:*_; _:=_)
import DASHI.Analysis.GeometricFourierPackedAlgebraExact as A
import DASHI.Analysis.GeometricFourierTriangularQuotientExact as T
import DASHI.Analysis.GeometricFourierRamifiedDigitInductionExact as D

res : ℤ → Fin 81
res x = fromℕ< (n%ℕd<d x 81)

q : ℤ → ℤ
q x = x /ℕ 81

period : ℤ
period = + 81

resEq : ∀ x → x ≡ T.emb (res x) + q x * period
resEq x = trans (a≡a%ℕn+[a/ℕn]*n x 81)
  (cong (λ r → (+ r) + q x * period)
    (sym (FP.toℕ-fromℕ< (n%ℕd<d x 81))))

normalize : D.Pair → D.Pair
normalize (x , y) = T.emb (res x) , T.emb (res y)

normalLift : ∀ x y →
  D.add (normalize (x , y)) (period * q x , period * q y) ≡ (x , y)
normalLift x y = cong₂ _,_
  (trans
    (solve 3 (λ r p q → r :+ p :* q := r :+ q :* p)
      refl (T.emb (res x)) period (q x))
    (sym (resEq x)))
  (trans
    (solve 3 (λ r p q → r :+ p :* q := r :+ q :* p)
      refl (T.emb (res y)) period (q y))
    (sym (resEq y)))

powerAdd : ∀ n k p → D.power (n N.+ k) p ≡ D.power n (D.power k p)
powerAdd zero k p = refl
powerAdd (suc n) k p = cong D.lam (powerAdd n k p)

-- The normalized lift differs by lambda^8. For every remaining depth
-- n<=8, expressed by n+k=8, it preserves the exact digit prefix.
normalizeDigits : ∀ n k → n N.+ k ≡ 8 → (p : D.Pair) →
  D.digits n (normalize p) ≡ D.digits n p
normalizeDigits n k eq (x , y) =
  trans (sym (D.digitsInvariant n (normalize (x , y)) (D.power k witness)))
    (cong (D.digits n) (trans (cong (D.add (normalize (x , y))) pw) (normalLift x y)))
  where
  a = q x
  b = q y
  witness = (A.minusOne * (+ 2) * a + b , A.minusOne * (+ 3) * a + b)
  -- The explicit witness from period8 uses negative constants; transport
  -- the two signed products through the integer ring identities.
  pw : D.power n (D.power k witness) ≡ (period * a , period * b)
  pw = trans (sym (powerAdd n k witness))
    (trans (cong (λ j → D.power j witness) eq)
      (trans
        (cong (D.power 8) (cong₂ _,_
          (solve 2 (λ a b → con A.minusOne :* con (+ 2) :* a :+ b :=
            con (A.minusOne * (+ 2)) :* a :+ b) refl a b)
          (solve 2 (λ a b → con A.minusOne :* con (+ 3) :* a :+ b :=
            con (A.minusOne * (+ 3)) :* a :+ b) refl a b)))
        (D.period8 a b)))

-- Reducing a coordinate before subtracting the division quotient is
-- exactly the same normalized residue as subtracting first.
resSub : ∀ x t → res (A.sub x t) ≡ res (A.sub (T.emb (res x)) t)
resSub x t =
  T.commonResidue 80 (res a) (res b) (q a) (q b + q x) eq
  where
  a = A.sub x t
  b = A.sub (T.emb (res x)) t
  ab : a ≡ b + q x * period
  ab = trans (cong (λ v → A.sub v t) (resEq x))
    (solve 4 (λ r q p t →
      r :+ q :* p :+ con A.minusOne :* t :=
      (r :+ con A.minusOne :* t) :+ q :* p)
      refl (T.emb (res x)) (q x) period t)
  eq : T.emb (res a) + q a * period ≡ T.emb (res b) + (q b + q x) * period
  eq = trans (sym (resEq a))
    (trans ab (trans (cong (λ v → v + q x * period) (resEq b))
      (solve 4 (λ r a b p → (r :+ a :* p) :+ b :* p := r :+ (a :+ b) :* p)
        refl (T.emb (res b)) (q b) (q x) period)))

shaderSplit : D.Pair → D.Digit × D.Pair
shaderSplit (x , y) = t , (T.emb (res (A.sub yy (y /ℕ 3))) , yy)
  where
  t = proj₁ (D.split (x , y))
  yy = T.emb (res (A.sub x (T.emb t)))

shaderSplitExact : ∀ p →
  shaderSplit p ≡ (proj₁ (D.split p) , normalize (proj₂ (D.split p)))
shaderSplitExact (x , y) =
  cong₂ _,_ refl (cong₂ _,_
    (cong T.emb (sym (resSub (A.sub x (T.emb (proj₁ (D.split (x , y))))) (y /ℕ 3))))
    refl)

shaderDigits : (n : Nat) → D.Pair → Vec D.Digit n
shaderDigits zero p = []
shaderDigits (suc n) p =
  proj₁ (shaderSplit p) ∷ shaderDigits n (proj₂ (shaderSplit p))

digitCons : ∀ n p → D.digits (suc n) p ≡
  proj₁ (D.split p) ∷ D.digits n (proj₂ (D.split p))
digitCons n p with D.split p
... | t , tail with D.decode n tail
... | ds , rest = refl

sucInjective : ∀ {n m : Nat} → suc n ≡ suc m → n ≡ m
sucInjective refl = refl

-- Exact recurrence equality for every n<=9. Each recursive normalization
-- is at remaining depth <=8, so the original lift is sufficient.
shaderDigitsExact : ∀ n k → n N.+ k ≡ 9 → (p : D.Pair) →
  shaderDigits n p ≡ D.digits n p
shaderDigitsExact zero k eq p = refl
shaderDigitsExact (suc n) k eq p =
  trans
    (cong (λ v → proj₁ v ∷ shaderDigits n (proj₂ v)) (shaderSplitExact p))
    (trans
      (cong (proj₁ (D.split p) ∷_)
        (shaderDigitsExact n (suc k) (trans (NP.+-suc n k) eq)
          (normalize (proj₂ (D.split p)))))
      (trans
        (cong (proj₁ (D.split p) ∷_)
          (normalizeDigits n k (sucInjective eq) (proj₂ (D.split p))))
        (sym (digitCons n p))))

depthNineShader : ∀ p → shaderDigits 9 p ≡ D.digits 9 p
depthNineShader = shaderDigitsExact 9 0 refl

-- Machine transport still separately requires the bounded uint additions,
-- division/remainder and rank accumulation instruction correspondence.
