module DASHI.Cognition.Teleodynamics.E8BishopHigherRootBlockEvaluationExact where

-- JMD/DASHI: actual analytic evaluation of the original higher-root
-- block carry; no new transcendental or primitive-root premise.
-- Source-written; kernel acceptance pending.

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Vec using ([]; _∷_)
open import Data.Product using (proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (cong; subst; sym)
open import Data.Nat.Base using (s≤s)
open import Data.Integer.Base using (+_)
open import Data.Rational.Unnormalised using (_/_)
import RealProperties as RP
import DASHI.Analysis.BishopSetoidComplexExact as C
import DASHI.Analysis.BishopRationalPolynomialEvaluationExact as A
import DASHI.Cognition.Teleodynamics.E8BishopSpectralPhaseExact as S
import DASHI.Cognition.Teleodynamics.E8BishopHigherRootPhaseExact as H
import DASHI.Cognition.Teleodynamics.E8HigherRootPleccativeBlocksExact as B
import DASHI.Biology.Physical.C3CubeCyclotomicFourierExact as F
import DASHI.Physics.YangMills.YangMillsSubmissionBishopCutsetExact as Round11
open C using (BishopComplex; _≈C_; _+C_; _*C_; powC; ≈C-refl; ≈C-sym; ≈C-trans; addCongruent; mulCongruent)

eval : ∀ {n} → BishopComplex → B.Blocks n → BishopComplex
eval z [] = C.zeroC
eval z (a ∷ as) = S.embedCyclotomic a +C (z *C eval z as)

evalCong : ∀ {n} z {x y : B.Blocks n} → x ≡ y → eval z x ≈C eval z y
evalCong z refl = ≈C-refl (eval z _)

-- Horner reassociation with a last term, componentwise ring identity.
hornerSplit : ∀ a z u v → a +C (z *C (u +C v)) ≈C (a +C (z *C u)) +C (z *C v)
hornerSplit (C.complex a b) (C.complex c d) (C.complex e f) (C.complex g h) =
  C.complex-equivalent
    (let open RP.ℝ-Solver in solve 8
      (λ a b c d e f g h → a ⊕ ((c ⊗ (e ⊕ g)) ⊖ (d ⊗ (f ⊕ h)))
        ⊜ (a ⊕ ((c ⊗ e) ⊖ (d ⊗ f))) ⊕ ((c ⊗ g) ⊖ (d ⊗ h)))
      RP.≃-refl a b c d e f g h)
    (let open RP.ℝ-Solver in solve 8
      (λ a b c d e f g h → b ⊕ ((c ⊗ (f ⊕ h)) ⊕ (d ⊗ (e ⊕ g)))
        ⊜ (b ⊕ ((c ⊗ f) ⊕ (d ⊗ e))) ⊕ ((c ⊗ h) ⊕ (d ⊗ g)))
      RP.≃-refl a b c d e f g h)

addComm : ∀ a b → a +C b ≈C b +C a
addComm (C.complex a b) (C.complex c d) = C.complex-equivalent (RP.+-comm a c) (RP.+-comm b d)

pushRead : ∀ {n} z a (xs : B.Blocks n) →
  eval z (a ∷ xs) ≈C
  eval z (proj₁ (B.push a xs)) +C (powC z n *C S.embedCyclotomic (proj₂ (B.push a xs)))
pushRead z a [] =
  ≈C-trans (addCongruent (≈C-refl (S.embedCyclotomic a)) (A.mulZeroR z))
    (≈C-trans (A.addZeroR (S.embedCyclotomic a))
      (≈C-sym (≈C-trans (addCongruent (≈C-refl C.zeroC) (A.mulOneL (S.embedCyclotomic a)))
        (A.addZeroL (S.embedCyclotomic a)))))
pushRead {suc n} z a (b ∷ bs) =
  ≈C-trans (addCongruent (≈C-refl (S.embedCyclotomic a))
      (mulCongruent (≈C-refl z) (pushRead z b bs)))
    (≈C-trans (hornerSplit (S.embedCyclotomic a) z
        (eval z (proj₁ (B.push b bs))) (powC z n *C S.embedCyclotomic (proj₂ (B.push b bs))))
      (addCongruent (≈C-refl (eval z (a ∷ proj₁ (B.push b bs))))
        (≈C-sym (A.mulAssoc z (powC z n) (S.embedCyclotomic (proj₂ (B.push b bs)))))))

-- A*z distributed across a sum. Reuse original Horner identity with
-- zero leading coefficient; keep the actual multiplication order.
mulAdd : ∀ z u v → z *C (u +C v) ≈C (z *C u) +C (z *C v)
mulAdd z u v =
  ≈C-trans (≈C-sym (A.addZeroL (z *C (u +C v))))
    (≈C-trans (hornerSplit C.zeroC z u v)
      (addCongruent (A.addZeroL (z *C u)) (≈C-refl (z *C v))))

shiftEval : ∀ {n} z → powC z (suc n) ≈C S.embedCyclotomic F.omega →
  (xs : B.Blocks (suc n)) → eval z (B.shift xs) ≈C z *C eval z xs
shiftEval {n} z carry (a ∷ as) =
  let t = proj₂ (B.push a as)
      u = eval z (proj₁ (B.push a as))
      v = S.embedCyclotomic t
  in ≈C-trans (addCongruent (S.embedCyclotomicMul F.omega t) (≈C-refl (z *C u)))
    (≈C-trans (addCongruent (mulCongruent (≈C-sym carry) (≈C-refl v)) (≈C-refl (z *C u)))
      (≈C-trans (addComm (powC z (suc n) *C v) (z *C u))
        (≈C-trans (addCongruent (≈C-refl (z *C u)) (A.mulAssoc z (powC z n) v))
          (≈C-trans (≈C-sym (mulAdd z u (powC z n *C v)))
            (mulCongruent (≈C-refl z) (≈C-sym (pushRead z a as)))))))

iterated : ∀ {n} z → powC z (suc n) ≈C S.embedCyclotomic F.omega →
  ∀ k (xs : B.Blocks (suc n)) → eval z (B.shiftN k xs) ≈C powC z k *C eval z xs
iterated z carry zero xs = ≈C-sym (A.mulOneL (eval z xs))
iterated z carry (suc k) xs =
  ≈C-trans (shiftEval z carry (B.shiftN k xs))
    (≈C-trans (mulCongruent (≈C-refl z) (iterated z carry k xs))
      (≈C-sym (A.mulAssoc z (powC z k) (eval z xs))))

-- Same actual root and same acquired coefficient vectors. The
-- dependent length is exposed as suc n rather than coercing vectors.
received : ∀ {n} z → powC z (suc n) ≈C S.embedCyclotomic F.omega →
  ∀ k (xs : B.Blocks (suc n)) →
  eval z (B.decode (B.shiftCodeN k (B.encode xs))) ≈C powC z k *C eval z xs
received z carry k xs =
  ≈C-trans (evalCong z (B.acquiredShift k xs)) (iterated z carry k xs)

-- At actual depth r+1, instantiate with H.Actual.zeta (suc r)
-- and H.Actual.carryRoot r. No analytic scalar can be replaced by
-- an arbitrary coefficient permutation without that equality.


pred : Nat → Nat
pred zero = zero
pred (suc n) = n

tailLength : Nat → Nat
tailLength r = pred (H.pow3 r)

lengthExact : ∀ r → suc (tailLength r) ≡ H.pow3 r
lengthExact r with H.pow3 r | H.pow3Positive r
... | zero | ()
... | suc n | s≤s p = refl

module Actual (inputs : Round11.BishopCutset) where
  module Roots = H.Actual inputs

  actualCarry : ∀ r → powC (Roots.zeta (suc r)) (suc (tailLength r)) ≈C S.embedCyclotomic F.omega
  actualCarry r = subst
    (λ m → powC (Roots.zeta (suc r)) m ≈C S.embedCyclotomic F.omega)
    (sym (lengthExact r)) (Roots.carryRoot r)

  actualReceived : ∀ r k (xs : B.Blocks (suc (tailLength r))) →
    eval (Roots.zeta (suc r)) (B.decode (B.shiftCodeN k (B.encode xs)))
    ≈C powC (Roots.zeta (suc r)) k *C eval (Roots.zeta (suc r)) xs
  actualReceived r k xs = received (Roots.zeta (suc r)) (actualCarry r) k xs
