module DASHI.Algebra.Quantum.ShorGeneralCyclotomicEvaluationExact where

-- Evaluation conservation on the actual high-to-low rational lists.
-- This is a rational evaluation theorem, not yet an identification of
-- native polynomial representatives with the complex cyclotomic field.
open import DASHI.Core.Prelude
open import Data.List.Base using (length; replicate; _++_)
import Data.List.Properties as LP
open import Data.Maybe.Base using (just; nothing)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ)
import Data.Rational.Base as Rat
import Data.Rational.Properties as RP
open import Data.Rational.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; :-_; con; _:=_)
open import Relation.Nullary using (yes; no)
open import DASHI.Algebra.Quantum.ShorGeneralCyclotomicReductionExact
open import DASHI.Algebra.Quantum.ShorGeneralCyclotomicDivisionProofExact

infixl 6 _⊕_
infixl 7 _⊗_
_⊕_ : ℚ → ℚ → ℚ
_⊕_ = Rat._+_
_⊗_ : ℚ → ℚ → ℚ
_⊗_ = Rat._*_
negR : ℚ → ℚ
negR = Rat.-_

pow : ℚ → Nat → ℚ
pow x zero = 1ℚ
pow x (suc n) = x ⊗ pow x n

powAdd : ∀ x n m → pow x (n + m) ≡ pow x n ⊗ pow x m
powAdd x zero m = sym (RP.*-identityˡ (pow x m))
powAdd x (suc n) m =
  trans (cong (x ⊗_) (powAdd x n m))
    (sym (RP.*-assoc x (pow x n) (pow x m)))

eval : ℚ → Poly → ℚ
eval x [] = 0ℚ
eval x (a ∷ as) = (a ⊗ pow x (length as)) ⊕ eval x as

evalTrim : ∀ x as → eval x (trim as) ≡ eval x as
evalTrim x [] = refl
evalTrim x (a ∷ as) with RP._≟_ a 0ℚ
... | yes refl = trans (evalTrim x as)
    (sym (trans (cong (_⊕ eval x as) (RP.*-zeroˡ (pow x (length as))))
      (RP.+-identityˡ (eval x as))))
... | no _ = refl

evalPad : ∀ x n as → eval x (replicate n 0ℚ ++ as) ≡ eval x as
evalPad x zero as = refl
evalPad x (suc n) as =
  trans (cong (_⊕ eval x (replicate n 0ℚ ++ as))
    (RP.*-zeroˡ (pow x (length (replicate n 0ℚ ++ as)))))
    (trans (RP.+-identityˡ _) (evalPad x n as))

padLength : ∀ n as → length (replicate n 0ℚ ++ as) ≡ n + length as
padLength n as = trans (LP.length-++ (replicate n 0ℚ) {ys = as})
  (cong (_+ length as) (LP.length-replicate n))

padsEqual : ∀ as bs →
  length (replicate (length bs ∸ length as) 0ℚ ++ as) ≡
  length (replicate (length as ∸ length bs) 0ℚ ++ bs)
padsEqual as bs with ≤-total (length as) (length bs)
... | inj₁ le = trans (padLength _ as)
  (trans (m∸n+n≡m le)
    (sym (trans (padLength _ bs) (cong (_+ length bs) (m≤n⇒m∸n≡0 le)))))
... | inj₂ le = sym (trans (padLength _ bs)
  (trans (m∸n+n≡m le)
    (sym (trans (padLength _ as) (cong (_+ length as) (m≤n⇒m∸n≡0 le))))))

zipRing : ∀ a b t u v → ((a ⊕ b) ⊗ t) ⊕ (u ⊕ v) ≡
  (a ⊗ t ⊕ u) ⊕ (b ⊗ t ⊕ v)
zipRing a b t u v = solve 5 (λ a b t u v → ((a :+ b) :* t) :+ (u :+ v) := (a :* t :+ u) :+ (b :* t :+ v)) refl a b t u v

evalZip : ∀ x as bs → length as ≡ length bs →
  eval x (zipAdd as bs) ≡ eval x as ⊕ eval x bs
evalZip x [] [] eq = sym (RP.+-identityˡ 0ℚ)
evalZip x [] (_ ∷ _) ()
evalZip x (_ ∷ _) [] ()
evalZip x (a ∷ as) (b ∷ bs) eq =
  let e = suc-injective eq in
  trans (cong₂ _⊕_
    (cong (λ n → (a ⊕ b) ⊗ pow x n) (zipLength as bs e))
    (evalZip x as bs e))
    (trans (zipRing a b (pow x (length as)) (eval x as) (eval x bs))
      (cong (λ t → (a ⊗ pow x (length as) ⊕ eval x as) ⊕
        (b ⊗ t ⊕ eval x bs)) (cong (pow x) e)))

evalAdd : ∀ x as bs → eval x (add as bs) ≡ eval x as ⊕ eval x bs
evalAdd x as bs =
  let a = replicate (length bs ∸ length as) 0ℚ ++ as
      b = replicate (length as ∸ length bs) 0ℚ ++ bs in
  trans (evalTrim x (zipAdd a b))
    (trans (evalZip x a b (padsEqual as bs))
      (cong₂ _⊕_ (evalPad x _ as) (evalPad x _ bs)))

scaleRing : ∀ a b t u → ((a ⊗ b) ⊗ t) ⊕ (a ⊗ u) ≡ a ⊗ (b ⊗ t ⊕ u)
scaleRing a b t u = solve 4 (λ a b t u → ((a :* b) :* t) :+ (a :* u) := a :* (b :* t :+ u)) refl a b t u

evalScale : ∀ x a as → eval x (scale a as) ≡ a ⊗ eval x as
evalScale x a [] = sym (RP.*-zeroʳ a)
evalScale x a (b ∷ bs) =
  trans (cong₂ _⊕_ (cong (λ n → (a ⊗ b) ⊗ pow x n) (scaleLength a bs))
    (evalScale x a bs))
    (scaleRing a b (pow x (length bs)) (eval x bs))

evalZeros : ∀ x k → eval x (replicate k 0ℚ) ≡ 0ℚ
evalZeros x zero = refl
evalZeros x (suc k) = trans (cong₂ _⊕_ (RP.*-zeroˡ _) (evalZeros x k))
  (RP.+-identityˡ 0ℚ)

shiftRing : ∀ a t u v → (a ⊗ (t ⊗ v)) ⊕ (u ⊗ v) ≡ (a ⊗ t ⊕ u) ⊗ v
shiftRing a t u v = solve 4 (λ a t u v → a :* (t :* v) :+ (u :* v) := (a :* t :+ u) :* v) refl a t u v

evalShift : ∀ x as k → eval x (shift as k) ≡ eval x as ⊗ pow x k
evalShift x [] k = trans (evalZeros x k) (sym (RP.*-zeroˡ (pow x k)))
evalShift x (a ∷ as) k =
  trans (cong₂ _⊕_ (cong (a ⊗_)
    (trans (cong (pow x) (shiftLength as k)) (powAdd x (length as) k)))
    (evalShift x as k))
    (shiftRing a (pow x (length as)) (eval x as) (pow x k))

mulRing : ∀ a b t u → (a ⊗ b) ⊗ t ⊕ u ⊗ b ≡ (a ⊗ t ⊕ u) ⊗ b
mulRing a b t u = solve 4 (λ a b t u → ((a :* b) :* t) :+ (u :* b) := (a :* t :+ u) :* b) refl a b t u

evalMul : ∀ x as bs → eval x (mul as bs) ≡ eval x as ⊗ eval x bs
evalMul x [] bs = sym (RP.*-zeroˡ (eval x bs))
evalMul x (a ∷ as) bs =
  trans (evalAdd x (shift (scale a bs) (length as)) (mul as bs))
    (trans (cong₂ _⊕_
      (trans (evalShift x (scale a bs) (length as))
        (cong (_⊗ pow x (length as)) (evalScale x a bs)))
      (evalMul x as bs))
      (mulRing a (eval x bs) (pow x (length as)) (eval x as)))

-- Conservation for each exact division-loop transition. q and r are
-- actual lists; the equality is not asserted by a Boolean certificate.
stepRing : ∀ p q r a t →
  p ⊗ (q ⊕ a ⊗ t) ⊕ (r ⊕ negR 1ℚ ⊗ ((a ⊗ p) ⊗ t)) ≡ p ⊗ q ⊕ r
stepRing p q r a t = solve 5 (λ p q r a t → p :* (q :+ a :* t) :+ (r :+ con (negR 1ℚ) :* ((a :* p) :* t)) := p :* q :+ r) refl p q r a t

evalTerm : ∀ x a k → eval x (shift (a ∷ []) k) ≡ a ⊗ pow x k
evalTerm x a k = trans (evalShift x (a ∷ []) k)
  (cong (_⊗ pow x k) (trans (cong (_⊕ 0ℚ) (RP.*-identityʳ a)) (RP.+-identityʳ a)))

stepConservation : ∀ x p q a as →
  let r = a ∷ as
      k = length r ∸ length p
      q' = add q (shift (a ∷ []) k)
      r' = add r (neg (shift (scale a p) k)) in
  eval x p ⊗ eval x q' ⊕ eval x r' ≡ eval x p ⊗ eval x q ⊕ eval x r
stepConservation x p q a as =
  let r = a ∷ as
      k = length r ∸ length p in
  trans (cong₂ _⊕_
    (cong (eval x p ⊗_) (trans (evalAdd x q (shift (a ∷ []) k))
      (cong (eval x q ⊕_) (evalTerm x a k))))
    (trans (evalAdd x r (neg (shift (scale a p) k)))
      (cong (eval x r ⊕_)
        (trans (evalScale x (negR 1ℚ) (shift (scale a p) k))
          (cong (negR 1ℚ ⊗_) (trans (evalShift x (scale a p) k)
            (cong (_⊗ pow x k) (evalScale x a p))))))))
    (stepRing (eval x p) (eval x q) (eval x r) a (pow x k))

loopConservation : ∀ fuel p q r d → divideLoop fuel p q r ≡ just d →
  ∀ x → eval x p ⊗ eval x (Division.quotient d) ⊕ eval x (Division.remainder d)
      ≡ eval x p ⊗ eval x q ⊕ eval x r
loopConservation fuel p q [] .(division q []) refl x = refl
loopConservation fuel p q r@(a ∷ as) d eq x with length r <? length p
... | yes _ with eq
...   | refl = refl
loopConservation fuel p q r@(a ∷ as) d eq x | no _ with fuel
... | zero = ⊥-elim (impossible eq)
  where
    impossible : nothing ≡ just d → ⊥
    impossible ()
... | suc f =
  let k = length r ∸ length p in
  trans (loopConservation f p (add q (shift (a ∷ []) k))
    (add r (neg (shift (scale a p) k))) d eq x)
    (stepConservation x p q a as)


module VerifiedMonic (ps : Poly) where
  module D = Monic ps

  verified : ∀ r → Σ Division (λ d →
    (divide D.p r ≡ just d) ×
    (length (Division.remainder d) < length D.p) ×
    (∀ x → eval x D.p ⊗ eval x (Division.quotient d) ⊕
      eval x (Division.remainder d) ≡ eval x r))
  verified r with D.totalBounded (suc (length r)) [] (trim r)
    (≤-trans (trimLength r) (n≤1+n (length r)))
  ... | d , eq , small = d , lift eq , small , conserved d eq
    where
      lift : ∀ {d'} → divideLoop (suc (length r)) D.p [] (trim r) ≡ just d' →
        divide D.p r ≡ just d'
      lift h rewrite D.trimMonic with RP._≟_ 1ℚ 1ℚ
      ... | yes _ = h
      ... | no neq = ⊥-elim (neq refl)

      conserved : ∀ d' → divideLoop (suc (length r)) D.p [] (trim r) ≡ just d' →
        ∀ x → eval x D.p ⊗ eval x (Division.quotient d') ⊕
          eval x (Division.remainder d') ≡ eval x r
      conserved d' h x =
        trans (loopConservation (suc (length r)) D.p [] (trim r) d' h x)
          (trans (cong (_⊕ eval x (trim r)) (RP.*-zeroʳ (eval x D.p)))
            (trans (RP.+-identityˡ (eval x (trim r))) (evalTrim x r)))


-- The exact quotient consumer retains the conservation identity even
-- for the actual trimmed input modulus. No hypothesis of a successful
-- cyclotomic build is silently converted into a totality theorem.
divideConservation : ∀ p r d → divide p r ≡ just d →
  ∀ x → eval x p ⊗ eval x (Division.quotient d) ⊕
    eval x (Division.remainder d) ≡ eval x r
divideConservation p r d h x with trim p in hp
... | [] = ⊥-elim (impossible h)
  where
    impossible : nothing ≡ just d → ⊥
    impossible ()
... | a ∷ as with RP._≟_ a 1ℚ
...   | no _ = ⊥-elim (impossible h)
  where
    impossible : nothing ≡ just d → ⊥
    impossible ()
...   | yes _ =
  trans (cong (λ t → t ⊗ eval x (Division.quotient d) ⊕
    eval x (Division.remainder d))
    (trans (sym (evalTrim x p)) (cong (eval x) hp)))
    (trans (loopConservation (suc (length r)) (a ∷ as) [] (trim r) d h x)
      (trans (cong (_⊕ eval x (trim r)) (RP.*-zeroʳ (eval x (a ∷ as))))
        (trans (RP.+-identityˡ (eval x (trim r))) (evalTrim x r))))

exactQuotientEval : ∀ p r q → exactQuotient p r ≡ just q →
  ∀ x → eval x p ⊗ eval x q ≡ eval x r
exactQuotientEval p r q h x with divide p r in hd
... | nothing = ⊥-elim (impossible h)
  where
    impossible : nothing ≡ just q → ⊥
    impossible ()
... | just (division v []) with h
...   | refl = trans (sym (RP.+-identityʳ (eval x p ⊗ eval x v)))
      (divideConservation p r (division v []) hd x)
exactQuotientEval p r q h x | just (division v (a ∷ as)) =
  ⊥-elim (impossible h)
  where
    impossible : nothing ≡ just q → ⊥
    impossible ()

factorProduct : Nat → Table → ℚ → ℚ
factorProduct n [] x = 1ℚ
factorProduct n ((d , phi) ∷ ds) x with divides d n
... | false = factorProduct n ds x
... | true = eval x phi ⊗ factorProduct n ds x

properDivisorConservation : ∀ n ds p q →
  removeProperDivisors n ds p ≡ just q →
  ∀ x → factorProduct n ds x ⊗ eval x q ≡ eval x p
properDivisorConservation n [] p .p refl x = RP.*-identityˡ (eval x p)
properDivisorConservation n ((d , phi) ∷ ds) p q h x with divides d n
... | false = properDivisorConservation n ds p q h x
... | true with exactQuotient phi p in he
...   | nothing = ⊥-elim (impossible h)
  where
    impossible : nothing ≡ just q → ⊥
    impossible ()
...   | just v =
  trans (RP.*-assoc (eval x phi) (factorProduct n ds x) (eval x q))
    (trans (cong (eval x phi ⊗_) (properDivisorConservation n ds v q h x))
      (exactQuotientEval phi p v he x))
