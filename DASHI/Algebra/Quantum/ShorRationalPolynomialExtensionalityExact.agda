module DASHI.Algebra.Quantum.ShorRationalPolynomialExtensionalityExact where

-- Public rational polynomial mathematics. Synthetic division and
-- finite degree induction, using the SAME native high-to-low eval.
-- No cryptographic algorithm, field interpretation or cost assertion.
open import DASHI.Core.Prelude
open import Data.List.Base using (length; replicate; _++_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ)
import Data.Rational.Base as Rat
import Data.Rational.Properties as RP
open import Data.Rational.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; :-_; con; _:=_)
open import DASHI.Algebra.Quantum.ShorGeneralCyclotomicReductionExact
open import DASHI.Algebra.Quantum.ShorGeneralCyclotomicDivisionProofExact
open import DASHI.Algebra.Quantum.ShorGeneralCyclotomicEvaluationExact

-- Synthetic quotient and remainder, with accumulator a.
synQ : ℚ → ℚ → Poly → Poly
synQ r a [] = []
synQ r a (b ∷ bs) = a ∷ synQ r (a ⊗ r ⊕ b) bs

synR : ℚ → ℚ → Poly → ℚ
synR r a [] = a
synR r a (b ∷ bs) = synR r (a ⊗ r ⊕ b) bs

synLength : ∀ r a as → length (synQ r a as) ≡ length as
synLength r a [] = refl
synLength r a (b ∷ bs) = cong suc (synLength r (a ⊗ r ⊕ b) bs)

constantEval : ∀ x a → eval x (a ∷ []) ≡ a
constantEval x a = trans (cong (_⊕ 0ℚ) (RP.*-identityʳ a)) (RP.+-identityʳ a)

synStep : ∀ x r a b t u →
  a ⊗ (x ⊗ t) ⊕ (b ⊗ t ⊕ u) ≡
  (Rat._-_ x r) ⊗ (a ⊗ t) ⊕ ((a ⊗ r ⊕ b) ⊗ t ⊕ u)
synStep x r a b t u = solve 6 (λ x r a b t u → a :* (x :* t) :+ (b :* t :+ u) := (x :+ (:- r)) :* (a :* t) :+ ((a :* r :+ b) :* t :+ u)) refl x r a b t u

synCombine : ∀ x r v w z →
  (Rat._-_ x r) ⊗ v ⊕ ((Rat._-_ x r) ⊗ w ⊕ z) ≡
  (Rat._-_ x r) ⊗ (v ⊕ w) ⊕ z
synCombine x r v w z = solve 5 (λ x r v w z → (x :+ (:- r)) :* v :+ ((x :+ (:- r)) :* w :+ z) := (x :+ (:- r)) :* (v :+ w) :+ z) refl x r v w z

synEval : ∀ x r a as →
  eval x (a ∷ as) ≡ Rat._-_ x r ⊗ eval x (synQ r a as) ⊕ synR r a as
synEval x r a [] =
  trans (constantEval x a)
    (sym (trans (cong (_⊕ a) (RP.*-zeroʳ (Rat._-_ x r))) (RP.+-identityˡ a)))
synEval x r a (b ∷ bs) rewrite synLength r (a ⊗ r ⊕ b) bs =
  trans (synStep x r a b (pow x (length bs)) (eval x bs))
    (trans (cong (λ v → Rat._-_ x r ⊗ (a ⊗ pow x (length bs)) ⊕ v)
      (synEval x r (a ⊗ r ⊕ b) bs))
      (synCombine x r (a ⊗ pow x (length bs))
        (eval x (synQ r (a ⊗ r ⊕ b) bs)) (synR r (a ⊗ r ⊕ b) bs)))

sameRoot : ∀ r v w → Rat._-_ r r ⊗ v ⊕ w ≡ w
sameRoot r v w = solve 3 (λ r v w → (r :+ (:- r)) :* v :+ w := w) refl r v w

synAtRoot : ∀ r a as → eval r (a ∷ as) ≡ synR r a as
synAtRoot r a as = trans (synEval r r a as)
  (sameRoot r (eval r (synQ r a as)) (synR r a as))

recoverDifference : ∀ x r → Rat._-_ x r ⊕ r ≡ x
recoverDifference x r = solve 2 (λ x r → (x :+ (:- r)) :+ r := x) refl x r

differenceNonzero : ∀ x r → ¬ (x ≡ r) → ¬ (Rat._-_ x r ≡ 0ℚ)
differenceNonzero x r ne h = ne
  (trans (sym (recoverDifference x r))
    (trans (cong (_⊕ r) h) (RP.+-identityˡ r)))

cancelZeroProduct : ∀ p v → ¬ (p ≡ 0ℚ) → p ⊗ v ≡ 0ℚ → v ≡ 0ℚ
cancelZeroProduct p v ne h =
  let nz = Rat.≢-nonZero ne
      inv = Rat.1/_ p {{nz}} in
  trans (sym (RP.*-identityˡ v))
    (trans (cong (_⊗ v) (sym (RP.*-inverseˡ p {{nz}})))
      (trans (RP.*-assoc inv p v)
        (trans (cong (inv ⊗_) h) (RP.*-zeroʳ inv))))

onePositive : Rat._<_ 0ℚ 1ℚ
onePositive = RP.positive⁻¹ 1ℚ

nextAbove : ∀ t → Rat._<_ t (t ⊕ 1ℚ)
nextAbove t = subst (λ v → Rat._<_ v (t ⊕ 1ℚ))
  (RP.+-identityʳ t) (RP.+-monoʳ-< t onePositive)

-- Strong induction over length via fuel: a polynomial identically
-- zero on an upper rational ray has zero leading coefficient.
-- Use root r=t+1, factor X-r, and retain the upper ray x>r.
headZero : ∀ fuel a as t → length as ≤ fuel →
  (∀ x → Rat._<_ t x → eval x (a ∷ as) ≡ 0ℚ) → a ≡ 0ℚ
headZero fuel a [] t le hz =
  trans (sym (constantEval (t ⊕ 1ℚ) a)) (hz (t ⊕ 1ℚ) (nextAbove t))
headZero zero a (b ∷ bs) t () hz
headZero (suc fuel) a (b ∷ bs) t (s≤s le) hz =
  headZero fuel a (synQ r (a ⊗ r ⊕ b) bs) r
    (subst (_≤ fuel) (sym (synLength r (a ⊗ r ⊕ b) bs)) le) qZero
  where
    r : ℚ
    r = t ⊕ 1ℚ

    remZero : synR r a (b ∷ bs) ≡ 0ℚ
    remZero = trans (sym (synAtRoot r a (b ∷ bs))) (hz r (nextAbove t))

    qZero : ∀ x → Rat._<_ r x →
      eval x (synQ r a (b ∷ bs)) ≡ 0ℚ
    qZero x hx = cancelZeroProduct (Rat._-_ x r) (eval x (synQ r a (b ∷ bs)))
      (differenceNonzero x r (λ eq → RP.<⇒≢ hx (sym eq)))
      (trans (sym (RP.+-identityʳ (Rat._-_ x r ⊗ eval x (synQ r a (b ∷ bs)))))
        (trans (cong (Rat._-_ x r ⊗ eval x (synQ r a (b ∷ bs)) ⊕_) (sym remZero))
          (trans (sym (synEval x r a (b ∷ bs))) (hz x (RP.<-trans (nextAbove t) hx)))))

zeroHeadAll : ∀ a as → (∀ x → eval x (a ∷ as) ≡ 0ℚ) → a ≡ 0ℚ
zeroHeadAll a as hz = headZero (length as) a as 0ℚ ≤-refl (λ x _ → hz x)

diffRecover : ∀ a b → (a ⊕ negR 1ℚ ⊗ b) ⊕ b ≡ a
diffRecover a b = solve 2 (λ a b → (a :+ con (negR 1ℚ) :* b) :+ b := a) refl a b

sameDiff : ∀ a → a ⊕ negR 1ℚ ⊗ a ≡ 0ℚ
sameDiff a = solve 1 (λ a → a :+ con (negR 1ℚ) :* a := con 0ℚ) refl a

cancelAdd : ∀ t a b → t ⊕ a ≡ t ⊕ b → a ≡ b
cancelAdd t a b h = trans (sym (undo a))
  (trans (cong (negR t ⊕_) h) (undo b))
  where
    undo : ∀ v → negR t ⊕ (t ⊕ v) ≡ v
    undo v = solve 2 (λ t v → (:- t) :+ (t :+ v) := v) refl t v

equalLengthEval : ∀ as bs → length as ≡ length bs →
  (∀ x → eval x as ≡ eval x bs) → as ≡ bs
equalLengthEval [] [] eq h = refl
equalLengthEval [] (_ ∷ _) () h
equalLengthEval (_ ∷ _) [] () h
equalLengthEval (a ∷ as) (b ∷ bs) eq h = cong₂ _∷_ ab tails
  where
    len : length as ≡ length bs
    len = suc-injective eq

    d : Poly
    d = zipAdd (a ∷ as) (neg (b ∷ bs))

    dZero : ∀ x → eval x d ≡ 0ℚ
    dZero x =
      trans (evalZip x (a ∷ as) (neg (b ∷ bs))
        (trans eq (sym (scaleLength (negR 1ℚ) (b ∷ bs)))))
        (trans (cong (eval x (a ∷ as) ⊕_) (evalScale x (negR 1ℚ) (b ∷ bs)))
          (trans (cong (_⊕ negR 1ℚ ⊗ eval x (b ∷ bs)) (h x))
            (sameDiff (eval x (b ∷ bs)))))

    leadZero : a ⊕ negR 1ℚ ⊗ b ≡ 0ℚ
    leadZero = zeroHeadAll (a ⊕ negR 1ℚ ⊗ b) (zipAdd as (neg bs)) dZero

    ab : a ≡ b
    ab = trans (sym (diffRecover a b))
      (trans (cong (_⊕ b) leadZero) (RP.+-identityˡ b))

    tails : as ≡ bs
    tails = equalLengthEval as bs len λ x →
      cancelAdd (a ⊗ pow x (length as)) (eval x as) (eval x bs)
        (trans (h x) (cong (_⊕ eval x bs)
          (cong₂ _⊗_ (sym ab) (sym (cong (pow x) len)))))

trimPad : ∀ n as → trim (replicate n 0ℚ ++ as) ≡ trim as
trimPad zero as = refl
trimPad (suc n) as = trans (trimZero _) (trimPad n as)

-- Full equality of trimmed coordinates follows by padding the two
-- actual lists to the same length, not by importing a Lean result.
evalExtensional : ∀ as bs → (∀ x → eval x as ≡ eval x bs) → trim as ≡ trim bs
evalExtensional as bs h =
  let pa = replicate (length bs ∸ length as) 0ℚ ++ as
      pb = replicate (length as ∸ length bs) 0ℚ ++ bs
      eq = equalLengthEval pa pb (padsEqual as bs) (λ x →
        trans (evalPad x _ as) (trans (h x) (sym (evalPad x _ bs))))
  in trans (sym (trimPad _ as)) (trans (cong trim eq) (trimPad _ bs))

