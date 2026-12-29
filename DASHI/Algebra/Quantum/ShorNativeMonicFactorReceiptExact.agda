module DASHI.Algebra.Quantum.ShorNativeMonicFactorReceiptExact where

-- Exact native monic division on represented rational polynomials.
-- Conditional factor-list totality uses the original predecessor-table
-- consumer. The existence of the global cyclotomic factorization in
-- the native representation is a separate remaining obligation.
open import DASHI.Core.Prelude
open import Data.List.Base using (length)
open import Data.Maybe.Base using (just; nothing)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ)
import Data.Rational.Properties as RP
open import Data.Rational.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; :-_; con; _:=_)
open import Relation.Nullary using (yes; no)
open import DASHI.Algebra.Quantum.ShorGeneralCyclotomicReductionExact
open import DASHI.Algebra.Quantum.ShorGeneralCyclotomicEvaluationExact
open import DASHI.Algebra.Quantum.ShorGeneralCyclotomicDivisionProofExact
open import DASHI.Algebra.Quantum.ShorGeneralCyclotomicCanonicalCarrierExact
open import DASHI.Algebra.Quantum.ShorRationalPolynomialExtensionalityExact
open import DASHI.Algebra.Quantum.ShorRationalPolynomialDegreeExact
open import DASHI.Algebra.Quantum.ShorReducedMonicPowerReceiptExact using (canonicalHead)

diffEval : ∀ x a b → eval x (add a (neg b)) ≡ eval x a ⊕ negR 1ℚ ⊗ eval x b
diffEval x a b = trans (evalAdd x a (neg b))
  (cong (eval x a ⊕_) (evalScale x (negR 1ℚ) b))

diffProduct : ∀ p a b → p ⊗ (a ⊕ negR 1ℚ ⊗ b) ≡
  p ⊗ a ⊕ negR 1ℚ ⊗ (p ⊗ b)
diffProduct p a b = solve 3 (λ p a b → p :* (a :+ con (negR 1ℚ) :* b) := p :* a :+ con (negR 1ℚ) :* (p :* b)) refl p a b

differenceEmpty : ∀ a b → add a (neg b) ≡ [] →
  ∀ x → eval x a ≡ eval x b
differenceEmpty a b empty x = trans (sym (diffRecover (eval x a) (eval x b)))
  (trans (cong (_⊕ eval x b)
    (trans (sym (diffEval x a b)) (cong (eval x) empty)))
    (RP.+-identityˡ (eval x b)))

-- The nonzero monic multiplier cannot erase any polynomial information.
monicCancel : ∀ ps a b →
  (∀ x → eval x (1ℚ ∷ ps) ⊗ eval x a ≡ eval x (1ℚ ∷ ps) ⊗ eval x b) →
  trim a ≡ trim b
monicCancel ps a b h with add a (neg b) in hd
... | [] = evalExtensional a b (differenceEmpty a b hd)
... | c ∷ cs with mulLeading 1ℚ ps c cs RP.1≢0
  (canonicalHead c cs (subst Canonical hd (canonicalAdd a (neg b))))
...   | ds , eq , len = ⊥-elim (impossible contradiction)
  where
    p = 1ℚ ∷ ps
    d = add a (neg b)

    zeroEval : ∀ x → eval x (mul p (c ∷ cs)) ≡ 0ℚ
    zeroEval x = trans (cong (eval x) (cong (mul p) (sym hd)))
      (trans (evalMul x p d)
        (trans (cong (eval x p ⊗_) (diffEval x a b))
          (trans (diffProduct (eval x p) (eval x a) (eval x b))
            (trans (cong (_⊕ negR 1ℚ ⊗ (eval x p ⊗ eval x b)) (h x))
              (sameDiff (eval x p ⊗ eval x b))))))

    contradiction : (1ℚ ⊗ c) ∷ ds ≡ []
    contradiction = trans
      (sym (trimNonzero (1ℚ ⊗ c) ds
        (nonzeroProduct 1ℚ c RP.1≢0
          (canonicalHead c cs (subst Canonical hd (canonicalAdd a (neg b)))))))
      (trans (cong trim (sym eq)) (evalExtensional (mul p (c ∷ cs)) [] zeroEval))

    impossible : (1ℚ ⊗ c) ∷ ds ≡ [] → ⊥
    impossible ()

module ExactMonic (ps : Poly) where
  module N = NativeReflect ps
  module R = N.R
  module C = R.C
  module V = R.V
  module D = V.D
  p = C.p

  zeroSmall : C.Reduced
  zeroSmall = C.reduced [] refl (s≤s z≤n)

  divideCanonical : ∀ r d → divide p r ≡ just d → Canonical (Division.quotient d)
  divideCanonical r d h rewrite D.trimMonic with RP._≟_ 1ℚ 1ℚ
  ... | yes _ = fst (loopCanonical (suc (length r)) p [] (trim r)
      d refl (trimIdempotent r) h)
  ... | no ne = ⊥-elim (ne refl)

  receiptExact : ∀ r d → divide p r ≡ just d → Division.remainder d ≡ [] →
    exactQuotient p r ≡ just (Division.quotient d)
  receiptExact r (division q []) h re rewrite h = refl
  receiptExact r (division q (_ ∷ _)) h ()

  -- A supplied exact evaluation factorization forces the actual
  -- native remainder to be empty and the actual quotient to be trim q.
  exactDivision : ∀ r q →
    (∀ x → eval x r ≡ eval x p ⊗ eval x q) →
    exactQuotient p r ≡ just (trim q)
  exactDivision r q h with V.verified r
  ... | d , hd , small , conserved =
    trans (receiptExact r d hd remEmpty)
      (cong just quotientEq)
    where
      inputZero : R._~_ r []
      inputZero = q , λ x → trans (h x)
        (sym (RP.+-identityˡ (eval x p ⊗ eval x q)))

      reducedEmpty : C.coefficients (C.reduce r) ≡ []
      reducedEmpty = N.unique (C.reduce r) zeroSmall
        (R.trans~ (R.sym~ (R.reduction r)) inputZero)

      actualRemainder : remainder p r ≡ just (Division.remainder d)
      actualRemainder rewrite hd = refl

      remEmpty : Division.remainder d ≡ []
      remEmpty = trans (C.justInjective (trans (sym actualRemainder) (C.reduceExact r)))
        reducedEmpty

      productEqual : ∀ x → eval x p ⊗ eval x (Division.quotient d) ≡ eval x p ⊗ eval x q
      productEqual x = trans (sym (RP.+-identityʳ _))
        (trans (cong (eval x p ⊗ eval x (Division.quotient d) ⊕_)
          (sym (cong (eval x) remEmpty))) (trans (conserved x) (h x)))

      quotientEq : Division.quotient d ≡ trim q
      quotientEq = trans (sym (divideCanonical r d hd))
        (monicCancel ps (Division.quotient d) q productEqual)

-- The same factor table as the original native build. All table
-- entries are supplied as literal monic lists, not chosen by oracle.
data MonicTable : Table → Set where
  emptyTable : MonicTable []
  monicEntry : ∀ d ps ds → MonicTable ds →
    MonicTable ((d , 1ℚ ∷ ps) ∷ ds)

factorList : Nat → Table → Poly
factorList n [] = 1ℚ ∷ []
factorList n ((d , p) ∷ ds) with divides d n
... | false = factorList n ds
... | true = mul p (factorList n ds)

factorListEval : ∀ n ds x → eval x (factorList n ds) ≡ factorProduct n ds x
factorListEval n [] x = constantEval x 1ℚ
factorListEval n ((d , p) ∷ ds) x with divides d n
... | false = factorListEval n ds x
... | true = trans (evalMul x p (factorList n ds))
    (cong (eval x p ⊗_) (factorListEval n ds x))

consumeExact : ∀ n ds r target → MonicTable ds → Canonical r →
  (∀ x → eval x r ≡ factorProduct n ds x ⊗ eval x target) →
  removeProperDivisors n ds r ≡ just (trim target)
consumeExact n [] r target emptyTable cr h = cong just
  (trans (sym cr) (evalExtensional r target λ x →
    trans (h x) (RP.*-identityˡ (eval x target))))
consumeExact n ((d , 1ℚ ∷ ps) ∷ ds) r target (monicEntry .d .ps .ds mt) cr h
  with divides d n
... | false = consumeExact n ds r target mt cr h
... | true rewrite exact =
    consumeExact n ds (trim witness) target mt (trimIdempotent witness) witnessEval
  where
    module M = ExactMonic ps
    witness = mul (factorList n ds) target

    untrimmedEval : ∀ x → eval x witness ≡ factorProduct n ds x ⊗ eval x target
    untrimmedEval x = trans (evalMul x (factorList n ds) target)
      (cong (_⊗ eval x target) (factorListEval n ds x))

    witnessEval : ∀ x → eval x (trim witness) ≡ factorProduct n ds x ⊗ eval x target
    witnessEval x = trans (evalTrim x witness) (untrimmedEval x)

    exact : exactQuotient (1ℚ ∷ ps) r ≡ just (trim witness)
    exact = M.exactDivision r witness λ x →
      trans (h x)
        (trans (RP.*-assoc (eval x (1ℚ ∷ ps)) (factorProduct n ds x) (eval x target))
          (cong (eval x (1ℚ ∷ ps) ⊗_) (sym (untrimmedEval x))))


-- Exact global recurrence receiver: the order-indexed native monic
-- family and factorization are the only mathematical input here.
-- This does NOT assert an inhabitant of that family.
familyTable : (Nat → Poly) → Nat → Table
familyTable tails zero = []
familyTable tails (suc n) = (suc n , 1ℚ ∷ tails n) ∷ familyTable tails n

familyMonic : ∀ tails n → MonicTable (familyTable tails n)
familyMonic tails zero = emptyTable
familyMonic tails (suc n) = monicEntry (suc n) (tails n) (familyTable tails n)
  (familyMonic tails n)

record NativeFactorizationFamily : Set where
  field
    tails : Nat → Poly
    factorization : ∀ n x → eval x (xnMinusOne (suc n)) ≡
      factorProduct (suc n) (familyTable tails n) x ⊗ eval x (1ℚ ∷ tails n)

module Build (family : NativeFactorizationFamily) where
  open NativeFactorizationFamily family

  stepExact : ∀ n →
    removeProperDivisors (suc n) (familyTable tails n) (xnMinusOne (suc n))
      ≡ just (1ℚ ∷ tails n)
  stepExact n = trans (consumeExact (suc n) (familyTable tails n)
    (xnMinusOne (suc n)) (1ℚ ∷ tails n) (familyMonic tails n)
    (trimNonzero 1ℚ _ RP.1≢0) (factorization n))
    (cong just (trimNonzero 1ℚ (tails n) RP.1≢0))

  buildExact : ∀ n → build n ≡ just (familyTable tails n)
  buildExact zero = refl
  buildExact (suc n) rewrite buildExact n | stepExact n = refl

  cyclotomicExact : ∀ n → cyclotomic (suc n) ≡ just (1ℚ ∷ tails n)
  cyclotomicExact n rewrite buildExact (suc n) = refl


-- Whole-system R1: monicity is an OUTPUT of successful original
-- divisions, rather than a separate premise on the resulting family.
headOrZero : Poly → ℚ
headOrZero [] = 0ℚ
headOrZero (a ∷ as) = a

monicQuotientEval : ∀ ps rs q →
  (∀ x → eval x (1ℚ ∷ ps) ⊗ eval x q ≡ eval x (1ℚ ∷ rs)) →
  Σ Poly (λ qs → trim q ≡ 1ℚ ∷ qs)
monicQuotientEval ps rs q h with trim q in tq
... | [] = ⊥-elim (RP.1≢0 (zeroHeadAll 1ℚ rs zeroEval))
  where
    zeroEval : ∀ x → eval x (1ℚ ∷ rs) ≡ 0ℚ
    zeroEval x = trans (sym (h x))
      (trans (cong (eval x (1ℚ ∷ ps) ⊗_)
        (trans (sym (evalTrim x q)) (cong (eval x) tq)))
        (RP.*-zeroʳ _))
... | a ∷ as with mulLeading 1ℚ ps a as RP.1≢0
  (canonicalHead a as (subst Canonical tq (trimIdempotent q)))
...   | cs , prodEq , prodLen = as , cong (_∷ as) headOne
  where
    productEval : ∀ x → eval x (mul (1ℚ ∷ ps) (a ∷ as)) ≡ eval x (1ℚ ∷ rs)
    productEval x = trans (evalMul x (1ℚ ∷ ps) (a ∷ as))
      (trans (cong (eval x (1ℚ ∷ ps) ⊗_)
        (trans (sym (cong (eval x) tq)) (evalTrim x q))) (h x))

    canonicalProduct : trim ((1ℚ ⊗ a) ∷ cs) ≡ (1ℚ ⊗ a) ∷ cs
    canonicalProduct = trimNonzero _ _ (nonzeroProduct 1ℚ a RP.1≢0
      (canonicalHead a as (subst Canonical tq (trimIdempotent q))))

    literalProduct : (1ℚ ⊗ a) ∷ cs ≡ 1ℚ ∷ rs
    literalProduct = trans (sym canonicalProduct)
      (trans (cong trim (sym prodEq))
        (trans (evalExtensional (mul (1ℚ ∷ ps) (a ∷ as)) (1ℚ ∷ rs) productEval)
          (trimNonzero 1ℚ rs RP.1≢0)))

    headOne : a ≡ 1ℚ
    headOne = trans (sym (RP.*-identityˡ a)) (cong headOrZero literalProduct)

exactMonicCanonical : ∀ ps r q →
  exactQuotient (1ℚ ∷ ps) r ≡ just q → Canonical q
exactMonicCanonical ps r q h with divide (1ℚ ∷ ps) r in hd
... | nothing = ⊥-elim (impossible h)
  where
    impossible : nothing ≡ just q → ⊥
    impossible ()
... | just (division u []) with h
...   | refl = ExactMonic.divideCanonical ps r (division u []) hd
exactMonicCanonical ps r q h | just (division u (a ∷ as)) =
  ⊥-elim (impossible h)
  where
    impossible : nothing ≡ just q → ⊥
    impossible ()

exactMonicQuotient : ∀ ps rs q →
  exactQuotient (1ℚ ∷ ps) (1ℚ ∷ rs) ≡ just q →
  Σ Poly (λ qs → q ≡ 1ℚ ∷ qs)
exactMonicQuotient ps rs q h with monicQuotientEval ps rs q
  (exactQuotientEval (1ℚ ∷ ps) (1ℚ ∷ rs) q h)
... | qs , eq = qs , trans (sym (exactMonicCanonical ps (1ℚ ∷ rs) q h)) eq

removeMonic : ∀ n ds rs q → MonicTable ds →
  removeProperDivisors n ds (1ℚ ∷ rs) ≡ just q →
  Σ Poly (λ qs → q ≡ 1ℚ ∷ qs)
removeMonic n [] rs .(1ℚ ∷ rs) emptyTable refl = rs , refl
removeMonic n ((d , 1ℚ ∷ ps) ∷ ds) rs q (monicEntry .d .ps .ds mt) h
  with divides d n
... | false = removeMonic n ds rs q mt h
... | true with exactQuotient (1ℚ ∷ ps) (1ℚ ∷ rs) in he
...   | nothing = ⊥-elim (impossible h)
  where
    impossible : nothing ≡ just q → ⊥
    impossible ()
...   | just v with exactMonicQuotient ps rs v he
...     | vs , refl = removeMonic n ds vs q mt h


-- The degree of the ACTUAL proper-factor list is the sum of the
-- degrees of its selected monic factors. Constants count as degree 0.
-- This separates the arithmetic divisor-count theorem from polynomial
-- multiplication and does not assume a positive degree for any factor.
selectedDegree : Nat → Table → Nat
selectedDegree n [] = zero
selectedDegree n ((d , p) ∷ ds) with divides d n
... | false = selectedDegree n ds
... | true = pred (length p) + selectedDegree n ds

monicMulDegree : ∀ as bs → Σ Poly (λ cs →
  (mul (1ℚ ∷ as) (1ℚ ∷ bs) ≡ 1ℚ ∷ cs) ×
  (length cs ≡ length as + length bs))
monicMulDegree as bs with mulLeading 1ℚ as 1ℚ bs RP.1≢0 RP.1≢0
... | cs , eq , len = cs ,
  trans eq (cong (_∷ cs) (RP.*-identityˡ 1ℚ)) ,
  trans len (+-comm (length bs) (length as))

selectedMonicDegree : ∀ n ds → MonicTable ds →
  Σ Poly (λ cs → (factorList n ds ≡ 1ℚ ∷ cs) ×
    (length cs ≡ selectedDegree n ds))
selectedMonicDegree n [] emptyTable = [] , refl , refl
selectedMonicDegree n ((d , 1ℚ ∷ ps) ∷ ds) (monicEntry .d .ps .ds mt)
  with divides d n | selectedMonicDegree n ds mt
... | false | cs , eq , len = cs , eq , len
... | true | cs , eq , len with monicMulDegree ps cs
...   | rs , product , degree = rs ,
  trans (cong (mul (1ℚ ∷ ps)) eq) product ,
  trans degree (cong (length ps +_) len)
