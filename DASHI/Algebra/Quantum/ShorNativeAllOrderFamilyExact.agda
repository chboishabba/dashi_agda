module DASHI.Algebra.Quantum.ShorNativeAllOrderFamilyExact where

-- Complete constructive induction on the ORIGINAL predecessor table.
-- The proof is source-written; kernel acceptance must be executed.
open import DASHI.Core.Prelude
open import Data.Maybe.Base using (just)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ)
import Data.Rational.Properties as RP
open import Data.Rational.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; con; _:=_)
open import Relation.Nullary using (yes; no)
open import Data.List.Base using (length; replicate; _++_)
import Data.List.Properties as LP
open import DASHI.Algebra.Quantum.ShorGeneralCyclotomicReductionExact
open import DASHI.Algebra.Quantum.ShorGeneralCyclotomicEvaluationExact
open import DASHI.Algebra.Quantum.ShorGeneralCyclotomicDivisorIndexExact using (soundDivides; completeDivides)
open import DASHI.Algebra.Quantum.ShorRationalPolynomialExtensionalityExact using (constantEval; evalExtensional)
open import DASHI.Algebra.Quantum.ShorNativeMonicFactorReceiptExact using (monicCancel; factorList; factorListEval; familyTable; familyMonic;
    selectedDegree; selectedMonicDegree; monicMulDegree)
open import DASHI.Algebra.Quantum.ShorRationalPolynomialDegreeExact using (trimNonzero)
open import DASHI.Algebra.Quantum.ShorNativeFamilyIndexWeldExact
open import DASHI.Algebra.Quantum.ShorNativeProperProductExact
open import DASHI.Algebra.Quantum.ShorNativeBinomialApartExact

multipleBound : ∀ d k n → suc n ≡ k * suc d → suc d ≤ suc n
multipleBound d zero n ()
multipleBound d (suc k) n h = subst (suc d ≤_) (sym h) (m≤m+n (suc d) (k * suc d))

aboveFalse : ∀ d g → suc g < suc d → divides (suc d) (suc g) ≡ false
aboveFalse d g lt with divides (suc d) (suc g) in eq
... | false = refl
... | true with soundDivides d (suc g) eq
...   | k , h = ⊥-elim (<⇒≱ lt (multipleBound d k g h))

selfDivides : ∀ n → divides (suc n) (suc n) ≡ true
selfDivides n = completeDivides n (suc n) (1 , sym (+-identityʳ _))

-- For every earlier positive order the actual whole-table filter
-- reproduces its binomial; newer entries are too large to divide it.
completeAt : ∀ g {n t} → BuiltThrough n t → suc g ≤ n → ∀ x →
  factorProduct (suc g) t x ≡ eval x (xnMinusOne (suc g))
completeAt g builtZero ()
completeAt g (builtNext {n} {prev} {phi} old step conserved) le x
  with suc g <? suc n
... | yes lt rewrite aboveFalse n g lt = completeAt g old (predLe lt) x
... | no nt with ≤-antisym le (≮⇒≥ nt)
...   | refl rewrite selfDivides n = trans (RP.*-comm _ _) (conserved x)

-- Literal subset of selected divisors: g|N implies that every order
-- selected at g is also selected at N, on the SAME predecessor table.
filterWitness : ∀ g N k {n t} → N ≡ k * g → BuiltThrough n t →
  Σ Poly (λ q → ∀ x → factorProduct N t x ≡ factorProduct g t x ⊗ eval x q)
filterWitness g N k h builtZero = oneP , λ x →
  sym (trans (cong (1ℚ ⊗_) (constantEval x 1ℚ)) (RP.*-identityˡ 1ℚ))
filterWitness g N k h (builtNext {n} {prev} {phi} old step conserved)
  with divides (suc n) g in small | divides (suc n) N in large |
    filterWitness g N k h old
... | false | false | q , eq = q , eq
... | true | true | q , eq = q , λ x →
  trans (cong (eval x phi ⊗_) (eq x))
    (sym (RP.*-assoc (eval x phi) (factorProduct g prev x) (eval x q)))
... | false | true | q , eq = mul phi q , λ x →
  trans (cong (eval x phi ⊗_) (eq x))
    (trans (solve 3 (λ a b c → a :* (b :* c) := b :* (a :* c))
      refl (eval x phi) (factorProduct g prev x) (eval x q))
      (cong (factorProduct g prev x ⊗_) (sym (evalMul x phi q))))
... | true | false | q , eq with soundDivides n g small
...   | j , jg = ⊥-elim (impossible (trans (sym large) selected))
  where
    multiple : N ≡ (k * j) * suc n
    multiple = trans h (trans (cong (k *_) jg) (sym (*-assoc k j (suc n))))
    selected : divides (suc n) N ≡ true
    selected = completeDivides n N (k * j , multiple)
    impossible : false ≡ true → ⊥
    impossible ()

oldContains : ∀ g N k {n t} → N ≡ k * suc g → BuiltThrough n t →
  suc g ≤ n → DividesP (xnMinusOne (suc g)) (factorList N t)
oldContains g N k {t = t} h old le with filterWitness (suc g) N k h old
... | q , eq = q , λ x →
  trans (factorListEval N t x) (trans (eq x)
    (cong (_⊗ eval x q) (completeAt g old le x)))

-- Equality after multiplying by a nonzero monic list is reflected by
-- the EXISTING monicCancel theorem; pointwise division at roots is
-- not used. This pays the geometric complement for the new factor.
cancelBinomial : ∀ g a b →
  (∀ x → eval x (xnMinusOne (suc g)) ⊗ eval x a ≡
    eval x (xnMinusOne (suc g)) ⊗ eval x b) →
  ∀ x → eval x a ≡ eval x b
cancelBinomial g a b h x = trans (sym (evalTrim x a))
  (trans (cong (eval x)
    (monicCancel (replicate g 0ℚ ++ (negR 1ℚ ∷ [])) a b h))
    (evalTrim x b))

complementDivides : ∀ n g k prev phi → BuiltThrough n prev →
  suc g ≤ n → suc n ≡ k * suc g →
  (∀ x → factorProduct (suc n) prev x ⊗ eval x phi ≡ eval x (xnMinusOne (suc n))) →
  DividesP phi (geom (suc g) k)
complementDivides n g k prev phi old le nk conserved
  with oldContains g (suc n) k nk old le
... | r , hr = r , λ x → trans (cancelBinomial g (geom (suc g) k) (mul phi r) equation x) (evalMul x phi r)
  where
    equation : ∀ x → eval x (xnMinusOne (suc g)) ⊗ eval x (geom (suc g) k) ≡
      eval x (xnMinusOne (suc g)) ⊗ eval x (mul phi r)
    equation x = trans (sym (snd (binomialDivides (suc g) k) x))
      (trans (cong (λ j → eval x (xnMinusOne j)) (sym nk))
        (trans (sym (conserved x))
          (trans (cong (_⊗ eval x phi)
            (trans (sym (factorListEval (suc n) prev x)) (hr x)))
            (trans (RP.*-assoc (eval x (xnMinusOne (suc g))) (eval x r) (eval x phi))
              (cong (eval x (xnMinusOne (suc g)) ⊗_)
                (trans (RP.*-comm _ _) (sym (evalMul x phi r))))))))

-- A Bezout relation for the common binomial transfers through the
-- actual divisibility witnesses of the two factors.
transferApart : ∀ p q a b c →
  DividesP p a → DividesP q b →
  (Σ Poly (λ u → Σ Poly (λ v → ∀ x →
    eval x c ≡ eval x a ⊗ eval x u ⊕ eval x b ⊗ eval x v))) →
  ApartP c q → ApartP p q
transferApart p q a b c (s , hs) (t , ht) (u , v , hc) (l , r , h) =
  mul (mul s u) l , add (mul (mul t v) l) r , witness
  where
    combine : ∀ p q s t u v l r →
      p ⊗ ((s ⊗ u) ⊗ l) ⊕ q ⊗ ((t ⊗ v) ⊗ l ⊕ r) ≡
      ((p ⊗ s) ⊗ u ⊕ (q ⊗ t) ⊗ v) ⊗ l ⊕ q ⊗ r
    combine p q s t u v l r = solve 8
      (λ p q s t u v l r → p :* ((s :* u) :* l) :+ q :* ((t :* v) :* l :+ r) :=
        ((p :* s) :* u :+ (q :* t) :* v) :* l :+ q :* r) refl p q s t u v l r

    witness : ∀ x → eval x p ⊗ eval x (mul (mul s u) l) ⊕
      eval x q ⊗ eval x (add (mul (mul t v) l) r) ≡ 1ℚ
    witness x = trans (cong₂ _⊕_
      (cong (eval x p ⊗_)
        (trans (evalMul x (mul s u) l) (cong (_⊗ eval x l) (evalMul x s u))))
      (cong (eval x q ⊗_) (trans (evalAdd x (mul (mul t v) l) r)
        (cong (_⊕ eval x r) (trans (evalMul x (mul t v) l) (cong (_⊗ eval x l) (evalMul x t v)))))))
      (trans (combine (eval x p) (eval x q) (eval x s) (eval x t)
        (eval x u) (eval x v) (eval x l) (eval x r))
        (trans (cong (λ z → z ⊗ eval x l ⊕ eval x q ⊗ eval x r)
          (trans (cong₂ _⊕_ (cong (_⊗ eval x u) (sym (hs x)))
            (cong (_⊗ eval x v) (sym (ht x)))) (sym (hc x)))) (h x)))

-- For the new order n+1 and every preceding order d+1 <= n,
-- take a positive common divisor g of their binomials. The old
-- product contains P_g. The new factor divides its geometric
-- complement, so it is apart from P_g, hence from the old factor.
newApart : ∀ n prev phi d p → BuiltThrough n prev → suc d ≤ n →
  (∀ x → factorProduct (suc n) prev x ⊗ eval x phi ≡ eval x (xnMinusOne (suc n))) →
  DividesP p (xnMinusOne (suc d)) → ApartP phi p
newApart n prev phi d p old le conserved hp with commonBinomial d n
... | common g a zero da () u v relation
... | common g a (suc b) da nb u v relation = apartSym p phi
  (transferApart p phi (xnMinusOne (suc d)) (xnMinusOne (suc n))
    (xnMinusOne (suc g)) hp (headDivides n prev phi conserved)
    (u , v , relation)
    (apartDivisor (xnMinusOne (suc g)) (geom (suc g) (suc b)) phi
      (geomApart (suc g) b)
      (complementDivides n g (suc b) prev phi old
        (≤-trans (multipleBound g a d da) le) nb conserved)))

tablePolys : Table → List Poly
tablePolys [] = []
tablePolys ((d , p) ∷ ps) = p ∷ tablePolys ps

allNewApart : ∀ n prev phi → BuiltThrough n prev →
  (∀ x → factorProduct (suc n) prev x ⊗ eval x phi ≡ eval x (xnMinusOne (suc n))) →
  ∀ {k t} → BuiltThrough k t → k ≤ n → AllApart phi (tablePolys t)
allNewApart n prev phi old conserved builtZero le = apartNil
allNewApart n prev phi old conserved (builtNext {d} {ds} {p} smaller step hp) le =
  apartCons (newApart n prev phi d p old le conserved (headDivides d ds p hp))
    (allNewApart n prev phi old conserved smaller (≤-trans (n≤1+n d) le))

tablePairwise : ∀ {n t} → BuiltThrough n t → PairwiseApart (tablePolys t)
tablePairwise builtZero = pairNil
tablePairwise (builtNext {n} {prev} {phi} old step conserved) =
  pairCons (allNewApart n prev phi old conserved old ≤-refl) (tablePairwise old)

filterAllApart : ∀ N p t → AllApart p (tablePolys t) → AllApart p (selectedPolys N t)
filterAllApart N p [] apartNil = apartNil
filterAllApart N p ((d , q) ∷ qs) (apartCons h hs) with divides d N
... | false = filterAllApart N p qs hs
... | true = apartCons h (filterAllApart N p qs hs)

filterPairwise : ∀ N t → PairwiseApart (tablePolys t) → PairwiseApart (selectedPolys N t)
filterPairwise N [] pairNil = pairNil
filterPairwise N ((d , p) ∷ ps) (pairCons h hs) with divides d N
... | false = filterPairwise N ps hs
... | true = pairCons (filterAllApart N p ps h) (filterPairwise N ps hs)

nativeProperApart : ProperApart
nativeProperApart n prev old = filterPairwise (suc n) prev (tablePairwise old)

-- No extra all-order family premise. Every step computes its actual
-- predecessor table and pays the proper product by native witnesses.
nativeBuildTotal : BuildTotal
nativeBuildTotal = productTotalBuild (apartProductTotal nativeProperApart)

nativeFamily : Σ (Nat → Poly) SelectedFamilyLaw
nativeFamily = totalFamily nativeBuildTotal

nativeTails : Nat → Poly
nativeTails = fst nativeFamily

nativeLaw : SelectedFamilyLaw nativeTails
nativeLaw = snd nativeFamily

module Normalization = FoldedNormalization nativeTails nativeLaw

nativeFoldedTotal : ∀ n → Σ Poly (λ r →
  normalizationNumeratorFolded (suc n) ≡ just (r , 2 * suc n))
nativeFoldedTotal = Normalization.foldedTotal


-- A degree recurrence on the literal native family, not a degree
-- assumption attached to the quotient carrier.
nativeDegree : Nat → Nat
nativeDegree k = length (nativeTails k)

degreePrefix : (Nat → Nat) → Nat → Nat → Nat
degreePrefix f N zero = zero
degreePrefix f N (suc k) with divides (suc k) N
... | false = degreePrefix f N k
... | true = f k + degreePrefix f N k

selectedDegreeExact : ∀ N k →
  selectedDegree N (familyTable nativeTails k) ≡ degreePrefix nativeDegree N k
selectedDegreeExact N zero = refl
selectedDegreeExact N (suc k) with divides (suc k) N
... | false = selectedDegreeExact N k
... | true = cong (nativeDegree k +_) (selectedDegreeExact N k)

nativeDegreeLaw : ∀ k → degreePrefix nativeDegree (suc k) k + nativeDegree k ≡ suc k
nativeDegreeLaw k with selectedMonicDegree (suc k) (familyTable nativeTails k)
  (familyMonic nativeTails k)
... | ps , eq , len with monicMulDegree ps (nativeTails k)
...   | rs , product , degree =
  trans (sym (cong (_+ nativeDegree k) (trans len (selectedDegreeExact (suc k) k))))
    (trans (sym degree) (trans (cong length tailsEq)
      (trans (LP.length-++ (replicate k 0ℚ))
        (trans (cong (_+ 1) (LP.length-replicate k {x = 0ℚ})) (+-comm k 1)))))
  where
    productEval : ∀ x → eval x (1ℚ ∷ rs) ≡ eval x (xnMinusOne (suc k))
    productEval x = trans (cong (eval x) (sym product))
      (trans (evalMul x (1ℚ ∷ ps) (1ℚ ∷ nativeTails k))
        (trans (cong (_⊗ eval x (1ℚ ∷ nativeTails k))
          (trans (cong (eval x) (sym eq))
            (trans (factorListEval (suc k) (familyTable nativeTails k) x)
              (factorSelected nativeTails (suc k) k x))))
          (trans (sym (nativeLaw k x)) (sym (xnEval k x)))))

    literal : 1ℚ ∷ rs ≡ xnMinusOne (suc k)
    literal = trans (sym (trimNonzero 1ℚ rs RP.1≢0))
      (trans (evalExtensional (1ℚ ∷ rs) (xnMinusOne (suc k)) productEval)
        (trimNonzero 1ℚ _ RP.1≢0))

    tailsEq : rs ≡ replicate k 0ℚ ++ (negR 1ℚ ∷ [])
    tailsEq = tailEq literal
      where
        tailEq : ∀ {as bs : Poly} → 1ℚ ∷ as ≡ 1ℚ ∷ bs → as ≡ bs
        tailEq refl = refl

-- Any arithmetic sequence satisfying the divisor-count recurrence
-- must be exactly the degree sequence. This proof is native and
-- requires no positivity or cyclotomic degree theorem as a premise.
DegreeLaw : (Nat → Nat) → Set
DegreeLaw f = ∀ k → degreePrefix f (suc k) k + f k ≡ suc k

module DegreeUniqueness (f : Nat → Nat) (law : DegreeLaw f) where
  Agree : Nat → Set
  Agree zero = ⊤
  Agree (suc k) = (nativeDegree k ≡ f k) × Agree k

  prefixAgree : ∀ N k → Agree k →
    degreePrefix nativeDegree N k ≡ degreePrefix f N k
  prefixAgree N zero h = refl
  prefixAgree N (suc k) (eq , h) with divides (suc k) N
  ... | false = prefixAgree N k h
  ... | true = cong₂ _+_ eq (prefixAgree N k h)

  agree : ∀ k → Agree k
  agree zero = tt
  agree (suc k) = head , agree k
    where
      head : nativeDegree k ≡ f k
      head = +-cancelˡ-≡ (degreePrefix f (suc k) k)
        (trans (cong (_+ nativeDegree k) (sym (prefixAgree (suc k) k (agree k))))
          (trans (nativeDegreeLaw k) (sym (law k))))

  exact : ∀ k → nativeDegree k ≡ f k
  exact k = fst (agree (suc k))

  positive : (∀ k → 0 < f k) → ∀ k → 0 < nativeDegree k
  positive pos k = subst (0 <_) (sym (exact k)) (pos k)

-- Remaining arithmetic payment: the positive divisor-count sequence
-- (Euler totient, including order one) inhabits DegreeLaw in Agda.
