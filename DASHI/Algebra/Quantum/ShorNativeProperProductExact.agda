module DASHI.Algebra.Quantum.ShorNativeProperProductExact where

-- Actual native high-to-low rational lists. Divisibility and apartness
-- carry literal polynomial witnesses, with all-rational evaluation laws.
open import DASHI.Core.Prelude
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ)
import Data.Rational.Properties as RP
open import Data.Rational.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; :-_; con; _:=_)
open import DASHI.Algebra.Quantum.ShorGeneralCyclotomicReductionExact
open import DASHI.Algebra.Quantum.ShorGeneralCyclotomicEvaluationExact
open import DASHI.Algebra.Quantum.ShorGeneralCyclotomicDivisorIndexExact using (soundDivides)
open import DASHI.Algebra.Quantum.ShorRationalPolynomialExtensionalityExact using (constantEval)
open import DASHI.Algebra.Quantum.ShorNativeMonicFactorReceiptExact using (factorList; factorListEval)
open import DASHI.Algebra.Quantum.ShorNativeFamilyIndexWeldExact

oneP : Poly
oneP = 1ℚ ∷ []

DividesP : Poly → Poly → Set
DividesP p f = Σ Poly (λ a → ∀ x → eval x f ≡ eval x p ⊗ eval x a)

ApartP : Poly → Poly → Set
ApartP p q = Σ Poly (λ u → Σ Poly (λ v → ∀ x →
  eval x p ⊗ eval x u ⊕ eval x q ⊗ eval x v ≡ 1ℚ))

dividesTrans : ∀ p q f → DividesP p q → DividesP q f → DividesP p f
dividesTrans p q f (a , ha) (b , hb) = mul a b , λ x →
  trans (hb x) (trans (cong (_⊗ eval x b) (ha x))
    (trans (RP.*-assoc (eval x p) (eval x a) (eval x b))
      (cong (eval x p ⊗_) (sym (evalMul x a b)))))

apartSym : ∀ p q → ApartP p q → ApartP q p
apartSym p q (u , v , h) = v , u , λ x →
  trans (RP.+-comm _ _) (h x)

-- If p|f, q|f and p*u+q*v=1, the product quotient is u*b+v*a,
-- where f=p*a=q*b. No gcd oracle or cancellation by a zero value.
combineDivides : ∀ p q f → DividesP p f → DividesP q f →
  ApartP p q → DividesP (mul p q) f
combineDivides p q f (a , ha) (b , hb) (u , v , h) =
  add (mul u b) (mul v a) , witness
  where
    rearrange : ∀ p q a b u v →
      (p ⊗ q) ⊗ (u ⊗ b ⊕ v ⊗ a) ≡
      (p ⊗ u) ⊗ (q ⊗ b) ⊕ (q ⊗ v) ⊗ (p ⊗ a)
    rearrange p q a b u v = solve 6
      (λ p q a b u v → (p :* q) :* (u :* b :+ v :* a) :=
        (p :* u) :* (q :* b) :+ (q :* v) :* (p :* a)) refl p q a b u v

    witness : ∀ x → eval x f ≡ eval x (mul p q) ⊗
      eval x (add (mul u b) (mul v a))
    witness x = sym (trans
      (cong₂ _⊗_ (evalMul x p q)
        (trans (evalAdd x (mul u b) (mul v a))
          (cong₂ _⊕_ (evalMul x u b) (evalMul x v a))))
      (trans (rearrange (eval x p) (eval x q) (eval x a) (eval x b) (eval x u) (eval x v))
        (trans (cong₂ _⊕_
          (cong (eval x p ⊗ eval x u ⊗_) (sym (hb x)))
          (cong (eval x q ⊗ eval x v ⊗_) (sym (ha x))))
          (trans (sym (RP.*-distribʳ-+ (eval x f) (eval x p ⊗ eval x u)
            (eval x q ⊗ eval x v)))
            (trans (cong (_⊗ eval x f) (h x)) (RP.*-identityˡ _))))))

-- Multiply two literal Bezout identities sharing the same right factor.
multiplyApart : ∀ p q r → ApartP p r → ApartP q r → ApartP (mul p q) r
multiplyApart p q r (u , v , h) (s , t , g) =
  mul u s , add (add (mul (mul p u) t) (mul (mul q s) v)) (mul (mul r v) t) , witness
  where
    expand : ∀ p q r u v s t →
      (p ⊗ q) ⊗ (u ⊗ s) ⊕
        r ⊗ ((p ⊗ u) ⊗ t ⊕ (q ⊗ s) ⊗ v ⊕ (r ⊗ v) ⊗ t) ≡
      (p ⊗ u ⊕ r ⊗ v) ⊗ (q ⊗ s ⊕ r ⊗ t)
    expand p q r u v s t = solve 7
      (λ p q r u v s t → (p :* q) :* (u :* s) :+
        r :* ((p :* u) :* t :+ (q :* s) :* v :+ (r :* v) :* t) :=
        (p :* u :+ r :* v) :* (q :* s :+ r :* t)) refl p q r u v s t

    w : Poly
    w = add (add (mul (mul p u) t) (mul (mul q s) v)) (mul (mul r v) t)

    wEval : ∀ x → eval x w ≡
      (eval x p ⊗ eval x u) ⊗ eval x t ⊕
      (eval x q ⊗ eval x s) ⊗ eval x v ⊕
      (eval x r ⊗ eval x v) ⊗ eval x t
    wEval x = trans (evalAdd x (add (mul (mul p u) t) (mul (mul q s) v)) (mul (mul r v) t))
      (cong₂ _⊕_
        (trans (evalAdd x (mul (mul p u) t) (mul (mul q s) v))
          (cong₂ _⊕_
            (trans (evalMul x (mul p u) t) (cong (_⊗ eval x t) (evalMul x p u)))
            (trans (evalMul x (mul q s) v) (cong (_⊗ eval x v) (evalMul x q s)))))
        (trans (evalMul x (mul r v) t) (cong (_⊗ eval x t) (evalMul x r v))))

    witness : ∀ x → eval x (mul p q) ⊗ eval x (mul u s) ⊕ eval x r ⊗ eval x w ≡ 1ℚ
    witness x = trans (cong₂ _⊕_
      (cong₂ _⊗_ (evalMul x p q) (evalMul x u s))
      (cong (eval x r ⊗_) (wEval x)))
      (trans (expand (eval x p) (eval x q) (eval x r) (eval x u) (eval x v) (eval x s) (eval x t))
        (trans (cong₂ _⊗_ (h x) (g x)) (RP.*-identityˡ 1ℚ)))

productP : List Poly → Poly
productP [] = oneP
productP (p ∷ ps) = mul p (productP ps)

data AllDivides (f : Poly) : List Poly → Set where
  dvdNil : AllDivides f []
  dvdCons : ∀ {p ps} → DividesP p f → AllDivides f ps → AllDivides f (p ∷ ps)

data AllApart (p : Poly) : List Poly → Set where
  apartNil : AllApart p []
  apartCons : ∀ {q qs} → ApartP p q → AllApart p qs → AllApart p (q ∷ qs)

data PairwiseApart : List Poly → Set where
  pairNil : PairwiseApart []
  pairCons : ∀ {p ps} → AllApart p ps → PairwiseApart ps → PairwiseApart (p ∷ ps)

apartOne : ∀ p → ApartP p oneP
apartOne p = [] , oneP , λ x →
  trans (cong₂ _⊕_ (RP.*-zeroʳ (eval x p))
    (cong₂ _⊗_ (constantEval x 1ℚ) (constantEval x 1ℚ)))
    (trans (RP.+-identityˡ _) (RP.*-identityˡ 1ℚ))

apartProduct : ∀ p ps → AllApart p ps → ApartP p (productP ps)
apartProduct p [] apartNil = apartOne p
apartProduct p (q ∷ qs) (apartCons h hs) = apartSym (productP (q ∷ qs)) p
  (multiplyApart q (productP qs) p (apartSym p q h)
    (apartSym p (productP qs) (apartProduct p qs hs)))

productDivides : ∀ f ps → AllDivides f ps → PairwiseApart ps → DividesP (productP ps) f
productDivides f [] dvdNil pairNil = f , λ x →
  sym (trans (cong (_⊗ eval x f) (constantEval x 1ℚ)) (RP.*-identityˡ _))
productDivides f (p ∷ ps) (dvdCons hp hs) (pairCons ap aps) =
  combineDivides p (productP ps) f hp (productDivides f ps hs aps) (apartProduct p ps ap)

-- Construct the geometric quotient for EVERY selected positive divisor.
geom : Nat → Nat → Poly
geom d zero = []
geom d (suc k) = add oneP (shift (geom d k) d)

zeroBinomial : 1ℚ ⊕ negR 1ℚ ≡ 0ℚ
zeroBinomial = solve 1 (λ z → z :+ (:- z) := con 0ℚ) refl 1ℚ

binomialEval : ∀ n x → eval x (xnMinusOne n) ≡ pow x n ⊕ negR 1ℚ
binomialEval zero x = sym zeroBinomial
binomialEval (suc n) x = xnEval n x

geomStep : ∀ z w g → w ⊕ negR 1ℚ ≡ (z ⊕ negR 1ℚ) ⊗ g →
  z ⊗ w ⊕ negR 1ℚ ≡ (z ⊕ negR 1ℚ) ⊗ (1ℚ ⊕ g ⊗ z)
geomStep z w g h = trans
  (solve 2 (λ z w → z :* w :+ con (negR 1ℚ) :=
    z :* (w :+ con (negR 1ℚ)) :+ (z :+ con (negR 1ℚ))) refl z w)
  (trans (cong (λ a → z ⊗ a ⊕ (z ⊕ negR 1ℚ)) h)
    (solve 2 (λ z g → z :* ((z :+ con (negR 1ℚ)) :* g) :+ (z :+ con (negR 1ℚ)) :=
      (z :+ con (negR 1ℚ)) :* (con 1ℚ :+ g :* z)) refl z g))

geomEval : ∀ d k x → pow x (k * d) ⊕ negR 1ℚ ≡
  (pow x d ⊕ negR 1ℚ) ⊗ eval x (geom d k)
geomEval d zero x = trans zeroBinomial (sym (RP.*-zeroʳ _))
geomEval d (suc k) x = trans (cong (_⊕ negR 1ℚ) (powAdd x d (k * d)))
  (trans (geomStep (pow x d) (pow x (k * d)) (eval x (geom d k)) (geomEval d k x))
    (cong ((pow x d ⊕ negR 1ℚ) ⊗_)
      (sym (trans (evalAdd x oneP (shift (geom d k) d))
        (cong₂ _⊕_ (constantEval x 1ℚ) (evalShift x (geom d k) d))))))

binomialDivides : ∀ d k → DividesP (xnMinusOne d) (xnMinusOne (k * d))
binomialDivides d k = geom d k , λ x →
  trans (binomialEval (k * d) x)
    (trans (geomEval d k x) (cong (_⊗ eval x (geom d k)) (sym (binomialEval d x))))

selectedPolys : Nat → Table → List Poly
selectedPolys n [] = []
selectedPolys n ((d , p) ∷ ds) with divides d n
... | false = selectedPolys n ds
... | true = p ∷ selectedPolys n ds

selectedProduct : ∀ n ds x → eval x (productP (selectedPolys n ds)) ≡ factorProduct n ds x
selectedProduct n [] x = constantEval x 1ℚ
selectedProduct n ((d , p) ∷ ds) x with divides d n
... | false = selectedProduct n ds x
... | true = trans (evalMul x p (productP (selectedPolys n ds)))
  (cong (eval x p ⊗_) (selectedProduct n ds x))

headDivides : ∀ n prev phi →
  (∀ x → factorProduct (suc n) prev x ⊗ eval x phi ≡ eval x (xnMinusOne (suc n))) →
  DividesP phi (xnMinusOne (suc n))
headDivides n prev phi h = factorList (suc n) prev , λ x →
  trans (sym (h x))
    (trans (RP.*-comm _ _) (cong (eval x phi ⊗_) (sym (factorListEval (suc n) prev x))))

selectedDivides : ∀ N {k t} → BuiltThrough k t →
  AllDivides (xnMinusOne N) (selectedPolys N t)
selectedDivides N builtZero = dvdNil
selectedDivides N (builtNext {n} {prev} {phi} old step h) with divides (suc n) N in eq
... | false = selectedDivides N old
... | true with soundDivides n N eq
...   | k , multiple = dvdCons
  (dividesTrans phi (xnMinusOne (suc n)) (xnMinusOne N)
    (headDivides n prev phi h)
    (subst (λ j → DividesP (xnMinusOne (suc n)) (xnMinusOne j)) (sym multiple)
      (binomialDivides (suc n) k)))
  (selectedDivides N old)

-- All individual divisibilities are now constructed from the original
-- successful prefix. The remaining universal obligation is pairwise
-- Bezout among its selected proper-order factors, not totality assumed
-- at the very step under construction.
ProperApart : Set
ProperApart = ∀ n prev → BuiltThrough n prev →
  PairwiseApart (selectedPolys (suc n) prev)

apartProductTotal : ProperApart → ProductTotal
apartProductTotal pay n prev old with productDivides (xnMinusOne (suc n))
  (selectedPolys (suc n) prev) (selectedDivides (suc n) old) (pay n prev old)
... | q , h = q , λ x →
  trans (h x) (cong (_⊗ eval x q) (selectedProduct (suc n) prev x))

familyFromProperApart : ProperApart → Σ (Nat → Poly) SelectedFamilyLaw
familyFromProperApart pay = totalFamily (productTotalBuild (apartProductTotal pay))
