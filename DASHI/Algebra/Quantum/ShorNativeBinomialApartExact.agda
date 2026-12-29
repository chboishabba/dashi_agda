module DASHI.Algebra.Quantum.ShorNativeBinomialApartExact where

-- Binomial Euclid and geometric quotient separation on the SAME Poly.
-- No polynomial gcd, derivative, irreducibility or complex root oracle.
open import DASHI.Core.Prelude
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ)
import Data.Rational.Base as Rat
import Data.Rational.Properties as RP
open import Data.Rational.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; :-_; con; _:=_)
open import Relation.Nullary using (yes; no)
open import DASHI.Algebra.Quantum.ShorGeneralCyclotomicReductionExact
open import DASHI.Algebra.Quantum.ShorGeneralCyclotomicEvaluationExact
open import DASHI.Algebra.Quantum.ShorRationalPolynomialExtensionalityExact using (constantEval; nextAbove)
open import DASHI.Algebra.Quantum.ShorNativeProperProductExact

natQ : Nat → ℚ
natQ zero = 0ℚ
natQ (suc k) = natQ k ⊕ 1ℚ

natQNonnegative : ∀ k → Rat._≤_ 0ℚ (natQ k)
natQNonnegative zero = RP.≤-refl
natQNonnegative (suc k) = RP.<⇒≤ (RP.≤-<-trans (natQNonnegative k) (nextAbove (natQ k)))

natQPositive : ∀ k → Rat._<_ 0ℚ (natQ (suc k))
natQPositive k = RP.≤-<-trans (natQNonnegative k) (nextAbove (natQ k))

geomExtra : Nat → Nat → Poly
geomExtra d zero = []
geomExtra d (suc k) = add (natQ k ∷ []) (shift (geomExtra d k) d)

geomOffset : ∀ d k x → eval x (geom d k) ≡
  natQ k ⊕ eval x (xnMinusOne d) ⊗ eval x (geomExtra d k)
geomOffset d zero x = sym (trans (cong (0ℚ ⊕_) (RP.*-zeroʳ _)) (RP.+-identityˡ _))
geomOffset d (suc k) x = trans
  (trans (evalAdd x oneP (shift (geom d k) d))
    (cong₂ _⊕_ (constantEval x 1ℚ) (evalShift x (geom d k) d)))
  (trans (cong (λ y → 1ℚ ⊕ y ⊗ pow x d) (geomOffset d k x))
    (trans (cong (λ y → 1ℚ ⊕ (natQ k ⊕ y ⊗ eval x (geomExtra d k)) ⊗ pow x d)
      (binomialEval d x))
      (trans (solve 3 (λ a z h →
        con 1ℚ :+ (a :+ (z :+ con (negR 1ℚ)) :* h) :* z :=
        a :+ con 1ℚ :+ (z :+ con (negR 1ℚ)) :* (a :+ h :* z))
        refl (natQ k) (pow x d) (eval x (geomExtra d k)))
        (cong (natQ (suc k) ⊕_)
          (cong₂ _⊗_ (sym (binomialEval d x))
            (sym (trans (evalAdd x (natQ k ∷ []) (shift (geomExtra d k) d))
              (cong₂ _⊕_ (constantEval x (natQ k)) (evalShift x (geomExtra d k) d)))))))))

-- G_d,k = k + (X^d-1) H_d,k. Positive k has an actual rational
-- inverse, hence the geometric quotient is apart from the binomial.
geomApart : ∀ d k → ApartP (xnMinusOne d) (geom d (suc k))
geomApart d k = scale (negR inv) (geomExtra d (suc k)) , inv ∷ [] , witness
  where
    a = natQ (suc k)
    nonzero : ¬ (a ≡ 0ℚ)
    nonzero h = RP.<⇒≢ (natQPositive k) (sym h)
    nz = Rat.≢-nonZero nonzero
    inv = Rat.1/_ a {{nz}}

    witness : ∀ x → eval x (xnMinusOne d) ⊗
      eval x (scale (negR inv) (geomExtra d (suc k))) ⊕
      eval x (geom d (suc k)) ⊗ eval x (inv ∷ []) ≡ 1ℚ
    witness x = trans (cong₂ _⊕_
      (cong (eval x (xnMinusOne d) ⊗_) (evalScale x (negR inv) (geomExtra d (suc k))))
      (cong₂ _⊗_ (geomOffset d (suc k) x) (constantEval x inv)))
      (trans (solve 4 (λ p h a v → p :* ((:- v) :* h) :+ (a :+ p :* h) :* v := v :* a)
        refl (eval x (xnMinusOne d)) (eval x (geomExtra d (suc k))) a inv)
        (RP.*-inverseˡ a {{nz}}))

binomialAdd : ∀ d r x → eval x (xnMinusOne (d + r)) ≡
  eval x (xnMinusOne d) ⊗ pow x r ⊕ eval x (xnMinusOne r)
binomialAdd d r x = trans (binomialEval (d + r) x)
  (trans (cong (_⊕ negR 1ℚ) (powAdd x d r))
    (trans (solve 2 (λ p q → p :* q :+ con (negR 1ℚ) :=
      (p :+ con (negR 1ℚ)) :* q :+ (q :+ con (negR 1ℚ))) refl (pow x d) (pow x r))
      (cong₂ _⊕_ (cong (_⊗ pow x r) (sym (binomialEval d x))) (sym (binomialEval r x)))))

-- A positive common exponent with divisibility AND an actual
-- binomial Bezout relation. Greatest-divisor uniqueness is unnecessary.
record Common (d e : Nat) : Set where
  constructor common
  field
    gIndex leftK rightK : Nat
    leftEq : d ≡ leftK * suc gIndex
    rightEq : e ≡ rightK * suc gIndex
    u v : Poly
    relation : ∀ x → eval x (xnMinusOne (suc gIndex)) ≡
      eval x (xnMinusOne d) ⊗ eval x u ⊕ eval x (xnMinusOne e) ⊗ eval x v
open Common

commonEqual : ∀ d → Common (suc d) (suc d)
commonEqual d = common d 1 1 (sym (+-identityʳ _)) (sym (+-identityʳ _))
  oneP [] λ x → sym (trans
    (cong₂ _⊕_ (trans (cong (eval x (xnMinusOne (suc d)) ⊗_) (constantEval x 1ℚ)) (RP.*-identityʳ _))
      (RP.*-zeroʳ _)) (RP.+-identityʳ _))

commonSwap : ∀ d e → Common d e → Common e d
commonSwap d e (common g a b da eb u v h) =
  common g b a eb da v u λ x → trans (h x) (RP.+-comm _ _)

commonStep : ∀ d r → Common d r → Common d (d + r)
commonStep d r (common g a b da rb u v h) =
  common g a (a + b) da
    (trans (cong₂ _+_ da rb) (sym (*-distribʳ-+ (suc g) a b)))
    (add u (neg (shift v r))) v witness
  where
    witness : ∀ x → eval x (xnMinusOne (suc g)) ≡
      eval x (xnMinusOne d) ⊗ eval x (add u (neg (shift v r))) ⊕
      eval x (xnMinusOne (d + r)) ⊗ eval x v
    witness x = trans (h x) (sym (trans
      (cong₂ _⊕_
        (cong (eval x (xnMinusOne d) ⊗_)
          (trans (evalAdd x u (neg (shift v r)))
            (cong (eval x u ⊕_)
              (trans (evalScale x (negR 1ℚ) (shift v r))
                (cong (negR 1ℚ ⊗_) (evalShift x v r))))))
        (cong (_⊗ eval x v) (binomialAdd d r x)))
      (solve 5 (λ p q u v z →
        p :* (u :+ con (negR 1ℚ) :* (v :* z)) :+ (p :* z :+ q) :* v :=
        p :* u :+ q :* v) refl (eval x (xnMinusOne d)) (eval x (xnMinusOne r))
          (eval x u) (eval x v) (pow x r))))

-- Fuel is the sum of predecessor indices. Subtraction of the smaller
-- positive exponent strictly decreases it; no termination override.
predLe : ∀ {a b} → suc a ≤ suc b → a ≤ b
predLe (s≤s h) = h

differenceAdd : ∀ d e r → d < e → e ∸ d ≡ suc r → d + suc r ≡ e
differenceAdd d e r lt eq = trans (+-comm d (suc r))
  (trans (cong (_+ d) (sym eq)) (m∸n+n≡m (<⇒≤ lt)))

differenceFuel : ∀ d e r fuel → d + e ≤ suc fuel → d + suc r ≡ e → d + r ≤ fuel
differenceFuel d e r fuel bound eq = predLe
  (subst (_≤ suc fuel) (trans (sym eq) (+-suc d r))
    (≤-trans (m≤n+m e d) bound))

commonFuel : ∀ fuel d e → d + e ≤ fuel → Common (suc d) (suc e)
commonFuel zero zero zero le = commonEqual zero
commonFuel zero zero (suc e) ()
commonFuel zero (suc d) e ()
commonFuel (suc fuel) d e bound with d <? e
... | yes lt with e ∸ d in de
...   | zero = ⊥-elim (<⇒≱ lt (m∸n≡0⇒m≤n de))
...   | suc r = subst (Common (suc d)) (cong suc eq)
      (commonStep (suc d) (suc r) (commonFuel fuel d r (differenceFuel d e r fuel bound eq)))
  where
    eq = differenceAdd d e r lt de
commonFuel (suc fuel) d e bound | no nd with e <? d
... | yes lt with d ∸ e in de
...   | zero = ⊥-elim (<⇒≱ lt (m∸n≡0⇒m≤n de))
...   | suc r = commonSwap (suc e) (suc d)
      (subst (Common (suc e)) (cong suc eq)
        (commonStep (suc e) (suc r) (commonFuel fuel e r
          (differenceFuel e d r fuel (subst (_≤ suc fuel) (+-comm d e) bound) eq))))
  where
    eq = differenceAdd e d r lt de
commonFuel (suc fuel) d e bound | no nd | no ne =
  subst (Common (suc d)) (cong suc (≤-antisym (≮⇒≥ ne) (≮⇒≥ nd))) (commonEqual d)

commonBinomial : ∀ d e → Common (suc d) (suc e)
commonBinomial d e = commonFuel (d + e) d e ≤-refl

-- Restrict a Bezout witness to any actual divisor of its second
-- polynomial: p*u + (r*q)*v = 1 gives p*u+r*(q*v)=1.
apartDivisor : ∀ p q r → ApartP p q → DividesP r q → ApartP p r
apartDivisor p q r (u , v , h) (a , ha) = u , mul a v , λ x →
  trans (cong (eval x p ⊗ eval x u ⊕_)
    (trans (cong (eval x r ⊗_) (evalMul x a v))
      (trans (sym (RP.*-assoc (eval x r) (eval x a) (eval x v)))
        (cong (_⊗ eval x v) (sym (ha x)))))) (h x)
