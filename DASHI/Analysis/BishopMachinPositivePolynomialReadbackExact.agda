module DASHI.Analysis.BishopMachinPositivePolynomialReadbackExact where

-- Johl Brown / DASHI: exact finite coefficient and evaluation weld.
-- Positive polynomial coefficients use the existing rational carrier;
-- evaluation uses the original rational complex Horner implementation.
-- Classical phase twist Z=iX. Source-written, kernel acceptance pending.
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Bool using (true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_; -_; _≤_; fromℚᵘ)
open import Data.Rational.Tactic.RingSolver using (solve)
import Data.Nat.Base as N
import Data.Nat.Properties as NP
open import Relation.Nullary using (yes; no)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; trans; sym; subst)
import DASHI.Analysis.RationalFiniteDegreeCauchyDerivativeExact as F
import DASHI.Analysis.BishopMachinPositiveCompositionCoefficientsExact as C
import DASHI.Analysis.BishopMachinPositiveCompositionOrderExact as O
import DASHI.Analysis.BishopMachinFiniteCompositionPolynomialExact as P
import DASHI.Analysis.BishopMachinOriginalCayleyFinitePrefixExact as Prefix
import DASHI.Foundations.BishopMachinArctanConstructionExact as Atan
import DASHI.Foundations.BishopNatRealReciprocalSquareBaselExact as Rec
import DASHI.Physics.YangMills.BalabanClayGate4BishopHalfRadiusRealEstimatesExact as E
import DASHI.Mathematics.Algebra.CayleyDicksonRationalComplexQuaternionExact as Z
open Z using (RationalComplex; complex; zeroC; oneC; _+c_; _*c_)
open F using (Series; shift)

Poly : Set
Poly = List ℚ

coeff : Poly → Series
coeff [] n = 0ℚ
coeff (a ∷ p) zero = a
coeff (a ∷ p) (suc n) = coeff p n

addP : Poly → Poly → Poly
addP [] q = q
addP (a ∷ p) [] = a ∷ p
addP (a ∷ p) (b ∷ q) = (a + b) ∷ addP p q

scaleP : ℚ → Poly → Poly
scaleP a [] = []
scaleP a (b ∷ p) = a * b ∷ scaleP a p

mulP : Poly → Poly → Poly
mulP [] q = []
mulP (a ∷ p) q = addP (scaleP a q) (0ℚ ∷ mulP p q)

powP : Poly → Nat → Poly
powP p zero = 1ℚ ∷ []
powP p (suc n) = mulP p (powP p n)

expP : Poly → Nat → Poly
expP p zero = []
expP p (suc n) = addP (expP p n) (scaleP (C.fact n) (powP p n))

coeffAdd : ∀ p q n → coeff (addP p q) n ≡ F.sum (coeff p) (coeff q) n
coeffAdd [] q n = let a = coeff q n in solve (a ∷ [])
coeffAdd (a ∷ p) [] n = let b = coeff (a ∷ p) n in solve (b ∷ [])
coeffAdd (a ∷ p) (b ∷ q) zero = refl
coeffAdd (a ∷ p) (b ∷ q) (suc n) = coeffAdd p q n

coeffScale : ∀ a p n → coeff (scaleP a p) n ≡ F.scale a (coeff p) n
coeffScale a [] n = solve (a ∷ [])
coeffScale a (b ∷ p) zero = refl
coeffScale a (b ∷ p) (suc n) = coeffScale a p n

coeffMul : ∀ p q n → coeff (mulP p q) n ≡ F.conv (coeff p) (coeff q) n
coeffMul [] q n = sym (F.convZeroL (coeff q) n)
coeffMul (a ∷ p) q zero =
  trans (coeffAdd (scaleP a q) (0ℚ ∷ mulP p q) zero)
    (trans (cong (_+ 0ℚ) (coeffScale a q zero))
      (let b = coeff q zero in solve (a ∷ b ∷ [])))
coeffMul (a ∷ p) q (suc n) =
  trans (coeffAdd (scaleP a q) (0ℚ ∷ mulP p q) (suc n))
    (cong₂ _+_ (coeffScale a q (suc n)) (coeffMul p q n))

coeffPow : ∀ p m n → coeff (powP p m) n ≡ F.pow (coeff p) m n
coeffPow p zero zero = refl
coeffPow p zero (suc n) = refl
coeffPow p (suc m) n =
  trans (coeffMul p (powP p m) n)
    (F.convCong (λ _ → refl) (coeffPow p m) n)

coeffExp : ∀ p m n → coeff (expP p m) n ≡ C.expCut (coeff p) m n
coeffExp p zero n = refl
coeffExp p (suc m) n =
  trans (coeffAdd (expP p m) (scaleP (C.fact m) (powP p m)) n)
    (cong₂ _+_ (coeffExp p m n)
      (trans (coeffScale (C.fact m) (powP p m) n)
        (cong (C.fact m *_) (coeffPow p m n))))

prefixList : Nat → Series → Poly
prefixList zero f = []
prefixList (suc n) f = f zero ∷ prefixList n (shift f)

prefixInside : ∀ count f n → n N.< count → coeff (prefixList count f) n ≡ f n
prefixInside zero f n ()
prefixInside (suc count) f zero p = refl
prefixInside (suc count) f (suc n) (N.s≤s p) = prefixInside count (shift f) n p

prefixOutside : ∀ count f n → count N.≤ n → coeff (prefixList count f) n ≡ 0ℚ
prefixOutside zero f n p = refl
prefixOutside (suc count) f zero ()
prefixOutside (suc count) f (suc n) (N.s≤s p) = prefixOutside count (shift f) n p

prefixCoeff : ∀ count f n → coeff (prefixList count f) n ≡ O.truncate count f n
prefixCoeff count f n with n NP.<? count
... | yes p = prefixInside count f n p
... | no p = prefixOutside count f n (NP.≮⇒≥ p)

asComplex : Poly → P.Poly
asComplex [] = []
asComplex (a ∷ p) = P.real a ∷ asComplex p

realAdd : ∀ a b → P.real (a + b) ≡ P.real a +c P.real b
realAdd a b = Z.complexExt refl (solve [])

realMul : ∀ a b → P.real (a * b) ≡ P.real a *c P.real b
realMul a b = Z.complexExt (solve (a ∷ b ∷ [])) (solve (a ∷ b ∷ []))

mapAdd : ∀ p q → asComplex (addP p q) ≡ P.addP (asComplex p) (asComplex q)
mapAdd [] q = refl
mapAdd (a ∷ p) [] = refl
mapAdd (a ∷ p) (b ∷ q) = cong₂ _∷_ (realAdd a b) (mapAdd p q)

mapScale : ∀ a p → asComplex (scaleP a p) ≡ P.scaleP (P.real a) (asComplex p)
mapScale a [] = refl
mapScale a (b ∷ p) = cong₂ _∷_ (realMul a b) (mapScale a p)

mapMul : ∀ p q → asComplex (mulP p q) ≡ P.mulP (asComplex p) (asComplex q)
mapMul [] q = refl
mapMul (a ∷ p) q =
  trans (mapAdd (scaleP a q) (0ℚ ∷ mulP p q))
    (cong₂ P.addP (mapScale a q) (cong (zeroC ∷_) (mapMul p q)))

mapPow : ∀ p m → asComplex (powP p m) ≡ P.powP (asComplex p) m
mapPow p zero = refl
mapPow p (suc m) = trans (mapMul p (powP p m))
  (cong (P.mulP (asComplex p)) (mapPow p m))

mapExp : ∀ p m → asComplex (expP p m) ≡ P.expP (asComplex p) m
mapExp p zero = refl
mapExp p (suc m) =
  trans (mapAdd (expP p m) (scaleP (C.fact m) (powP p m)))
    (cong₂ P.addP (mapExp p m)
      (trans (mapScale (C.fact m) (powP p m))
        (cong (P.scaleP (P.factor m)) (mapPow p m))))

eval : Poly → RationalComplex → RationalComplex
eval p z = P.eval (asComplex p) z

-- Finite prefix evaluation by addition of the actual next coefficient.
prefixExtend : ∀ n f z →
  eval (prefixList (suc n) f) z ≡
    eval (prefixList n f) z +c (P.powC z n *c P.real (f n))
prefixExtend zero f z =
  trans (P.constantEval (P.real (f zero)) z)
    (sym (trans (cong (zeroC +c_) (P.mulOneL (P.real (f zero))))
      (P.addZeroL (P.real (f zero)))))
prefixExtend (suc n) f z =
  trans (cong (λ q → P.real (f zero) +c (z *c q)) (prefixExtend n (shift f) z))
    (P.splitStep (P.real (f zero)) z (eval (prefixList n (shift f)) z)
      (P.powC z n) (P.real (f (suc n))))

evenOnEven : ∀ n → C.even (E.evenExponent n) ≡ true
evenOnEven zero = refl
evenOnEven (suc n) = evenOnEven n

evenOnOdd : ∀ n → C.even (suc (E.evenExponent n)) ≡ false
evenOnOdd zero = refl
evenOnOdd (suc n) = evenOnOdd n

oddIndex : ∀ n → E.oddExponent n ≡ suc (E.evenExponent n)
oddIndex zero = refl
oddIndex (suc n) = cong (λ k → suc (suc k)) (oddIndex n)

evenAtan : ∀ n → C.positiveAtan (E.evenExponent n) ≡ 0ℚ
evenAtan zero = refl
evenAtan (suc n) rewrite evenOnOdd n = refl

oddAtan : ∀ n → C.positiveAtan (suc (E.evenExponent n)) ≡
  C.two * fromℚᵘ (Atan.inverseOddRational n)
oddAtan n rewrite evenOnEven n =
  cong (C.two *_) (cong fromℚᵘ reciprocalSame)
  where
  reciprocalSame : Rec.reciprocalNatRational (E.evenExponent n) ≡ Atan.inverseOddRational n
  reciprocalSame rewrite oddIndex n = refl

it : ℚ → RationalComplex
it t = Prefix.it t

-- Actual phase power for an odd degree. No symbolic analytic phase.
oddPower : ∀ t n → P.powC (it t) (suc (E.evenExponent n)) ≡
  complex 0ℚ (Prefix.power (- 1ℚ) n * Prefix.power t (E.oddExponent n))
oddPower t zero = Z.complexExt (solve (t ∷ [])) (solve (t ∷ []))
oddPower t (suc n) =
  trans (cong (λ z → it t *c (it t *c z)) (oddPower t n))
    (let a = Prefix.power (- 1ℚ) n; b = Prefix.power t (E.oddExponent n)
     in Z.complexExt (solve (t ∷ a ∷ b ∷ [])) (solve (t ∷ a ∷ b ∷ [])))

inner : Nat → Poly
inner n = prefixList (E.evenExponent n) C.positiveAtan

evenStep : ∀ t n →
  eval (prefixList (suc (E.evenExponent n)) C.positiveAtan) (it t) ≡ eval (inner n) (it t)
evenStep t n =
  trans (prefixExtend (E.evenExponent n) C.positiveAtan (it t))
    (trans (cong (λ a → eval (inner n) (it t) +c (P.powC (it t) (E.evenExponent n) *c P.real a))
      (evenAtan n))
      (trans (cong (eval (inner n) (it t) +c_) (P.mulZeroR (P.powC (it t) (E.evenExponent n))))
        (P.addZeroR (eval (inner n) (it t)))))

innerEval : ∀ t n → eval (inner n) (it t) ≡ P.atanRead t n
innerEval t zero = refl
innerEval t (suc n) =
  trans (prefixExtend (suc (E.evenExponent n)) C.positiveAtan (it t))
    (trans (cong₂ _+c_
      (trans (evenStep t n) (innerEval t n))
      (cong₂ _*c_ (oddPower t n) (cong P.real (oddAtan n))))
      (let a = P.atanQ t n; b = Prefix.power (- 1ℚ) n;
           c = Prefix.power t (E.oddExponent n); d = fromℚᵘ (Atan.inverseOddRational n)
       in Z.complexExt (solve (a ∷ b ∷ c ∷ d ∷ [])) (solve (a ∷ b ∷ c ∷ d ∷ []))))

diagonal : Nat → Poly
diagonal n = expP (inner n) n

diagonalEval : ∀ t n → eval (diagonal n) (it t) ≡ P.eval (P.diagonal n) (P.real t)
diagonalEval t n =
  trans (cong (λ p → P.eval p (it t)) (mapExp (inner n) n))
    (trans (P.evalExp (asComplex (inner n)) n (it t))
      (trans (cong (λ z → P.expFinite z n) (innerEval t n))
        (sym (P.diagonalRead t n))))

coefficientRead : ∀ n k → coeff (diagonal n) k ≡ O.finitePositive (E.evenExponent n) n k
coefficientRead n k =
  trans (coeffExp (inner n) n k)
    (O.expAgreeBelow (coeff (inner n)) (O.truncate (E.evenExponent n) C.positiveAtan) n k
      (λ j _ → prefixCoeff (E.evenExponent n) C.positiveAtan j))

coefficientNN : ∀ n k → 0ℚ ≤ coeff (diagonal n) k
coefficientNN n k = subst (0ℚ ≤_) (sym (coefficientRead n k))
  (O.finiteNonnegative (E.evenExponent n) n k)

coefficientUpper : ∀ n k → coeff (diagonal n) k ≤ C.canonical k
coefficientUpper n k = subst (_≤ C.canonical k) (sym (coefficientRead n k))
  (O.finiteUpper (E.evenExponent n) n k)

doubleGreater : ∀ n → n N.≤ E.evenExponent n
doubleGreater zero = N.z≤n
doubleGreater (suc n) = N.s≤s (NP.≤-trans (doubleGreater n) (NP.n≤1+n (E.evenExponent n)))

coefficientLow : ∀ n k → k N.< n → coeff (diagonal n) k ≡ C.canonical k
coefficientLow n k p = trans (coefficientRead n k)
  (O.finiteLowExact (E.evenExponent n) n k (NP.≤-trans p (doubleGreater n)) p)
