module DASHI.Analysis.BishopMachinPositivePolynomialTailExact where

-- Johl Brown / DASHI: exact geometric comparison of the actual finite
-- nested composition and the original Cayley prefix. No assumed
-- infinite rearrangement. Source-written; kernel acceptance pending.
open import Agda.Builtin.Nat using (Nat; zero; suc) renaming (_+_ to _+N_)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Integer.Base using (+_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_; -_; _/_; _≤_; ∣_∣; nonNegative)
import Data.Rational.Properties as QP
import Data.Nat.Base as N
import Data.Nat.Properties as NP
open import Relation.Nullary.Decidable.Core using (toWitness)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; trans; sym; subst)
open import Data.Rational.Tactic.RingSolver using (solve)
import DASHI.Analysis.BishopMachinPositivePolynomialReadbackExact as L
import DASHI.Analysis.BishopMachinPositiveCompositionCoefficientsExact as C
import DASHI.Analysis.BishopMachinFiniteCompositionPolynomialExact as P
import DASHI.Analysis.BishopMachinOriginalCayleyFinitePrefixExact as Prefix
import DASHI.Mathematics.Algebra.CayleyDicksonRationalComplexQuaternionExact as Z
import DASHI.Analysis.RationalFiniteDegreeCauchyDerivativeExact as F
open Z using (RationalComplex; complex; zeroC; oneC; _+c_; _*c_; re; im)

four half : ℚ
four = + 4 / 1
half = + 1 / 2

Bounds : RationalComplex → ℚ → Set
Bounds z r = (∣ re z ∣ ≤ r) × (∣ im z ∣ ≤ r)

upperTransport : ∀ {x y b : ℚ} → x ≡ y → y ≤ b → x ≤ b
upperTransport {b = b} e p = subst (_≤ b) (sym e) p

absProd : ∀ t a → 0ℚ ≤ t → ∣ t * a ∣ ≡ t * ∣ a ∣
absProd t a nn = trans (QP.∣p*q∣≡∣p∣*∣q∣ t a)
  (cong (_* ∣ a ∣) (QP.0≤p⇒∣p∣≡p nn))

multiplyItBound : ∀ t z r → 0ℚ ≤ t → Bounds z r → Bounds (L.it t *c z) (t * r)
multiplyItBound t (complex a b) r nn (pa , pb) =
  upperTransport (trans (cong ∣_∣ (solve (t ∷ a ∷ b ∷ [])))
    (trans (QP.∣-p∣≡∣p∣ (t * b)) (absProd t b nn)))
    (let instance tNN = nonNegative nn in QP.*-monoˡ-≤-nonNeg t pb)
  ,
  upperTransport (trans (cong ∣_∣ (solve (t ∷ a ∷ b ∷ []))) (absProd t a nn))
    (let instance tNN = nonNegative nn in QP.*-monoˡ-≤-nonNeg t pa)

weaken : ∀ z {a b} → a ≤ b → Bounds z a → Bounds z b
weaken z p (q , r) = QP.≤-trans q p , QP.≤-trans r p

two≤four : C.two ≤ four
two≤four = toWitness {a? = QP._≤?_ C.two four} _

zero≤two : 0ℚ ≤ C.two
zero≤two = toWitness {a? = QP._≤?_ 0ℚ C.two} _

zero≤four : 0ℚ ≤ four
zero≤four = toWitness {a? = QP._≤?_ 0ℚ four} _

halfTimesFour : ∀ t → t ≤ half → t * four ≤ C.two
halfTimesFour t p =
  let instance fourNN = nonNegative zero≤four
  in QP.*-monoʳ-≤-nonNeg four p

-- Horner recurrence: each coefficient <=2, and |t|<=1/2.
-- The square [-4,4]^2 is invariant under z -> a+it*z.
evalBound : ∀ p t → 0ℚ ≤ t → t ≤ half →
  (∀ k → 0ℚ ≤ L.coeff p k) → (∀ k → L.coeff p k ≤ C.two) →
  Bounds (L.eval p (L.it t)) four
evalBound [] t nn small p q = zero≤four , zero≤four
evalBound (a ∷ p) t nn small pNN pUpper =
  let
    z = L.eval p (L.it t)
    zBound = evalBound p t nn small (λ k → pNN (suc k)) (λ k → pUpper (suc k))
    next = L.it t *c z
    nextBound = weaken next (halfTimesFour t small) (multiplyItBound t z four nn zBound)
    aBound = upperTransport (QP.0≤p⇒∣p∣≡p (pNN zero)) (pUpper zero)
  in
  QP.≤-trans (QP.∣p+q∣≤∣p∣+∣q∣ a (re next))
    (QP.+-mono-≤ aBound (proj₁ nextBound))
  ,
  upperTransport (cong ∣_∣ (let b = im next in solve (b ∷ [])))
    (QP.≤-trans (proj₂ nextBound) two≤four)

powerBound : ∀ t n z r → 0ℚ ≤ t → Bounds z r →
  Bounds (P.powC (L.it t) n *c z) (Prefix.power t n * r)
powerBound t zero z r nn p =
  subst (λ q → Bounds (oneC *c z) q) (sym (let a = r in solve (a ∷ [])))
    (subst (λ w → Bounds w r) (sym (P.mulOneL z)) p)
powerBound t (suc n) z r nn p =
  subst (λ q → Bounds (P.powC (L.it t) (suc n) *c z) q)
    (let a = Prefix.power t n in solve (t ∷ a ∷ r ∷ []))
    (subst (λ w → Bounds w (t * (Prefix.power t n * r)))
      (P.monomialStep (L.it t) (P.powC (L.it t) n) z)
      (multiplyItBound t (P.powC (L.it t) n *c z) (Prefix.power t n * r) nn
        (powerBound t n z r nn p)))

drop : Nat → L.Poly → L.Poly
drop zero p = p
drop (suc n) [] = []
drop (suc n) (a ∷ p) = drop n p

dropCoeff : ∀ n p k → L.coeff (drop n p) k ≡ L.coeff p (n +N k)
dropCoeff zero p k = refl
dropCoeff (suc n) [] k = refl
dropCoeff (suc n) (a ∷ p) k = dropCoeff n p k

zeroPrefix : ∀ n z → L.eval (L.prefixList n F.zeroS) z ≡ zeroC
zeroPrefix zero z = refl
zeroPrefix (suc n) z =
  trans (cong (λ w → zeroC +c (z *c w)) (zeroPrefix n z))
    (trans (cong (zeroC +c_) (P.mulZeroR z)) (P.addZeroL zeroC))

-- Split into padded low-degree list and remaining high-degree list.
split : ∀ n p z → L.eval p z ≡
  L.eval (L.prefixList n (L.coeff p)) z +c
    (P.powC z n *c L.eval (drop n p) z)
split zero p z = sym (trans (cong (zeroC +c_) (P.mulOneL (L.eval p z))) (P.addZeroL (L.eval p z)))
split (suc n) [] z = sym (trans (cong₂ _+c_ (zeroPrefix (suc n) z)
  (P.mulZeroR (P.powC z (suc n)))) (P.addZeroL zeroC))
split (suc n) (a ∷ p) z =
  trans (cong (λ w → P.real a +c (z *c w)) (split n p z))
    (P.splitStep (P.real a) z (L.eval (L.prefixList n (L.coeff p)) z)
      (P.powC z n) (L.eval (drop n p) z))

prefixCong : ∀ n f g → (∀ k → k N.< n → f k ≡ g k) →
  L.prefixList n f ≡ L.prefixList n g
prefixCong zero f g p = refl
prefixCong (suc n) f g p =
  cong₂ _∷_ (p zero (N.s≤s N.z≤n))
    (prefixCong n (F.shift f) (F.shift g) (λ k q → p (suc k) (N.s≤s q)))

termRead : ∀ t n → P.powC (L.it t) (suc n) *c P.real C.two ≡ Prefix.term t n
termRead t zero = Z.complexExt (solve (t ∷ [])) (solve (t ∷ []))
termRead t (suc n) =
  trans (sym (P.monomialStep (L.it t) (P.powC (L.it t) (suc n)) (P.real C.two)))
    (cong (L.it t *c_) (termRead t n))

canonicalEval : ∀ t n →
  L.eval (L.prefixList (suc n) C.canonical) (L.it t) ≡ Prefix.prefix t n
canonicalEval t zero = P.constantEval oneC (L.it t)
canonicalEval t (suc n) =
  trans (L.prefixExtend (suc n) C.canonical (L.it t))
    (cong₂ _+c_ (canonicalEval t n) (termRead t n))

canonicalUpper : ∀ k → C.canonical k ≤ C.two
canonicalUpper zero = toWitness {a? = QP._≤?_ 1ℚ C.two} _
canonicalUpper (suc k) = QP.≤-refl

tailNN : ∀ n k → 0ℚ ≤ L.coeff (drop n (L.diagonal n)) k
tailNN n k = subst (0ℚ ≤_) (sym (dropCoeff n (L.diagonal n) k))
  (L.coefficientNN n (n +N k))

tailUpper : ∀ n k → L.coeff (drop n (L.diagonal n)) k ≤ C.two
tailUpper n k = upperTransport (dropCoeff n (L.diagonal n) k)
  (QP.≤-trans (L.coefficientUpper n (n +N k)) (canonicalUpper (n +N k)))

diagonalSplit : ∀ t n → L.eval (L.diagonal (suc n)) (L.it t) ≡
  Prefix.prefix t n +c (P.powC (L.it t) (suc n) *c L.eval (drop (suc n) (L.diagonal (suc n))) (L.it t))
diagonalSplit t n =
  trans (split (suc n) (L.diagonal (suc n)) (L.it t))
    (cong (_+c (P.powC (L.it t) (suc n) *c L.eval (drop (suc n) (L.diagonal (suc n))) (L.it t)))
      (trans (cong (λ p → L.eval p (L.it t))
        (prefixCong (suc n) (L.coeff (L.diagonal (suc n))) C.canonical (L.coefficientLow (suc n))))
        (canonicalEval t n)))

cancelPrefix : ∀ a b → Z._-c_ (a +c b) a ≡ b
cancelPrefix (complex a b) (complex c d) =
  Z.complexExt (solve (a ∷ b ∷ c ∷ d ∷ [])) (solve (a ∷ b ∷ c ∷ d ∷ []))

-- The actual finite difference is controlled by 4*t^(n+1), with no
-- external composition premise and no factorial-sized constants.
diagonalError : ∀ t n → 0ℚ ≤ t → t ≤ half →
  Bounds (Z._-c_ (L.eval (L.diagonal (suc n)) (L.it t)) (Prefix.prefix t n))
    (Prefix.power t (suc n) * four)
diagonalError t n nn small =
  subst (λ w → Bounds w (Prefix.power t (suc n) * four))
    (sym (trans (cong (λ w → Z._-c_ w (Prefix.prefix t n)) (diagonalSplit t n))
      (cancelPrefix (Prefix.prefix t n) (P.powC (L.it t) (suc n) *c L.eval (drop (suc n) (L.diagonal (suc n))) (L.it t)))))
    (powerBound t (suc n) (L.eval (drop (suc n) (L.diagonal (suc n))) (L.it t)) four nn
      (evalBound (drop (suc n) (L.diagonal (suc n))) t nn small (tailNN (suc n)) (tailUpper (suc n))))
