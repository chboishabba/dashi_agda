module DASHI.Cognition.Teleodynamics.T5E8OriginalFieldTraceExact where

-- Johl Brown / DASHI: receiver on original E8 quotient and original IIT
-- Kernel4/Tower81. Classical finite-field trace and norm retain prior art.
-- All proof bodies reduce the original operations, not a stored JS receipt.
-- Source-written; no Agda kernel run.

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Relation.Binary.PropositionalEquality using (cong; trans; sym)
open import DASHI.Algebra.Trit using (Trit; zer; pos; neg)
import DASHI.Codec.TriadicPAdicCodec as Codec
import DASHI.Analysis.RiemannQuarticTriadicCodecKernelBridgeExact as K
import DASHI.Biology.IITF81F9ConcreteQuarticTowerExact as T
import DASHI.Cognition.Teleodynamics.ExceptionalE6E8PluckerDualityExact as P
import DASHI.Cognition.Teleodynamics.T5E8GoldenQuotientExact as G
open Codec using ([]ᵥ; _∷ᵥ_)

pack : P.Symplectic4 → K.Kernel4
pack (P.s4 a b c d) = a ∷ᵥ b ∷ᵥ c ∷ᵥ d ∷ᵥ []ᵥ

unpack : K.Kernel4 → P.Symplectic4
unpack (a ∷ᵥ b ∷ᵥ c ∷ᵥ d ∷ᵥ []ᵥ) = P.s4 a b c d

packLeft : ∀ x → unpack (pack x) ≡ x
packLeft (P.s4 a b c d) = refl

packRight : ∀ x → pack (unpack x) ≡ x
packRight (a ∷ᵥ b ∷ᵥ c ∷ᵥ d ∷ᵥ []ᵥ) = refl

toField : P.Symplectic4 → K.Kernel4
toField x = pack (G.quotientToQuartic x)

fromField : K.Kernel4 → P.Symplectic4
fromField x = G.quarticToQuotient (unpack x)

fieldLeft : ∀ x → fromField (toField x) ≡ x
fieldLeft x = trans (cong G.quarticToQuotient (packLeft (G.quotientToQuartic x))) (G.quarticRight x)

fieldRight : ∀ x → toField (fromField x) ≡ x
fieldRight x = trans (cong pack (G.quarticLeft (unpack x))) (packRight x)

add multiply : P.Symplectic4 → P.Symplectic4 → P.Symplectic4
add x y = fromField (T.quarticAdd (toField x) (toField y))
multiply x y = fromField (T.quarticMultiply (toField x) (toField y))

multiplyTransport : ∀ x y →
  toField (multiply x y) ≡ T.quarticMultiply (toField x) (toField y)
multiplyTransport x y = fieldRight (T.quarticMultiply (toField x) (toField y))

addTransport : ∀ x y → toField (add x y) ≡ T.quarticAdd (toField x) (toField y)
addTransport x y = fieldRight (T.quarticAdd (toField x) (toField y))

sum4 : P.Symplectic4 → P.Symplectic4 → P.Symplectic4
sum4 (P.s4 a b c d) (P.s4 e f g h) =
  P.s4 (a P.⊕ e) (b P.⊕ f) (c P.⊕ g) (d P.⊕ h)

scale4 : Trit → P.Symplectic4 → P.Symplectic4
scale4 t (P.s4 a b c d) = P.s4 (t P.⊗ a) (t P.⊗ b) (t P.⊗ c) (t P.⊗ d)

-- Independent quartic comparator: X^4 = 1-X.
shiftX : P.Symplectic4 → P.Symplectic4
shiftX (P.s4 a b c d) = P.s4 d (a P.⊕ P.neg3 d) b c

polynomialMultiply : P.Symplectic4 → P.Symplectic4 → P.Symplectic4
polynomialMultiply (P.s4 a b c d) y =
  sum4 (sum4 (scale4 a y) (scale4 b (shiftX y)))
       (sum4 (scale4 c (shiftX (shiftX y))) (scale4 d (shiftX (shiftX (shiftX y)))))

one : P.Symplectic4
one = fromField (T.toOriginalKernel4 T.one81)

zero : P.Symplectic4
zero = fromField (T.toOriginalKernel4 T.zero81)

goldScalar : P.Symplectic4
goldScalar = fromField (pack (P.s4 neg pos neg neg))

pentScalar : P.Symplectic4
pentScalar = G.pentadic one

kappa : P.Symplectic4
kappa = fromField (pack (P.s4 zer pos neg zer))

frobenius9 : P.Symplectic4 → P.Symplectic4
frobenius9 x = fromField (T.toOriginalKernel4 (T.power9 (T.fromOriginalKernel4 (toField x))))

conjugate : P.Symplectic4 → P.Symplectic4
conjugate x = fromField (T.toOriginalKernel4 (T.relativeConjugate (T.fromOriginalKernel4 (toField x))))

frobeniusIsConjugate : ∀ x → frobenius9 x ≡ conjugate x
frobeniusIsConjugate x =
  cong (λ z → fromField (T.toOriginalKernel4 z))
    (T.relativeFrobeniusIsConjugation (T.fromOriginalKernel4 (toField x)))

cube : P.Symplectic4 → P.Symplectic4
cube x = multiply (multiply x x) x

traceValue : P.Symplectic4 → P.Symplectic4
traceValue x = sum4 (sum4 x (cube x)) (sum4 (frobenius9 x) (cube (frobenius9 x)))

trace : P.Symplectic4 → Trit
trace x = P.a (G.quotientToQuartic (traceValue x))

scalar : Trit → P.Symplectic4
scalar t = fromField (pack (P.s4 t zer zer zer))

hermitianTrace : P.Symplectic4 → P.Symplectic4 → Trit
hermitianTrace x y = trace (multiply (multiply kappa x) (conjugate y))

-- Small verified finite universal eliminator. Each row certificate is a
-- closed reduction on 81 original inputs; no large generated equality table.
and : Bool → Bool → Bool
and true b = b
and false b = false

andLeft : ∀ a b → and a b ≡ true → a ≡ true
andLeft true b p = refl
andLeft false b ()

andRight : ∀ a b → and a b ≡ true → b ≡ true
andRight true b p = p
andRight false b ()

eq3 : Trit → Trit → Bool
eq3 zer zer = true
eq3 pos pos = true
eq3 neg neg = true
eq3 _ _ = false

eq3Sound : ∀ a b → eq3 a b ≡ true → a ≡ b
eq3Sound zer zer p = refl
eq3Sound zer pos ()
eq3Sound zer neg ()
eq3Sound pos zer ()
eq3Sound pos pos p = refl
eq3Sound pos neg ()
eq3Sound neg zer ()
eq3Sound neg pos ()
eq3Sound neg neg p = refl

eq4 : P.Symplectic4 → P.Symplectic4 → Bool
eq4 (P.s4 a b c d) (P.s4 e f g h) = and (eq3 a e) (and (eq3 b f) (and (eq3 c g) (eq3 d h)))

eq4Sound : ∀ x y → eq4 x y ≡ true → x ≡ y
eq4Sound (P.s4 a b c d) (P.s4 e f g h) p
  with eq3Sound a e (andLeft _ _ p)
     | eq3Sound b f (andLeft _ _ (andRight _ _ p))
     | eq3Sound c g (andLeft _ _ (andRight _ _ (andRight _ _ p)))
     | eq3Sound d h (andRight _ _ (andRight _ _ (andRight _ _ p)))
... | refl | refl | refl | refl = refl

all3 : (Trit → Bool) → Bool
all3 f = and (f zer) (and (f pos) (f neg))

all3Sound : (f : Trit → Bool) → all3 f ≡ true → (x : Trit) → f x ≡ true
all3Sound f p zer = andLeft _ _ p
all3Sound f p pos = andLeft _ _ (andRight _ _ p)
all3Sound f p neg = andRight _ _ (andRight _ _ p)

all4 : (P.Symplectic4 → Bool) → Bool
all4 f = all3 (λ a → all3 (λ b → all3 (λ c → all3 (λ d → f (P.s4 a b c d)))))

all4Sound : (f : P.Symplectic4 → Bool) → all4 f ≡ true → (x : P.Symplectic4) → f x ≡ true
all4Sound f p (P.s4 a b c d) =
  all3Sound (λ d → f (P.s4 a b c d))
    (all3Sound (λ c → all3 (λ d → f (P.s4 a b c d)))
      (all3Sound (λ b → all3 (λ c → all3 (λ d → f (P.s4 a b c d))))
        (all3Sound (λ a → all3 (λ b → all3 (λ c → all3 (λ d → f (P.s4 a b c d))))) p a) b) c) d

sumCheck : P.Symplectic4 → P.Symplectic4 → Bool
sumCheck x y = eq4 (add x y) (sum4 x y)

sumRows : (x : P.Symplectic4) → all4 (sumCheck x) ≡ true
sumRows (P.s4 zer zer zer zer) = refl
sumRows (P.s4 pos zer zer zer) = refl
sumRows (P.s4 neg zer zer zer) = refl
sumRows (P.s4 zer pos zer zer) = refl
sumRows (P.s4 pos pos zer zer) = refl
sumRows (P.s4 neg pos zer zer) = refl
sumRows (P.s4 zer neg zer zer) = refl
sumRows (P.s4 pos neg zer zer) = refl
sumRows (P.s4 neg neg zer zer) = refl
sumRows (P.s4 zer zer pos zer) = refl
sumRows (P.s4 pos zer pos zer) = refl
sumRows (P.s4 neg zer pos zer) = refl
sumRows (P.s4 zer pos pos zer) = refl
sumRows (P.s4 pos pos pos zer) = refl
sumRows (P.s4 neg pos pos zer) = refl
sumRows (P.s4 zer neg pos zer) = refl
sumRows (P.s4 pos neg pos zer) = refl
sumRows (P.s4 neg neg pos zer) = refl
sumRows (P.s4 zer zer neg zer) = refl
sumRows (P.s4 pos zer neg zer) = refl
sumRows (P.s4 neg zer neg zer) = refl
sumRows (P.s4 zer pos neg zer) = refl
sumRows (P.s4 pos pos neg zer) = refl
sumRows (P.s4 neg pos neg zer) = refl
sumRows (P.s4 zer neg neg zer) = refl
sumRows (P.s4 pos neg neg zer) = refl
sumRows (P.s4 neg neg neg zer) = refl
sumRows (P.s4 zer zer zer pos) = refl
sumRows (P.s4 pos zer zer pos) = refl
sumRows (P.s4 neg zer zer pos) = refl
sumRows (P.s4 zer pos zer pos) = refl
sumRows (P.s4 pos pos zer pos) = refl
sumRows (P.s4 neg pos zer pos) = refl
sumRows (P.s4 zer neg zer pos) = refl
sumRows (P.s4 pos neg zer pos) = refl
sumRows (P.s4 neg neg zer pos) = refl
sumRows (P.s4 zer zer pos pos) = refl
sumRows (P.s4 pos zer pos pos) = refl
sumRows (P.s4 neg zer pos pos) = refl
sumRows (P.s4 zer pos pos pos) = refl
sumRows (P.s4 pos pos pos pos) = refl
sumRows (P.s4 neg pos pos pos) = refl
sumRows (P.s4 zer neg pos pos) = refl
sumRows (P.s4 pos neg pos pos) = refl
sumRows (P.s4 neg neg pos pos) = refl
sumRows (P.s4 zer zer neg pos) = refl
sumRows (P.s4 pos zer neg pos) = refl
sumRows (P.s4 neg zer neg pos) = refl
sumRows (P.s4 zer pos neg pos) = refl
sumRows (P.s4 pos pos neg pos) = refl
sumRows (P.s4 neg pos neg pos) = refl
sumRows (P.s4 zer neg neg pos) = refl
sumRows (P.s4 pos neg neg pos) = refl
sumRows (P.s4 neg neg neg pos) = refl
sumRows (P.s4 zer zer zer neg) = refl
sumRows (P.s4 pos zer zer neg) = refl
sumRows (P.s4 neg zer zer neg) = refl
sumRows (P.s4 zer pos zer neg) = refl
sumRows (P.s4 pos pos zer neg) = refl
sumRows (P.s4 neg pos zer neg) = refl
sumRows (P.s4 zer neg zer neg) = refl
sumRows (P.s4 pos neg zer neg) = refl
sumRows (P.s4 neg neg zer neg) = refl
sumRows (P.s4 zer zer pos neg) = refl
sumRows (P.s4 pos zer pos neg) = refl
sumRows (P.s4 neg zer pos neg) = refl
sumRows (P.s4 zer pos pos neg) = refl
sumRows (P.s4 pos pos pos neg) = refl
sumRows (P.s4 neg pos pos neg) = refl
sumRows (P.s4 zer neg pos neg) = refl
sumRows (P.s4 pos neg pos neg) = refl
sumRows (P.s4 neg neg pos neg) = refl
sumRows (P.s4 zer zer neg neg) = refl
sumRows (P.s4 pos zer neg neg) = refl
sumRows (P.s4 neg zer neg neg) = refl
sumRows (P.s4 zer pos neg neg) = refl
sumRows (P.s4 pos pos neg neg) = refl
sumRows (P.s4 neg pos neg neg) = refl
sumRows (P.s4 zer neg neg neg) = refl
sumRows (P.s4 pos neg neg neg) = refl
sumRows (P.s4 neg neg neg neg) = refl

sumExact : (x y : P.Symplectic4) → add x y ≡ sum4 x y
sumExact x y = eq4Sound (add x y) (sum4 x y) (all4Sound (sumCheck x) (sumRows x) y)

polynomialCheck : P.Symplectic4 → P.Symplectic4 → Bool
polynomialCheck x y = eq4 (unpack (T.quarticMultiply (pack x) (pack y))) (polynomialMultiply x y)

polynomialRows : (x : P.Symplectic4) → all4 (polynomialCheck x) ≡ true
polynomialRows (P.s4 zer zer zer zer) = refl
polynomialRows (P.s4 pos zer zer zer) = refl
polynomialRows (P.s4 neg zer zer zer) = refl
polynomialRows (P.s4 zer pos zer zer) = refl
polynomialRows (P.s4 pos pos zer zer) = refl
polynomialRows (P.s4 neg pos zer zer) = refl
polynomialRows (P.s4 zer neg zer zer) = refl
polynomialRows (P.s4 pos neg zer zer) = refl
polynomialRows (P.s4 neg neg zer zer) = refl
polynomialRows (P.s4 zer zer pos zer) = refl
polynomialRows (P.s4 pos zer pos zer) = refl
polynomialRows (P.s4 neg zer pos zer) = refl
polynomialRows (P.s4 zer pos pos zer) = refl
polynomialRows (P.s4 pos pos pos zer) = refl
polynomialRows (P.s4 neg pos pos zer) = refl
polynomialRows (P.s4 zer neg pos zer) = refl
polynomialRows (P.s4 pos neg pos zer) = refl
polynomialRows (P.s4 neg neg pos zer) = refl
polynomialRows (P.s4 zer zer neg zer) = refl
polynomialRows (P.s4 pos zer neg zer) = refl
polynomialRows (P.s4 neg zer neg zer) = refl
polynomialRows (P.s4 zer pos neg zer) = refl
polynomialRows (P.s4 pos pos neg zer) = refl
polynomialRows (P.s4 neg pos neg zer) = refl
polynomialRows (P.s4 zer neg neg zer) = refl
polynomialRows (P.s4 pos neg neg zer) = refl
polynomialRows (P.s4 neg neg neg zer) = refl
polynomialRows (P.s4 zer zer zer pos) = refl
polynomialRows (P.s4 pos zer zer pos) = refl
polynomialRows (P.s4 neg zer zer pos) = refl
polynomialRows (P.s4 zer pos zer pos) = refl
polynomialRows (P.s4 pos pos zer pos) = refl
polynomialRows (P.s4 neg pos zer pos) = refl
polynomialRows (P.s4 zer neg zer pos) = refl
polynomialRows (P.s4 pos neg zer pos) = refl
polynomialRows (P.s4 neg neg zer pos) = refl
polynomialRows (P.s4 zer zer pos pos) = refl
polynomialRows (P.s4 pos zer pos pos) = refl
polynomialRows (P.s4 neg zer pos pos) = refl
polynomialRows (P.s4 zer pos pos pos) = refl
polynomialRows (P.s4 pos pos pos pos) = refl
polynomialRows (P.s4 neg pos pos pos) = refl
polynomialRows (P.s4 zer neg pos pos) = refl
polynomialRows (P.s4 pos neg pos pos) = refl
polynomialRows (P.s4 neg neg pos pos) = refl
polynomialRows (P.s4 zer zer neg pos) = refl
polynomialRows (P.s4 pos zer neg pos) = refl
polynomialRows (P.s4 neg zer neg pos) = refl
polynomialRows (P.s4 zer pos neg pos) = refl
polynomialRows (P.s4 pos pos neg pos) = refl
polynomialRows (P.s4 neg pos neg pos) = refl
polynomialRows (P.s4 zer neg neg pos) = refl
polynomialRows (P.s4 pos neg neg pos) = refl
polynomialRows (P.s4 neg neg neg pos) = refl
polynomialRows (P.s4 zer zer zer neg) = refl
polynomialRows (P.s4 pos zer zer neg) = refl
polynomialRows (P.s4 neg zer zer neg) = refl
polynomialRows (P.s4 zer pos zer neg) = refl
polynomialRows (P.s4 pos pos zer neg) = refl
polynomialRows (P.s4 neg pos zer neg) = refl
polynomialRows (P.s4 zer neg zer neg) = refl
polynomialRows (P.s4 pos neg zer neg) = refl
polynomialRows (P.s4 neg neg zer neg) = refl
polynomialRows (P.s4 zer zer pos neg) = refl
polynomialRows (P.s4 pos zer pos neg) = refl
polynomialRows (P.s4 neg zer pos neg) = refl
polynomialRows (P.s4 zer pos pos neg) = refl
polynomialRows (P.s4 pos pos pos neg) = refl
polynomialRows (P.s4 neg pos pos neg) = refl
polynomialRows (P.s4 zer neg pos neg) = refl
polynomialRows (P.s4 pos neg pos neg) = refl
polynomialRows (P.s4 neg neg pos neg) = refl
polynomialRows (P.s4 zer zer neg neg) = refl
polynomialRows (P.s4 pos zer neg neg) = refl
polynomialRows (P.s4 neg zer neg neg) = refl
polynomialRows (P.s4 zer pos neg neg) = refl
polynomialRows (P.s4 pos pos neg neg) = refl
polynomialRows (P.s4 neg pos neg neg) = refl
polynomialRows (P.s4 zer neg neg neg) = refl
polynomialRows (P.s4 pos neg neg neg) = refl
polynomialRows (P.s4 neg neg neg neg) = refl

polynomialExact : (x y : P.Symplectic4) → unpack (T.quarticMultiply (pack x) (pack y)) ≡ polynomialMultiply x y
polynomialExact x y = eq4Sound (unpack (T.quarticMultiply (pack x) (pack y))) (polynomialMultiply x y) (all4Sound (polynomialCheck x) (polynomialRows x) y)

tracePairCheck : P.Symplectic4 → P.Symplectic4 → Bool
tracePairCheck x y = eq3 (hermitianTrace x y) (P.symplectic x y)

tracePairRows : (x : P.Symplectic4) → all4 (tracePairCheck x) ≡ true
tracePairRows (P.s4 zer zer zer zer) = refl
tracePairRows (P.s4 pos zer zer zer) = refl
tracePairRows (P.s4 neg zer zer zer) = refl
tracePairRows (P.s4 zer pos zer zer) = refl
tracePairRows (P.s4 pos pos zer zer) = refl
tracePairRows (P.s4 neg pos zer zer) = refl
tracePairRows (P.s4 zer neg zer zer) = refl
tracePairRows (P.s4 pos neg zer zer) = refl
tracePairRows (P.s4 neg neg zer zer) = refl
tracePairRows (P.s4 zer zer pos zer) = refl
tracePairRows (P.s4 pos zer pos zer) = refl
tracePairRows (P.s4 neg zer pos zer) = refl
tracePairRows (P.s4 zer pos pos zer) = refl
tracePairRows (P.s4 pos pos pos zer) = refl
tracePairRows (P.s4 neg pos pos zer) = refl
tracePairRows (P.s4 zer neg pos zer) = refl
tracePairRows (P.s4 pos neg pos zer) = refl
tracePairRows (P.s4 neg neg pos zer) = refl
tracePairRows (P.s4 zer zer neg zer) = refl
tracePairRows (P.s4 pos zer neg zer) = refl
tracePairRows (P.s4 neg zer neg zer) = refl
tracePairRows (P.s4 zer pos neg zer) = refl
tracePairRows (P.s4 pos pos neg zer) = refl
tracePairRows (P.s4 neg pos neg zer) = refl
tracePairRows (P.s4 zer neg neg zer) = refl
tracePairRows (P.s4 pos neg neg zer) = refl
tracePairRows (P.s4 neg neg neg zer) = refl
tracePairRows (P.s4 zer zer zer pos) = refl
tracePairRows (P.s4 pos zer zer pos) = refl
tracePairRows (P.s4 neg zer zer pos) = refl
tracePairRows (P.s4 zer pos zer pos) = refl
tracePairRows (P.s4 pos pos zer pos) = refl
tracePairRows (P.s4 neg pos zer pos) = refl
tracePairRows (P.s4 zer neg zer pos) = refl
tracePairRows (P.s4 pos neg zer pos) = refl
tracePairRows (P.s4 neg neg zer pos) = refl
tracePairRows (P.s4 zer zer pos pos) = refl
tracePairRows (P.s4 pos zer pos pos) = refl
tracePairRows (P.s4 neg zer pos pos) = refl
tracePairRows (P.s4 zer pos pos pos) = refl
tracePairRows (P.s4 pos pos pos pos) = refl
tracePairRows (P.s4 neg pos pos pos) = refl
tracePairRows (P.s4 zer neg pos pos) = refl
tracePairRows (P.s4 pos neg pos pos) = refl
tracePairRows (P.s4 neg neg pos pos) = refl
tracePairRows (P.s4 zer zer neg pos) = refl
tracePairRows (P.s4 pos zer neg pos) = refl
tracePairRows (P.s4 neg zer neg pos) = refl
tracePairRows (P.s4 zer pos neg pos) = refl
tracePairRows (P.s4 pos pos neg pos) = refl
tracePairRows (P.s4 neg pos neg pos) = refl
tracePairRows (P.s4 zer neg neg pos) = refl
tracePairRows (P.s4 pos neg neg pos) = refl
tracePairRows (P.s4 neg neg neg pos) = refl
tracePairRows (P.s4 zer zer zer neg) = refl
tracePairRows (P.s4 pos zer zer neg) = refl
tracePairRows (P.s4 neg zer zer neg) = refl
tracePairRows (P.s4 zer pos zer neg) = refl
tracePairRows (P.s4 pos pos zer neg) = refl
tracePairRows (P.s4 neg pos zer neg) = refl
tracePairRows (P.s4 zer neg zer neg) = refl
tracePairRows (P.s4 pos neg zer neg) = refl
tracePairRows (P.s4 neg neg zer neg) = refl
tracePairRows (P.s4 zer zer pos neg) = refl
tracePairRows (P.s4 pos zer pos neg) = refl
tracePairRows (P.s4 neg zer pos neg) = refl
tracePairRows (P.s4 zer pos pos neg) = refl
tracePairRows (P.s4 pos pos pos neg) = refl
tracePairRows (P.s4 neg pos pos neg) = refl
tracePairRows (P.s4 zer neg pos neg) = refl
tracePairRows (P.s4 pos neg pos neg) = refl
tracePairRows (P.s4 neg neg pos neg) = refl
tracePairRows (P.s4 zer zer neg neg) = refl
tracePairRows (P.s4 pos zer neg neg) = refl
tracePairRows (P.s4 neg zer neg neg) = refl
tracePairRows (P.s4 zer pos neg neg) = refl
tracePairRows (P.s4 pos pos neg neg) = refl
tracePairRows (P.s4 neg pos neg neg) = refl
tracePairRows (P.s4 zer neg neg neg) = refl
tracePairRows (P.s4 pos neg neg neg) = refl
tracePairRows (P.s4 neg neg neg neg) = refl

tracePairExact : (x y : P.Symplectic4) → hermitianTrace x y ≡ P.symplectic x y
tracePairExact x y = eq3Sound (hermitianTrace x y) (P.symplectic x y) (all4Sound (tracePairCheck x) (tracePairRows x) y)

traceScalar : (x : P.Symplectic4) → traceValue x ≡ scalar (trace x)
traceScalar (P.s4 zer zer zer zer) = refl
traceScalar (P.s4 pos zer zer zer) = refl
traceScalar (P.s4 neg zer zer zer) = refl
traceScalar (P.s4 zer pos zer zer) = refl
traceScalar (P.s4 pos pos zer zer) = refl
traceScalar (P.s4 neg pos zer zer) = refl
traceScalar (P.s4 zer neg zer zer) = refl
traceScalar (P.s4 pos neg zer zer) = refl
traceScalar (P.s4 neg neg zer zer) = refl
traceScalar (P.s4 zer zer pos zer) = refl
traceScalar (P.s4 pos zer pos zer) = refl
traceScalar (P.s4 neg zer pos zer) = refl
traceScalar (P.s4 zer pos pos zer) = refl
traceScalar (P.s4 pos pos pos zer) = refl
traceScalar (P.s4 neg pos pos zer) = refl
traceScalar (P.s4 zer neg pos zer) = refl
traceScalar (P.s4 pos neg pos zer) = refl
traceScalar (P.s4 neg neg pos zer) = refl
traceScalar (P.s4 zer zer neg zer) = refl
traceScalar (P.s4 pos zer neg zer) = refl
traceScalar (P.s4 neg zer neg zer) = refl
traceScalar (P.s4 zer pos neg zer) = refl
traceScalar (P.s4 pos pos neg zer) = refl
traceScalar (P.s4 neg pos neg zer) = refl
traceScalar (P.s4 zer neg neg zer) = refl
traceScalar (P.s4 pos neg neg zer) = refl
traceScalar (P.s4 neg neg neg zer) = refl
traceScalar (P.s4 zer zer zer pos) = refl
traceScalar (P.s4 pos zer zer pos) = refl
traceScalar (P.s4 neg zer zer pos) = refl
traceScalar (P.s4 zer pos zer pos) = refl
traceScalar (P.s4 pos pos zer pos) = refl
traceScalar (P.s4 neg pos zer pos) = refl
traceScalar (P.s4 zer neg zer pos) = refl
traceScalar (P.s4 pos neg zer pos) = refl
traceScalar (P.s4 neg neg zer pos) = refl
traceScalar (P.s4 zer zer pos pos) = refl
traceScalar (P.s4 pos zer pos pos) = refl
traceScalar (P.s4 neg zer pos pos) = refl
traceScalar (P.s4 zer pos pos pos) = refl
traceScalar (P.s4 pos pos pos pos) = refl
traceScalar (P.s4 neg pos pos pos) = refl
traceScalar (P.s4 zer neg pos pos) = refl
traceScalar (P.s4 pos neg pos pos) = refl
traceScalar (P.s4 neg neg pos pos) = refl
traceScalar (P.s4 zer zer neg pos) = refl
traceScalar (P.s4 pos zer neg pos) = refl
traceScalar (P.s4 neg zer neg pos) = refl
traceScalar (P.s4 zer pos neg pos) = refl
traceScalar (P.s4 pos pos neg pos) = refl
traceScalar (P.s4 neg pos neg pos) = refl
traceScalar (P.s4 zer neg neg pos) = refl
traceScalar (P.s4 pos neg neg pos) = refl
traceScalar (P.s4 neg neg neg pos) = refl
traceScalar (P.s4 zer zer zer neg) = refl
traceScalar (P.s4 pos zer zer neg) = refl
traceScalar (P.s4 neg zer zer neg) = refl
traceScalar (P.s4 zer pos zer neg) = refl
traceScalar (P.s4 pos pos zer neg) = refl
traceScalar (P.s4 neg pos zer neg) = refl
traceScalar (P.s4 zer neg zer neg) = refl
traceScalar (P.s4 pos neg zer neg) = refl
traceScalar (P.s4 neg neg zer neg) = refl
traceScalar (P.s4 zer zer pos neg) = refl
traceScalar (P.s4 pos zer pos neg) = refl
traceScalar (P.s4 neg zer pos neg) = refl
traceScalar (P.s4 zer pos pos neg) = refl
traceScalar (P.s4 pos pos pos neg) = refl
traceScalar (P.s4 neg pos pos neg) = refl
traceScalar (P.s4 zer neg pos neg) = refl
traceScalar (P.s4 pos neg pos neg) = refl
traceScalar (P.s4 neg neg pos neg) = refl
traceScalar (P.s4 zer zer neg neg) = refl
traceScalar (P.s4 pos zer neg neg) = refl
traceScalar (P.s4 neg zer neg neg) = refl
traceScalar (P.s4 zer pos neg neg) = refl
traceScalar (P.s4 pos pos neg neg) = refl
traceScalar (P.s4 neg pos neg neg) = refl
traceScalar (P.s4 zer neg neg neg) = refl
traceScalar (P.s4 pos neg neg neg) = refl
traceScalar (P.s4 neg neg neg neg) = refl

goldenAction : (x : P.Symplectic4) → multiply goldScalar x ≡ G.golden x
goldenAction (P.s4 zer zer zer zer) = refl
goldenAction (P.s4 pos zer zer zer) = refl
goldenAction (P.s4 neg zer zer zer) = refl
goldenAction (P.s4 zer pos zer zer) = refl
goldenAction (P.s4 pos pos zer zer) = refl
goldenAction (P.s4 neg pos zer zer) = refl
goldenAction (P.s4 zer neg zer zer) = refl
goldenAction (P.s4 pos neg zer zer) = refl
goldenAction (P.s4 neg neg zer zer) = refl
goldenAction (P.s4 zer zer pos zer) = refl
goldenAction (P.s4 pos zer pos zer) = refl
goldenAction (P.s4 neg zer pos zer) = refl
goldenAction (P.s4 zer pos pos zer) = refl
goldenAction (P.s4 pos pos pos zer) = refl
goldenAction (P.s4 neg pos pos zer) = refl
goldenAction (P.s4 zer neg pos zer) = refl
goldenAction (P.s4 pos neg pos zer) = refl
goldenAction (P.s4 neg neg pos zer) = refl
goldenAction (P.s4 zer zer neg zer) = refl
goldenAction (P.s4 pos zer neg zer) = refl
goldenAction (P.s4 neg zer neg zer) = refl
goldenAction (P.s4 zer pos neg zer) = refl
goldenAction (P.s4 pos pos neg zer) = refl
goldenAction (P.s4 neg pos neg zer) = refl
goldenAction (P.s4 zer neg neg zer) = refl
goldenAction (P.s4 pos neg neg zer) = refl
goldenAction (P.s4 neg neg neg zer) = refl
goldenAction (P.s4 zer zer zer pos) = refl
goldenAction (P.s4 pos zer zer pos) = refl
goldenAction (P.s4 neg zer zer pos) = refl
goldenAction (P.s4 zer pos zer pos) = refl
goldenAction (P.s4 pos pos zer pos) = refl
goldenAction (P.s4 neg pos zer pos) = refl
goldenAction (P.s4 zer neg zer pos) = refl
goldenAction (P.s4 pos neg zer pos) = refl
goldenAction (P.s4 neg neg zer pos) = refl
goldenAction (P.s4 zer zer pos pos) = refl
goldenAction (P.s4 pos zer pos pos) = refl
goldenAction (P.s4 neg zer pos pos) = refl
goldenAction (P.s4 zer pos pos pos) = refl
goldenAction (P.s4 pos pos pos pos) = refl
goldenAction (P.s4 neg pos pos pos) = refl
goldenAction (P.s4 zer neg pos pos) = refl
goldenAction (P.s4 pos neg pos pos) = refl
goldenAction (P.s4 neg neg pos pos) = refl
goldenAction (P.s4 zer zer neg pos) = refl
goldenAction (P.s4 pos zer neg pos) = refl
goldenAction (P.s4 neg zer neg pos) = refl
goldenAction (P.s4 zer pos neg pos) = refl
goldenAction (P.s4 pos pos neg pos) = refl
goldenAction (P.s4 neg pos neg pos) = refl
goldenAction (P.s4 zer neg neg pos) = refl
goldenAction (P.s4 pos neg neg pos) = refl
goldenAction (P.s4 neg neg neg pos) = refl
goldenAction (P.s4 zer zer zer neg) = refl
goldenAction (P.s4 pos zer zer neg) = refl
goldenAction (P.s4 neg zer zer neg) = refl
goldenAction (P.s4 zer pos zer neg) = refl
goldenAction (P.s4 pos pos zer neg) = refl
goldenAction (P.s4 neg pos zer neg) = refl
goldenAction (P.s4 zer neg zer neg) = refl
goldenAction (P.s4 pos neg zer neg) = refl
goldenAction (P.s4 neg neg zer neg) = refl
goldenAction (P.s4 zer zer pos neg) = refl
goldenAction (P.s4 pos zer pos neg) = refl
goldenAction (P.s4 neg zer pos neg) = refl
goldenAction (P.s4 zer pos pos neg) = refl
goldenAction (P.s4 pos pos pos neg) = refl
goldenAction (P.s4 neg pos pos neg) = refl
goldenAction (P.s4 zer neg pos neg) = refl
goldenAction (P.s4 pos neg pos neg) = refl
goldenAction (P.s4 neg neg pos neg) = refl
goldenAction (P.s4 zer zer neg neg) = refl
goldenAction (P.s4 pos zer neg neg) = refl
goldenAction (P.s4 neg zer neg neg) = refl
goldenAction (P.s4 zer pos neg neg) = refl
goldenAction (P.s4 pos pos neg neg) = refl
goldenAction (P.s4 neg pos neg neg) = refl
goldenAction (P.s4 zer neg neg neg) = refl
goldenAction (P.s4 pos neg neg neg) = refl
goldenAction (P.s4 neg neg neg neg) = refl

pentadicAction : (x : P.Symplectic4) → multiply pentScalar x ≡ G.pentadic x
pentadicAction (P.s4 zer zer zer zer) = refl
pentadicAction (P.s4 pos zer zer zer) = refl
pentadicAction (P.s4 neg zer zer zer) = refl
pentadicAction (P.s4 zer pos zer zer) = refl
pentadicAction (P.s4 pos pos zer zer) = refl
pentadicAction (P.s4 neg pos zer zer) = refl
pentadicAction (P.s4 zer neg zer zer) = refl
pentadicAction (P.s4 pos neg zer zer) = refl
pentadicAction (P.s4 neg neg zer zer) = refl
pentadicAction (P.s4 zer zer pos zer) = refl
pentadicAction (P.s4 pos zer pos zer) = refl
pentadicAction (P.s4 neg zer pos zer) = refl
pentadicAction (P.s4 zer pos pos zer) = refl
pentadicAction (P.s4 pos pos pos zer) = refl
pentadicAction (P.s4 neg pos pos zer) = refl
pentadicAction (P.s4 zer neg pos zer) = refl
pentadicAction (P.s4 pos neg pos zer) = refl
pentadicAction (P.s4 neg neg pos zer) = refl
pentadicAction (P.s4 zer zer neg zer) = refl
pentadicAction (P.s4 pos zer neg zer) = refl
pentadicAction (P.s4 neg zer neg zer) = refl
pentadicAction (P.s4 zer pos neg zer) = refl
pentadicAction (P.s4 pos pos neg zer) = refl
pentadicAction (P.s4 neg pos neg zer) = refl
pentadicAction (P.s4 zer neg neg zer) = refl
pentadicAction (P.s4 pos neg neg zer) = refl
pentadicAction (P.s4 neg neg neg zer) = refl
pentadicAction (P.s4 zer zer zer pos) = refl
pentadicAction (P.s4 pos zer zer pos) = refl
pentadicAction (P.s4 neg zer zer pos) = refl
pentadicAction (P.s4 zer pos zer pos) = refl
pentadicAction (P.s4 pos pos zer pos) = refl
pentadicAction (P.s4 neg pos zer pos) = refl
pentadicAction (P.s4 zer neg zer pos) = refl
pentadicAction (P.s4 pos neg zer pos) = refl
pentadicAction (P.s4 neg neg zer pos) = refl
pentadicAction (P.s4 zer zer pos pos) = refl
pentadicAction (P.s4 pos zer pos pos) = refl
pentadicAction (P.s4 neg zer pos pos) = refl
pentadicAction (P.s4 zer pos pos pos) = refl
pentadicAction (P.s4 pos pos pos pos) = refl
pentadicAction (P.s4 neg pos pos pos) = refl
pentadicAction (P.s4 zer neg pos pos) = refl
pentadicAction (P.s4 pos neg pos pos) = refl
pentadicAction (P.s4 neg neg pos pos) = refl
pentadicAction (P.s4 zer zer neg pos) = refl
pentadicAction (P.s4 pos zer neg pos) = refl
pentadicAction (P.s4 neg zer neg pos) = refl
pentadicAction (P.s4 zer pos neg pos) = refl
pentadicAction (P.s4 pos pos neg pos) = refl
pentadicAction (P.s4 neg pos neg pos) = refl
pentadicAction (P.s4 zer neg neg pos) = refl
pentadicAction (P.s4 pos neg neg pos) = refl
pentadicAction (P.s4 neg neg neg pos) = refl
pentadicAction (P.s4 zer zer zer neg) = refl
pentadicAction (P.s4 pos zer zer neg) = refl
pentadicAction (P.s4 neg zer zer neg) = refl
pentadicAction (P.s4 zer pos zer neg) = refl
pentadicAction (P.s4 pos pos zer neg) = refl
pentadicAction (P.s4 neg pos zer neg) = refl
pentadicAction (P.s4 zer neg zer neg) = refl
pentadicAction (P.s4 pos neg zer neg) = refl
pentadicAction (P.s4 neg neg zer neg) = refl
pentadicAction (P.s4 zer zer pos neg) = refl
pentadicAction (P.s4 pos zer pos neg) = refl
pentadicAction (P.s4 neg zer pos neg) = refl
pentadicAction (P.s4 zer pos pos neg) = refl
pentadicAction (P.s4 pos pos pos neg) = refl
pentadicAction (P.s4 neg pos pos neg) = refl
pentadicAction (P.s4 zer neg pos neg) = refl
pentadicAction (P.s4 pos neg pos neg) = refl
pentadicAction (P.s4 neg neg pos neg) = refl
pentadicAction (P.s4 zer zer neg neg) = refl
pentadicAction (P.s4 pos zer neg neg) = refl
pentadicAction (P.s4 neg zer neg neg) = refl
pentadicAction (P.s4 zer pos neg neg) = refl
pentadicAction (P.s4 pos pos neg neg) = refl
pentadicAction (P.s4 neg pos neg neg) = refl
pentadicAction (P.s4 zer neg neg neg) = refl
pentadicAction (P.s4 pos neg neg neg) = refl
pentadicAction (P.s4 neg neg neg neg) = refl

kappaAnti : conjugate kappa ≡ G.antipode kappa
kappaAnti = refl

goldenFixed : conjugate goldScalar ≡ goldScalar
goldenFixed = refl

-- No blanket associativity/distributivity or primitive-root existence
-- asserted here. Original tower owns inverse79 and norm10 proof bodies.
