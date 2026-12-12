module DASHI.Algebra.Quantum.ShorNativeReciprocalSubstitutionExact where

-- Prove the arbitrary-input conjugation laws from a finite certificate
-- on the ACTUAL modulus, not from finite sampling of coefficient pairs.
-- All evaluation and remainder operations stay in the same reduced list.
open import DASHI.Core.Prelude
import DASHI.Core.GovernedDiagramCore as G
import DASHI.Core.GovernedIndexedResidualCubeExact as Cube
import Agda.Builtin.Bool as ChartBool
open import Data.List.Base using (length; replicate; _++_; allFin; map; cartesianProductWith)
import Data.List.Properties as LP
open import Data.List.Membership.Propositional using (_∈_)
import Data.List.Membership.Propositional.Properties as MemP
import Data.List.Relation.Unary.AllPairs.Core as AllPairs
import Data.List.Relation.Unary.Unique.Propositional as Unique
import Data.List.Relation.Unary.Unique.Propositional.Properties as UniqueP
import Data.List.Relation.Unary.Any as Any
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ)
import Data.Rational.Properties as RP
open import Relation.Nullary using (Dec; yes; no)
import Data.Fin.Base as Fin
import Data.Fin.Properties as FinP
import Data.Rational.Base as Rat
import Agda.Builtin.Int
open import Data.Nat.Base using (nonZero)
import Data.Nat.DivMod as DM
import Data.Nat.Divisibility as Div
import Data.Nat.Coprimality as Cp
import Data.Nat.Primality as Prime
import Data.Nat.Primality.Factorisation as Fact
import Data.Nat.ListAction as Prod
import Data.List.Relation.Unary.All as All
import Data.Nat.Induction as NI
open import Induction.WellFounded using (Acc; acc)
import Data.Nat.Solver as NatSolver
open NatSolver.+-*-Solver using () renaming (solve to natSolve; _:+_ to _:+N_; _:*_ to _:*N_; con to conN; _:=_ to _:=N_)
import DASHI.Algebra.Quantum.ShorCyclicPhaseAmplitudeQFTExact as A
import DASHI.Algebra.Quantum.ShorNativeDegreePositiveExact as Degree
import DASHI.Algebra.Quantum.ShorFiniteVectorAmplitudeRegisterExact as V
import DASHI.Algebra.Quantum.ShorCyclicCharacterResolutionExact as R
open import DASHI.Algebra.Quantum.ShorNativeBinomialApartExact using (differenceAdd; predLe; natQ)
import DASHI.Foundations.Base369Nat as B369
open import DASHI.Algebra.Quantum.ShorGeneralCyclotomicReductionExact
open import DASHI.Algebra.Quantum.ShorGeneralCyclotomicEvaluationExact
open import DASHI.Algebra.Quantum.ShorGeneralCyclotomicDivisionProofExact
  using (zipLength; scaleLength; shiftLength)
open import DASHI.Algebra.Quantum.ShorRationalPolynomialExtensionalityExact
  using (constantEval; evalExtensional)
open import DASHI.Algebra.Quantum.ShorNativeNormalizedAuthorityExact using (Dimension)
import DASHI.Algebra.Quantum.ShorNormalizedCharacterMatrixExact as M
import DASHI.Physics.Closure.R2P227729BilinearCyclotomicPadCutExact as B
import DASHI.Physics.Closure.R2P227729FourierObserverIncidenceExact as Pairs
import Data.List.Relation.Binary.Permutation.Propositional as Perm
import Data.List.Relation.Binary.Permutation.Propositional.Properties as PermP
import DASHI.Mathematics.NumberTheory.FiniteWeightedReindexExact as Reindex
import DASHI.Crypto.ShorFiniteVectorBornWeightsExact as W

open import Data.Rational.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; con; _:=_)
open import DASHI.Algebra.Quantum.ShorNativeAllOrderCarrierExact using (rawPower; rawPowerEval)
open import DASHI.Algebra.Quantum.ShorNativeProperProductExact using (binomialEval; DividesP; headDivides)
open import DASHI.Algebra.Quantum.ShorNativeFamilyIndexWeldExact using (BuiltThrough; builtZero; builtNext)
open import DASHI.Algebra.Quantum.ShorNativeMonicFactorReceiptExact using (factorList; factorListEval)
open import DASHI.Algebra.Quantum.ShorRationalPolynomialDegreeExact using (trimNonzero)

-- Uniform bounded modular cancellation, using the actual Nat
-- remainder and Euclid's coprime-divisor lemma (no residue oracle).
modAt : Nat → Nat → Nat
modAt d x = DM._%_ x (suc d) {{nonZero}}

quotAt : Nat → Nat → Nat
quotAt d x = DM._/_ x (suc d) {{nonZero}}

modDifferenceDivides : ∀ d x y → modAt d x ≡ modAt d y →
  Div._∣_ (suc d) (x ∸ y)
modDifferenceDivides d x y eq =
  Div.divides (quotAt d x ∸ quotAt d y)
    (trans (cong₂ _∸_ (DM.m≡m%n+[m/n]*n x (suc d))
                        (DM.m≡m%n+[m/n]*n y (suc d)))
      (trans (cong (λ r → (modAt d x + quotAt d x * suc d) ∸
                         (r + quotAt d y * suc d)) (sym eq))
        (trans ([m+n]∸[m+o]≡n∸o (modAt d x)
                  (quotAt d x * suc d) (quotAt d y * suc d))
          (sym (*-distribʳ-∸ (suc d) (quotAt d x) (quotAt d y))))))

boundedDivisorZero : ∀ d x → x < suc d → Div._∣_ (suc d) x → x ≡ zero
boundedDivisorZero d zero lt h = refl
boundedDivisorZero d (suc x) lt h =
  ⊥-elim (<⇒≱ lt (Div.∣⇒≤ h))

coprimeScaledInjective : ∀ d c a b → Cp.Coprime (suc d) c →
  a < suc d → b < suc d →
  modAt d (c * a) ≡ modAt d (c * b) → a ≡ b
coprimeScaledInjective d c a b cp aBound bBound eq =
  ≤-antisym (m∸n≡0⇒m≤n (oneWay a b aBound eq))
            (m∸n≡0⇒m≤n (oneWay b a bBound (sym eq)))
  where
    oneWay : ∀ x y → x < suc d →
      modAt d (c * x) ≡ modAt d (c * y) → x ∸ y ≡ zero
    oneWay x y bound same =
      boundedDivisorZero d (x ∸ y) (≤-<-trans (m∸n≤m x y) bound)
        (Cp.coprime-divisor cp
          (subst (Div._∣_ (suc d)) (sym (*-distribˡ-∸ c x y))
            (modDifferenceDivides d (c * x) (c * y) same)))

-- Prime square fibres on the original natural remainder carrier.
-- Ordered differences avoid introducing signed integer residues.
primeBoundedCoprime : ∀ p a → Prime.Prime p → 0 < a → a < p →
  Cp.Coprime p a
primeBoundedCoprime p a pr positive bound (dp , da)
  with Prime.prime⇒irreducible pr dp
... | inj₁ one = one
... | inj₂ refl = ⊥-elim (<⇒≱ bound (Div.∣⇒≤ da))

squareDifference : ∀ x y → y ≤ x →
  x * x ∸ y * y ≡ (x ∸ y) * (x + y)
squareDifference x y le =
  trans (cong (λ a → a * a ∸ y * y) (sym split))
    (trans (cong (_∸ (y * y)) expand)
      (trans (m+n∸n≡m _ _)
        (cong ((x ∸ y) *_) (cong (_+ y) split))))
  where
    split : (x ∸ y) + y ≡ x
    split = m∸n+n≡m le
    expand : ((x ∸ y) + y) * ((x ∸ y) + y) ≡
      (x ∸ y) * (((x ∸ y) + y) + y) + y * y
    expand = natSolve 2 (λ a b →
      (a :+N b) :*N (a :+N b) :=N
      a :*N ((a :+N b) :+N b) :+N b :*N b)
      refl (x ∸ y) y

primeSquareOrdered : ∀ d x y → Prime.Prime (suc d) →
  y ≤ x → x < suc d → y < suc d →
  modAt d (x * x) ≡ modAt d (y * y) →
  (x ≡ y) ⊎ (x + y ≡ suc d)
primeSquareOrdered d x y pr le xb yb same with x ≟ y
... | yes eq = inj₁ eq
... | no apart = inj₂ sumExact
  where
    p = suc d
    diff = x ∸ y
    diffPositive : 0 < diff
    diffPositive = m<n⇒0<n∸m (≤∧≢⇒< le (λ eq → apart (sym eq)))
    diffBound : diff < p
    diffBound = ≤-<-trans (m∸n≤m x y) xb
    productDivides : Div._∣_ p (diff * (x + y))
    productDivides = subst (Div._∣_ p) (squareDifference x y le)
      (modDifferenceDivides d (x * x) (y * y) same)
    sumDivides : Div._∣_ p (x + y)
    sumDivides = Cp.coprime-divisor
      (primeBoundedCoprime p diff pr diffPositive diffBound) productDivides
    sumPositive : 0 < x + y
    sumPositive = <-≤-trans diffPositive
      (≤-trans (m∸n≤m x y) (m≤m+n x y))
    sumBelowDouble : x + y < p + p
    sumBelowDouble = +-mono-< xb yb
    sumExact : x + y ≡ p
    sumExact with sumDivides
    ... | Div.divides zero eq = ⊥-elim (<-irrefl (trans eq (*-zeroˡ p)) sumPositive)
    ... | Div.divides (suc zero) eq = trans eq (*-identityˡ p)
    ... | Div.divides (suc (suc k)) eq =
      ⊥-elim (<⇒≱ sumBelowDouble
        (subst (p + p ≤_) (sym eq)
          (subst (_≤ (suc (suc k) * p))
            (cong (p +_) (*-identityˡ p))
            (*-monoˡ-≤ p (s≤s (s≤s z≤n))))))

primeSquareFibre : ∀ d x y → Prime.Prime (suc d) →
  x < suc d → y < suc d →
  modAt d (x * x) ≡ modAt d (y * y) →
  (x ≡ y) ⊎ (x + y ≡ suc d)
primeSquareFibre d x y pr xb yb same with y ≤? x
... | yes le = primeSquareOrdered d x y pr le xb yb same
... | no apart with primeSquareOrdered d y x pr
  (<⇒≤ (≰⇒> apart)) yb xb (sym same)
...   | inj₁ eq = inj₁ (sym eq)
...   | inj₂ eq = inj₂ (trans (+-comm x y) eq)

-- Reverse the ordered difference argument without a field coercion.
squareAntipodalOrdered : ∀ d x y → y ≤ x → x + y ≡ suc d →
  modAt d (x * x) ≡ modAt d (y * y)
squareAntipodalOrdered d x y le sum =
  trans (cong (modAt d) expansion)
    (DM.[m+kn]%n≡m%n (y * y) (x ∸ y) (suc d))
  where
    split : (x ∸ y) + y ≡ x
    split = m∸n+n≡m le
    expansion : x * x ≡ y * y + (x ∸ y) * suc d
    expansion = trans (cong (λ a → a * a) (sym split))
      (trans (natSolve 2 (λ a b →
        (a :+N b) :*N (a :+N b) :=N
        b :*N b :+N a :*N ((a :+N b) :+N b))
        refl (x ∸ y) y)
        (cong (λ z → y * y + (x ∸ y) * z)
          (trans (cong (_+ y) split) sum)))

squareAntipodal : ∀ d x y → x + y ≡ suc d →
  modAt d (x * x) ≡ modAt d (y * y)
squareAntipodal d x y sum with y ≤? x
... | yes le = squareAntipodalOrdered d x y le sum
... | no apart = sym (squareAntipodalOrdered d y x
  (<⇒≤ (≰⇒> apart)) (trans (+-comm y x) sum))

primeSquareFibreReverse : ∀ d x y →
  (x ≡ y) ⊎ (x + y ≡ suc d) →
  modAt d (x * x) ≡ modAt d (y * y)
primeSquareFibreReverse d x y (inj₁ refl) = refl
primeSquareFibreReverse d x y (inj₂ sum) = squareAntipodal d x y sum

-- On the closed lower half of an odd conductor the square map is
-- injective: two lower representatives cannot sum to the conductor.
halfSquareInjective : ∀ t x y → Prime.Prime (suc (2 * t)) →
  x ≤ t → y ≤ t →
  modAt (2 * t) (x * x) ≡ modAt (2 * t) (y * y) → x ≡ y
halfSquareInjective t x y pr xb yb same
  with primeSquareFibre (2 * t) x y pr
    (≤-<-trans xb (s≤s (subst (t ≤_) (sym (cong (t +_) (*-identityˡ t))) (m≤m+n t t))))
    (≤-<-trans yb (s≤s (subst (t ≤_) (sym (cong (t +_) (*-identityˡ t))) (m≤m+n t t)))) same
... | inj₁ eq = eq
... | inj₂ sum = ⊥-elim (<⇒≱ (s≤s (≤-refl {2 * t}))
    (subst (_≤ 2 * t) sum
      (subst (x + y ≤_) (sym double) (+-mono-≤ xb yb))))
  where
    double : 2 * t ≡ t + t
    double = cong (t +_) (*-identityˡ t)

-- Multiplicative congruence on the original remainder carrier.
-- Reduce one factor by its actual Euclidean decomposition.
modMulReduceLeft : ∀ d x y →
  modAt d (x * y) ≡ modAt d (modAt d x * y)
modMulReduceLeft d x y =
  trans (cong (λ a → modAt d (a * y)) (DM.m≡m%n+[m/n]*n x (suc d)))
    (trans (cong (modAt d) expand)
      (DM.[m+kn]%n≡m%n (modAt d x * y) (quotAt d x * y) (suc d)))
  where
    expand : (modAt d x + quotAt d x * suc d) * y ≡
      modAt d x * y + (quotAt d x * y) * suc d
    expand = natSolve 4 (λ a b p y →
      (a :+N b :*N p) :*N y :=N
      a :*N y :+N (b :*N y) :*N p)
      refl (modAt d x) (quotAt d x) (suc d) y

modMulReduceRight : ∀ d x y →
  modAt d (x * y) ≡ modAt d (x * modAt d y)
modMulReduceRight d x y =
  trans (cong (modAt d) (*-comm x y))
    (trans (modMulReduceLeft d y x)
      (cong (modAt d) (*-comm (modAt d y) x)))

modMulCong : ∀ d a b c e →
  modAt d a ≡ modAt d b → modAt d c ≡ modAt d e →
  modAt d (a * c) ≡ modAt d (b * e)
modMulCong d a b c e ab ce =
  trans (modMulReduceLeft d a c)
    (trans (cong (λ x → modAt d (x * c)) ab)
      (trans (sym (modMulReduceLeft d b c))
        (trans (modMulReduceRight d b c)
          (trans (cong (λ x → modAt d (b * x)) ce)
            (sym (modMulReduceRight d b e))))))

-- A root of minus one acts by a quarter-turn on the square
-- observation. This is an actual arithmetic equivariance law,
-- not an identification with an unrelated finite C4 carrier.
quarterTurnSquare : ∀ d i x → modAt d (i * i) ≡ modAt d d →
  modAt d (modAt d (i * x) * modAt d (i * x)) ≡
  modAt d (d * (x * x))
quarterTurnSquare d i x root =
  trans (modMulCong d (modAt d (i * x)) (i * x)
    (modAt d (i * x)) (i * x)
    (DM.m<n⇒m%n≡m (DM.m%n<n (i * x) (suc d)))
    (DM.m<n⇒m%n≡m (DM.m%n<n (i * x) (suc d))))
    (trans (cong (modAt d) (natSolve 2 (λ i x →
      (i :*N x) :*N (i :*N x) :=N (i :*N i) :*N (x :*N x))
      refl i x))
      (modMulCong d (i * i) d (x * x) (x * x) root refl))

-- Positive conductor decomposition. Structural parity first, then
-- well-founded descent only on the strictly smaller even half.
twoPower : Nat → Nat
twoPower zero = 1
twoPower (suc e) = 2 * twoPower e

parityWitness : ∀ m → (Σ Nat (λ k → m ≡ 2 * k)) ⊎
  (Σ Nat (λ k → m ≡ suc (2 * k)))
parityWitness zero = inj₁ (zero , refl)
parityWitness (suc zero) = inj₂ (zero , refl)
parityWitness (suc (suc m)) with parityWitness m
... | inj₁ (k , eq) = inj₁ (suc k ,
    trans (cong (λ x → suc (suc x)) eq) (sym (*-suc 2 k)))
... | inj₂ (k , eq) = inj₂ (suc k ,
    trans (cong (λ x → suc (suc x)) eq) (cong suc (sym (*-suc 2 k))))

oddCoprimeTwo : ∀ t → Cp.Coprime (suc (2 * t)) 2
oddCoprimeTwo zero = Cp.1-coprimeTo 2
oddCoprimeTwo (suc t) =
  subst (λ q → Cp.Coprime q 2)
    (cong suc (sym (*-suc 2 t)))
    (Cp.coprime-+ (oddCoprimeTwo t))

coprimeDouble : ∀ u q → Cp.Coprime 2 q → Cp.Coprime u q →
  Cp.Coprime (2 * u) q
coprimeDouble u q twoCP uCP {d} (dDouble , dq) =
  uCP (Cp.coprime-divisor dTwo dDouble , dq)
  where
    dTwo : Cp.Coprime d 2
    dTwo (kd , kTwo) = twoCP (kTwo , Div.∣-trans kd dq)

powerCoprimeOdd : ∀ e t → Cp.Coprime (twoPower e) (suc (2 * t))
powerCoprimeOdd zero t = Cp.1-coprimeTo (suc (2 * t))
powerCoprimeOdd (suc e) t =
  coprimeDouble (twoPower e) (suc (2 * t))
    (Cp.sym (oddCoprimeTwo t)) (powerCoprimeOdd e t)

record PositiveConductor (m : Nat) : Set where
  constructor conductor
  field
    exponent oddIndex : Nat
    factorization : m ≡ twoPower exponent * suc (2 * oddIndex)

positiveConductorAcc : ∀ m → Acc _<_ m → 0 < m → PositiveConductor m
positiveConductorAcc zero access ()
positiveConductorAcc (suc m) (acc smaller) positive
  with parityWitness (suc m)
... | inj₂ (t , eq) = conductor zero t
    (trans eq (sym (*-identityˡ (suc (2 * t)))))
... | inj₁ (zero , ())
... | inj₁ (suc k , eq) with positiveConductorAcc (suc k)
    (smaller (subst (suc k <_) (sym eq)
      (subst (suc k <_) (sym (cong (suc k +_) (*-identityˡ (suc k))))
        (m<m+n (suc k) (s≤s z≤n))))) (s≤s z≤n)
...   | conductor e t fact = conductor (suc e) t
      (trans eq (trans (cong (2 *_) fact)
        (sym (*-assoc 2 (twoPower e) (suc (2 * t))))))

positiveConductor : ∀ m → 0 < m → PositiveConductor m
positiveConductor m = positiveConductorAcc m (NI.<-wellFounded m)

module AtDimension (n : Nat) where
  module D = Dimension n
  module C = D.C
  module P = D.P
  module Q = D.Q
  module K = D.K
  module E = D.E
  open D using (starList; star)

  infixl 6 _+R_
  infixl 7 _*R_
  _+R_ = C.addR
  _*R_ = C.mulR
  z = C.zeroR
  one = C.oneR
  power = P.powerR D.reciprocal

  reducedEval : ∀ a b → (∀ x → eval x a ≡ eval x b) → C.reduce a ≡ C.reduce b
  reducedEval a b h = D.ext (D.O.R.Reflection.reduceCongruent (Q.fromEvaluation a b h))

  reduceAdd : ∀ a b → C.reduce (add a b) ≡ C.reduce a +R C.reduce b
  reduceAdd a b = D.reflect
    (Q.trans~ (Q.sym~ (Q.reduction (add a b)))
      (Q.trans~ (Q.add~ (Q.reduction a) (Q.reduction b))
        (Q.reduction (add (C.coefficients (C.reduce a)) (C.coefficients (C.reduce b))))))

  reduceMul : ∀ a b → C.reduce (mul a b) ≡ C.reduce a *R C.reduce b
  reduceMul a b = D.reflect
    (Q.trans~ (Q.sym~ (Q.reduction (mul a b)))
      (Q.trans~ (Q.mul~ (Q.reduction a) (Q.reduction b))
        (Q.reduction (mul (C.coefficients (C.reduce a)) (C.coefficients (C.reduce b))))))

  scalar : ℚ → C.Reduced
  scalar a = C.reduce (a ∷ [])

  scalarZero : scalar 0ℚ ≡ z
  scalarZero = reducedEval (0ℚ ∷ []) [] (λ x → constantEval x 0ℚ)

  scalarAdd : ∀ a b → scalar (a ⊕ b) ≡ scalar a +R scalar b
  scalarAdd a b = trans (reducedEval ((a ⊕ b) ∷ []) (add (a ∷ []) (b ∷ []))
    (λ x → trans (constantEval x (a ⊕ b))
      (sym (trans (evalAdd x (a ∷ []) (b ∷ []))
        (cong₂ _⊕_ (constantEval x a) (constantEval x b))))))
    (reduceAdd (a ∷ []) (b ∷ []))

  scalarMul : ∀ a b → scalar (a ⊗ b) ≡ scalar a *R scalar b
  scalarMul a b = trans (reducedEval ((a ⊗ b) ∷ []) (mul (a ∷ []) (b ∷ []))
    (λ x → trans (constantEval x (a ⊗ b))
      (sym (trans (evalMul x (a ∷ []) (b ∷ []))
        (cong₂ _⊗_ (constantEval x a) (constantEval x b))))))
    (reduceMul (a ∷ []) (b ∷ []))

  powerAdd : ∀ a b → power (a + b) ≡ power a *R power b
  powerAdd zero b = sym (D.mulLeft (power b))
  powerAdd (suc a) b = trans (cong (D.reciprocal *R_) (powerAdd a b))
    (sym (D.mulAssoc D.reciprocal (power a) (power b)))

  leadingZero : ∀ as → starList (0ℚ ∷ as) ≡ starList as
  leadingZero as rewrite scalarZero | D.zeroLeft (power (length as)) = D.addLeft (starList as)

  starTrim : ∀ as → starList (trim as) ≡ starList as
  starTrim [] = refl
  starTrim (a ∷ as) with RP._≟_ a 0ℚ
  ... | yes refl = trans (starTrim as) (sym (leadingZero as))
  ... | no _ = refl

  starPad : ∀ k as → starList (replicate k 0ℚ ++ as) ≡ starList as
  starPad zero as = refl
  starPad (suc k) as = trans (leadingZero (replicate k 0ℚ ++ as)) (starPad k as)

  starZip : ∀ as bs → length as ≡ length bs →
    starList (zipAdd as bs) ≡ starList as +R starList bs
  starZip [] [] h = sym (D.addLeft z)
  starZip [] (_ ∷ _) ()
  starZip (_ ∷ _) [] ()
  starZip (a ∷ as) (b ∷ bs) h rewrite zipLength as bs (suc-injective h)
    | scalarAdd a b | starZip as bs (suc-injective h) | sym (suc-injective h) =
    trans (cong (_+R (starList as +R starList bs))
      (D.distribR (scalar a) (scalar b) (power (length as))))
      (B.sumShuffle4 (M.ops D.authority) D.laws
        (scalar a *R power (length as)) (scalar b *R power (length as))
        (starList as) (starList bs))

  starAddRaw : ∀ as bs → starList (add as bs) ≡ starList as +R starList bs
  starAddRaw as bs = trans (starTrim (zipAdd pa pb))
    (trans (starZip pa pb (padsEqual as bs))
      (cong₂ _+R_ (starPad (length bs ∸ length as) as) (starPad (length as ∸ length bs) bs)))
    where
      pa = replicate (length bs ∸ length as) 0ℚ ++ as
      pb = replicate (length as ∸ length bs) 0ℚ ++ bs

  starScale : ∀ a as → starList (scale a as) ≡ scalar a *R starList as
  starScale a [] = sym (D.zeroRight (scalar a))
  starScale a (b ∷ bs) rewrite scaleLength a bs | scalarMul a b | starScale a bs =
    trans (cong (_+R (scalar a *R starList bs))
      (D.mulAssoc (scalar a) (scalar b) (power (length bs))))
      (sym (D.distribL (scalar a) (scalar b *R power (length bs)) (starList bs)))

  starZeros : ∀ k → starList (replicate k 0ℚ) ≡ z
  starZeros zero = refl
  starZeros (suc k) = trans (leadingZero (replicate k 0ℚ)) (starZeros k)

  starShift : ∀ as k → starList (shift as k) ≡ starList as *R power k
  starShift [] k = trans (starZeros k) (sym (D.zeroLeft (power k)))
  starShift (a ∷ as) k rewrite shiftLength as k | powerAdd (length as) k | starShift as k =
    trans (cong (_+R (starList as *R power k))
      (sym (D.mulAssoc (scalar a) (power (length as)) (power k))))
      (sym (D.distribR (scalar a *R power (length as)) (starList as) (power k)))

  mulSwap : ∀ a b c → (a *R b) *R c ≡ (a *R c) *R b
  mulSwap a b c = trans (D.mulAssoc a b c)
    (trans (cong (a *R_) (D.mulComm b c)) (sym (D.mulAssoc a c b)))

  starMulRaw : ∀ as bs → starList (mul as bs) ≡ starList as *R starList bs
  starMulRaw [] bs = sym (D.zeroLeft (starList bs))
  starMulRaw (a ∷ as) bs = trans (starAddRaw (shift (scale a bs) (length as)) (mul as bs))
    (trans (cong₂ _+R_
      (trans (starShift (scale a bs) (length as))
        (cong (_*R power (length as)) (starScale a bs)))
      (starMulRaw as bs))
      (trans (cong (_+R (starList as *R starList bs))
        (mulSwap (scalar a) (starList bs) (power (length as))))
        (sym (D.distribR (scalar a *R power (length as)) (starList as) (starList bs)))))

  -- All-rational polynomial equality reflects to literal trim equality.
  -- This lets the reciprocal substitution consume actual quotient
  -- witnesses without evaluating at a rational approximation of a root.
  starRespect : ∀ a b → (∀ x → eval x a ≡ eval x b) → starList a ≡ starList b
  starRespect a b h = trans (sym (starTrim a))
    (trans (cong starList (evalExtensional a b h)) (starTrim b))

  -- Uniform reciprocal-modulus vanishing. We only require regularity
  -- of the proper factors at the reciprocal root, not a field law.
  starOne : starList (1ℚ ∷ []) ≡ one
  starOne = trans (cong (_+R z) (D.mulRight one)) (D.addRight one)

  starPower : ∀ k → starList (rawPower k) ≡ power k
  starPower k = trans (starShift (1ℚ ∷ []) k)
    (trans (cong (_*R power k) starOne) (D.mulLeft (power k)))

  starBinomialPlus : ∀ k → starList (xnMinusOne k) +R one ≡ power k
  starBinomialPlus k = trans (cong (starList (xnMinusOne k) +R_) (sym starOne))
    (trans (sym (starAddRaw (xnMinusOne k) (1ℚ ∷ [])))
      (trans (starRespect (add (xnMinusOne k) (1ℚ ∷ [])) (rawPower k) identity)
        (starPower k)))
    where
      identity : ∀ x → eval x (add (xnMinusOne k) (1ℚ ∷ [])) ≡ eval x (rawPower k)
      identity x rewrite evalAdd x (xnMinusOne k) (1ℚ ∷ [])
        | binomialEval k x | constantEval x 1ℚ | rawPowerEval k x =
        solve 1 (λ t → t :+ con (negR 1ℚ) :+ con 1ℚ := t) refl (pow x k)

  reciprocalRoot : D.reciprocal *R C.rootR ≡ one
  reciprocalRoot = trans (cong (D.reciprocal *R_) (sym (D.mulRight C.rootR)))
    (trans (sym (D.ext (D.O.rootPowerAdd (fourIndex n) 1)))
      (trans (cong P.rootPowerR (+-comm (fourIndex n) 1))
        (D.ext D.O.rootCycle)))

  reciprocalPower : ∀ k → power k *R P.rootPowerR k ≡ one
  reciprocalPower zero = D.mulRight one
  reciprocalPower (suc k) =
    trans (B.productShuffle4 (M.ops D.authority) D.laws
      D.reciprocal (power k) C.rootR (P.rootPowerR k))
      (trans (cong₂ _*R_ reciprocalRoot (reciprocalPower k)) (D.mulRight one))

  fullReciprocal : power D.fullOrder ≡ one
  fullReciprocal = trans (sym (D.mulRight (power D.fullOrder)))
    (trans (cong (power D.fullOrder *R_) (sym (D.ext D.O.rootCycle)))
      (reciprocalPower D.fullOrder))

  fullBinomialZero : starList (xnMinusOne D.fullOrder) ≡ z
  fullBinomialZero = D.cancel one _ _
    (trans (D.addComm one (starList (xnMinusOne D.fullOrder)))
      (trans (starBinomialPlus D.fullOrder)
        (trans fullReciprocal (sym (D.addRight one)))))

  Regular : C.Reduced → Set
  Regular a = ∀ x → a *R x ≡ z → x ≡ z

  regularOne : Regular one
  regularOne x h = trans (sym (D.mulLeft x)) h

  regularMul : ∀ a b → Regular a → Regular b → Regular (a *R b)
  regularMul a b ra rb x h = rb x (ra (b *R x)
    (trans (sym (D.mulAssoc a b x)) h))

  -- From (r^k-1)x=0 obtain r^k x=x, then z^k x=x, and use
  -- the original positive-root difference inverse to conclude x=0.
  smallerRegular : ∀ k → suc k ≤ fourIndex n →
    Regular (starList (xnMinusOne (suc k)))
  smallerRegular k le x h with D.O.differenceInverse k le
  ... | w , witness = D.Characters.fixedZero (P.rootPowerR (suc k)) w x
    (D.ext witness) positiveFixed
    where
      b = starList (xnMinusOne (suc k))
      r = power (suc k)
      t = P.rootPowerR (suc k)

      reciprocalFixed : r *R x ≡ x
      reciprocalFixed = trans (cong (_*R x) (sym (starBinomialPlus (suc k))))
        (trans (D.distribR b one x)
          (trans (cong₂ _+R_ h (D.mulLeft x)) (D.addLeft x)))

      positiveFixed : t *R x ≡ x
      positiveFixed = trans (cong (t *R_) (sym reciprocalFixed))
        (trans (sym (D.mulAssoc t r x))
          (trans (cong (_*R x)
            (trans (D.mulComm t r) (reciprocalPower (suc k)))) (D.mulLeft x)))

  -- Divisor of a regular element is regular. The polynomial
  -- evaluation witness is consumed BEFORE descending substitution.
  regularDivisor : ∀ p f → DividesP p f → Regular (starList f) → Regular (starList p)
  regularDivisor p f (q , h) rf x hx = rf x
    (trans (cong (_*R x)
      (trans (starRespect f (mul p q)
        (λ t → trans (h t) (sym (evalMul t p q)))) (starMulRaw p q)))
      (trans (D.mulComm (starList p *R starList q) x)
        (trans (sym (D.mulAssoc x (starList p) (starList q)))
          (trans (cong (_*R starList q) (trans (D.mulComm x (starList p)) hx))
            (D.zeroLeft (starList q))))))

  properRegular : ∀ {k t} → BuiltThrough k t → k ≤ fourIndex n →
    Regular (starList (factorList D.fullOrder t))
  properRegular builtZero le x h = regularOne x
    (trans (cong (_*R x) (sym starOne)) h)
  properRegular (builtNext {d} {prev} {phi} old step conserved) le
    with divides (suc d) D.fullOrder
  ... | false = properRegular old (≤-trans (n≤1+n d) le)
  ... | true = transport (starMulRaw phi (factorList D.fullOrder prev))
    (regularMul (starList phi) (starList (factorList D.fullOrder prev))
      (regularDivisor phi (xnMinusOne (suc d)) (headDivides d prev phi conserved)
        (smallerRegular d le))
      (properRegular old (≤-trans (n≤1+n d) le)))
    where
      transport : ∀ {a b} → a ≡ b → Regular b → Regular a
      transport refl h = h

  modulusZeroUniform : starList C.p ≡ z
  modulusZeroUniform = properRegular D.O.previousTrace ≤-refl (starList C.p)
    (trans (sym (starMulRaw (factorList D.fullOrder D.O.previous) C.p))
      (trans (starRespect (mul (factorList D.fullOrder D.O.previous) C.p)
        (xnMinusOne D.fullOrder)
        (λ x → trans (evalMul x (factorList D.fullOrder D.O.previous) C.p)
          (trans (cong (_⊗ eval x C.p) (factorListEval D.fullOrder D.O.previous x))
            (D.O.conserved x)))) fullBinomialZero))

  module Descend (modulusZero : starList C.p ≡ z) where
    starReduce : ∀ a → starList a ≡ star (C.reduce a)
    starReduce a with Q.reduction a
    ... | q , h = trans (starRespect a (add (C.coefficients (C.reduce a)) (mul C.p q))
      (λ x → trans (h x)
        (sym (trans (evalAdd x (C.coefficients (C.reduce a)) (mul C.p q))
          (cong (eval x (C.coefficients (C.reduce a)) ⊕_) (evalMul x C.p q))))))
      (trans (starAddRaw (C.coefficients (C.reduce a)) (mul C.p q))
        (trans (cong (star (C.reduce a) +R_)
          (trans (starMulRaw C.p q)
            (trans (cong (_*R starList q) modulusZero) (D.zeroLeft (starList q)))))
          (D.addRight (star (C.reduce a)))))

    starZero : star z ≡ z
    starZero = sym (starReduce [])

    starAdd : ∀ a b → star (a +R b) ≡ star a +R star b
    starAdd a b = trans (sym (starReduce (add (C.coefficients a) (C.coefficients b))))
      (starAddRaw (C.coefficients a) (C.coefficients b))

    starMul : ∀ a b → star (a *R b) ≡ star a *R star b
    starMul a b = trans (sym (starReduce (mul (C.coefficients a) (C.coefficients b))))
      (starMulRaw (C.coefficients a) (C.coefficients b))

  module UniformStar = Descend modulusZeroUniform

  -- Uniform conjugation and both original matrix orientations. The
  -- only normalization input here is the actual folded alpha square
  -- and reality; no independent character or matrix premise.
  module S = UniformStar

  reducedPower : ∀ k → C.reduce (rawPower k) ≡ P.rootPowerR k
  reducedPower k = trans (D.ext (D.O.R.Reflection.reduceCongruent (D.O.powerWitness k)))
    (D.ext (C.reduceFixed (P.rootPowerR k)))

  starRootPower : ∀ k → star (P.rootPowerR k) ≡ power k
  starRootPower k = trans (cong star (sym (reducedPower k)))
    (trans (sym (S.starReduce (rawPower k))) (starPower k))

  phase : Nat → Nat → C.Reduced
  phase = E.forwardPhase

  phaseSym : ∀ i j → phase i j ≡ phase j i
  phaseSym i j = cong (λ k → P.rootPowerR (4 * k)) (*-comm i j)

  phaseUnit : ∀ i j → star (phase i j) *R phase i j ≡ one
  phaseUnit i j = trans (cong (_*R phase i j) (starRootPower (4 * (i * j))))
    (reciprocalPower (4 * (i * j)))

  -- Both exponents sum to an integral multiple of the SAME order.
  complementExponent : ∀ i j → j ≤ suc n →
    4 * (i * (suc n ∸ j)) + 4 * (i * j) ≡ i * D.fullOrder
  complementExponent i j le =
    trans (sym (*-distribˡ-+ 4 (i * (suc n ∸ j)) (i * j)))
      (trans (cong (4 *_) (sym (*-distribˡ-+ i (suc n ∸ j) j)))
        (trans (cong (λ t → 4 * (i * t)) (m∸n+n≡m le))
          (trans (sym (*-assoc 4 i (suc n)))
            (trans (cong (_* suc n) (*-comm 4 i))
              (trans (*-assoc i 4 (suc n))
                (cong (i *_) (sym D.fullOrderExact)))))))

  inverseUnique : ∀ a b c → a *R c ≡ one → b *R c ≡ one → a ≡ b
  inverseUnique a b c ha hb = trans (sym (D.mulRight a))
    (trans (cong (a *R_) (sym hb))
      (trans (sym (D.mulAssoc a b c))
        (trans (cong (_*R c) (D.mulComm a b))
          (trans (D.mulAssoc b a c)
            (trans (cong (b *R_) ha) (D.mulRight b))))))

  phaseConjugate : ∀ i j → j ≤ suc n → star (phase i j) ≡ phase i (suc n ∸ j)
  phaseConjugate i j le = inverseUnique _ _ (phase i j) (phaseUnit i j)
    (trans (sym (D.ext (D.O.rootPowerAdd (4 * (i * (suc n ∸ j))) (4 * (i * j)))))
      (trans (cong P.rootPowerR (complementExponent i j le)) (D.rootMultiple i)))

  phaseStep : ∀ k a d → phase k (a + d) ≡ phase k a *R phase k d
  phaseStep k a d = trans (cong (λ t → P.rootPowerR (4 * t)) (*-distribˡ-+ k a d))
    (trans (cong P.rootPowerR (*-distribˡ-+ 4 (k * a) (k * d)))
      (D.ext (D.O.rootPowerAdd (4 * (k * a)) (4 * (k * d)))))

  phaseStride : ∀ k d → phase k (suc d) ≡ P.rootPowerR (k * suc (fourIndex d))
  phaseStride k d = cong P.rootPowerR
    (trans (sym (*-assoc 4 k (suc d)))
      (trans (cong (_* suc d) (*-comm 4 k))
        (trans (*-assoc k 4 (suc d))
          (cong (k *_) (*-suc 4 d)))))

  strideSum : ∀ d → suc d ≤ n →
    K.sum K.indices (λ k → phase (Fin.toℕ k) (suc d)) ≡ z
  strideSum d le = trans (K.sumCong K.indices _ _ (λ k → phaseStride (Fin.toℕ k) d))
    (D.characterZero d le)

  starSum : ∀ {I : Set} (xs : List I) f →
    star (K.sum xs f) ≡ K.sum xs (λ j → star (f j))
  starSum [] f = S.starZero
  starSum (j ∷ js) f = trans (S.starAdd (f j) (K.sum js f))
    (cong (star (f j) +R_) (starSum js f))

  pairTerm : Nat → Nat → Nat → C.Reduced
  pairTerm i j k = star (phase k i) *R phase k j

  pairSum : Nat → Nat → C.Reduced
  pairSum i j = K.sum K.indices (λ k → pairTerm i j (Fin.toℕ k))

  pairSame : ∀ i → pairSum i i ≡ K.sum K.indices (λ _ → one)
  pairSame i = K.sumCong K.indices _ _ (λ k → phaseUnit (Fin.toℕ k) i)

  pairForward : ∀ a d → suc d ≤ n → pairSum a (a + suc d) ≡ z
  pairForward a d le = trans (K.sumCong K.indices _ _ term) (strideSum d le)
    where
      term : ∀ k → pairTerm a (a + suc d) (Fin.toℕ k) ≡ phase (Fin.toℕ k) (suc d)
      term k = trans (cong (star (phase (Fin.toℕ k) a) *R_) (phaseStep (Fin.toℕ k) a (suc d)))
        (trans (sym (D.mulAssoc (star (phase (Fin.toℕ k) a)) (phase (Fin.toℕ k) a)
          (phase (Fin.toℕ k) (suc d))))
          (trans (cong (_*R phase (Fin.toℕ k) (suc d)) (phaseUnit (Fin.toℕ k) a))
            (D.mulLeft _)))

  pairBackward : ∀ a d → suc d ≤ n → pairSum (a + suc d) a ≡ z
  pairBackward a d le =
    trans (K.sumCong K.indices _ _ term)
      (trans (sym (starSum K.indices (λ k → phase (Fin.toℕ k) (suc d))))
        (trans (cong star (strideSum d le)) S.starZero))
    where
      term : ∀ k → pairTerm (a + suc d) a (Fin.toℕ k) ≡ star (phase (Fin.toℕ k) (suc d))
      term k = trans (cong (λ t → star t *R phase (Fin.toℕ k) a) (phaseStep (Fin.toℕ k) a (suc d)))
        (trans (cong (_*R phase (Fin.toℕ k) a) (S.starMul (phase (Fin.toℕ k) a) (phase (Fin.toℕ k) (suc d))))
          (trans (mulSwap (star (phase (Fin.toℕ k) a)) (star (phase (Fin.toℕ k) (suc d))) (phase (Fin.toℕ k) a))
            (trans (cong (_*R star (phase (Fin.toℕ k) (suc d))) (phaseUnit (Fin.toℕ k) a))
              (D.mulLeft _))))

  pairApart : ∀ i j → i ≤ n → j ≤ n → ¬ (i ≡ j) → pairSum i j ≡ z
  pairApart i j li lj ne with i <? j
  ... | yes lt with j ∸ i in eq
  ...   | zero = ⊥-elim (<⇒≱ lt (m∸n≡0⇒m≤n eq))
  ...   | suc d = subst (λ b → pairSum i b ≡ z) (differenceAdd i j d lt eq)
      (pairForward i d (≤-trans (subst (_≤ j) eq (m∸n≤m j i)) lj))
  pairApart i j li lj ne | no ni with j <? i
  ... | yes lt with i ∸ j in eq
  ...   | zero = ⊥-elim (<⇒≱ lt (m∸n≡0⇒m≤n eq))
  ...   | suc d = subst (λ a → pairSum a j ≡ z) (differenceAdd j i d lt eq)
      (pairBackward j d (≤-trans (subst (_≤ i) eq (m∸n≤m i j)) li))
  pairApart i j li lj ne | no ni | no nj = ⊥-elim (ne (≤-antisym (≮⇒≥ nj) (≮⇒≥ ni)))

  leftRaw : ∀ i j k → D.Characters.leftPair i j k ≡ pairTerm (Fin.toℕ i) (Fin.toℕ j) (Fin.toℕ k)
  leftRaw i j k = cong (_*R phase (Fin.toℕ k) (Fin.toℕ j))
    (trans (sym (phaseConjugate (Fin.toℕ i) (Fin.toℕ k) (<⇒≤ (FinP.toℕ<n k))))
      (cong star (phaseSym (Fin.toℕ i) (Fin.toℕ k))))

  rightRaw : ∀ i j k → D.Characters.rightPair i j k ≡ pairTerm (Fin.toℕ j) (Fin.toℕ i) (Fin.toℕ k)
  rightRaw i j k = trans (cong₂ _*R_ (phaseSym (Fin.toℕ i) (Fin.toℕ k))
    (sym (phaseConjugate (Fin.toℕ k) (Fin.toℕ j) (<⇒≤ (FinP.toℕ<n j)))))
      (D.mulComm _ _)

  finBound : ∀ (i : Fin.Fin (suc n)) → Fin.toℕ i ≤ n
  finBound i = predLe (FinP.toℕ<n i)

  sumOnes : ∀ k → D.Characters.prefix k (λ _ → one) ≡ scalar (natQ k)
  sumOnes zero = sym scalarZero
  sumOnes (suc k) = trans (D.Characters.front k (λ _ → one))
    (trans (cong (one +R_) (sumOnes k))
      (trans (D.addComm one (scalar (natQ k))) (sym (scalarAdd (natQ k) 1ℚ))))

  -- The folded Gauss magnitude is a finite cyclic autocorrelation
  -- theorem on the actual carrier, independent of its analytic sign.
  module FoldedMagnitude where
    L : Nat
    L = 2 * suc n

    M₀ : Nat
    M₀ = D.fullOrder

    halfIndex : Nat
    halfIndex = n + 1 * suc n

    twice : 2 * L ≡ M₀
    twice = trans (sym (*-assoc 2 2 (suc n))) (sym D.fullOrderExact)

    rootPeriod : ∀ a b → P.rootPowerR (a + b * M₀) ≡ P.rootPowerR a
    rootPeriod a b = trans (D.ext (D.O.rootPowerAdd a (b * M₀)))
      (trans (cong (P.rootPowerR a *R_) (D.rootMultiple b)) (D.mulRight _))

    rootModulo : ∀ a → P.rootPowerR a ≡ P.rootPowerR (DM._%_ a M₀ {{nonZero}})
    rootModulo a = trans (cong P.rootPowerR (DM.m≡m%n+[m/n]*n a M₀))
      (rootPeriod (DM._%_ a M₀ {{nonZero}}) (DM._/_ a M₀ {{nonZero}}))

    prefix : Nat → (Nat → C.Reduced) → C.Reduced
    prefix = D.Characters.prefix

    prefixCong : ∀ m f g → (∀ k → f k ≡ g k) → prefix m f ≡ prefix m g
    prefixCong m f g eq = K.sumCong (allFin m) _ _ (λ k → eq (Fin.toℕ k))

    shiftPrefix : ∀ f → (∀ a → f (a + L) ≡ f a) →
      ∀ b → prefix L (λ a → f (a + b)) ≡ prefix L f
    shiftPrefix f period zero = prefixCong L _ _ (λ a → cong f (+-identityʳ a))
    shiftPrefix f period (suc b) =
      trans (prefixCong L _ _ (λ a → cong f (+-suc a b)))
        (trans (D.Characters.slide L (λ a → f (a + b))
          (trans (cong f (+-comm L b)) (period b)))
          (shiftPrefix f period b))

    square : Nat → C.Reduced
    square a = P.rootPowerR (a * a)

    squarePeriod : ∀ a → square (a + L) ≡ square a
    squarePeriod a = trans (cong P.rootPowerR exponent) (rootPeriod (a * a) (a + suc n))
      where
        exponent : (a + L) * (a + L) ≡ a * a + (a + suc n) * M₀
        exponent = trans
          (natSolve 2 (λ a b → (a :+N conN 2 :*N b) :*N (a :+N conN 2 :*N b) :=N
            a :*N a :+N (a :+N b) :*N (conN 4 :*N b)) refl a (suc n))
          (cong (λ m → a * a + (a + suc n) * m) (sym D.fullOrderExact))

    squareUnit : ∀ a → star (square a) *R square a ≡ one
    squareUnit a = trans (cong (_*R square a) (starRootPower (a * a)))
      (reciprocalPower (a * a))

    -- No modular permutation table: translating a periodic prefix by
    -- b is exactly the original slide law. Then cancel the b-square.
    shiftedTerm : ∀ a b → star (square b) *R square (a + b) ≡
      square a *R P.rootPowerR (b * (2 * a))
    shiftedTerm a b = trans (cong (star (square b) *R_)
      (trans (cong P.rootPowerR exponent)
        (trans (D.ext (D.O.rootPowerAdd (b * b) (a * a + b * (2 * a))))
          (cong (square b *R_) (D.ext (D.O.rootPowerAdd (a * a) (b * (2 * a))))))))
      (trans (sym (D.mulAssoc (star (square b)) (square b)
        (square a *R P.rootPowerR (b * (2 * a)))))
        (trans (cong (_*R (square a *R P.rootPowerR (b * (2 * a)))) (squareUnit b))
          (D.mulLeft _)))
      where
        exponent : (a + b) * (a + b) ≡ b * b + (a * a + b * (2 * a))
        exponent = natSolve 2 (λ a b → (a :+N b) :*N (a :+N b) :=N
          b :*N b :+N (a :*N a :+N b :*N (conN 2 :*N a))) refl a b

    stride : Nat → Nat
    stride d = suc (1 + 2 * d)

    strideExact : ∀ d → stride d ≡ 2 * suc d
    strideExact d = sym (*-suc 2 d)

    strideBound : ∀ d → suc d < L → stride d ≤ fourIndex n
    strideBound d lt = predLe (≤-trans (s≤s (n≤1+n (stride d))) twiceBound)
      where
        shape : 2 * suc (suc d) ≡ suc (suc (stride d))
        shape = trans (*-suc 2 (suc d)) (cong (2 +_) (sym (strideExact d)))

        twiceBound : suc (suc (stride d)) ≤ M₀
        twiceBound = subst (_≤ M₀) shape
          (subst (2 * suc (suc d) ≤_) twice (*-monoʳ-≤ 2 lt))

    strideCloses : ∀ d → D.Characters.power (P.rootPowerR (stride d)) L ≡ one
    strideCloses d = trans (D.powerStride (stride d) L)
      (trans (cong P.rootPowerR exponent) (D.rootMultiple (suc d)))
      where
        exponent : L * stride d ≡ suc d * M₀
        exponent = trans (cong (L *_) (strideExact d))
          (trans (natSolve 2 (λ a b → a :*N (conN 2 :*N b) :=N
            b :*N (conN 2 :*N a)) refl L (suc d))
            (cong (suc d *_) twice))

    nonzeroStride : ∀ d → suc d < L →
      prefix L (λ b → P.rootPowerR (b * (2 * suc d))) ≡ z
    nonzeroStride d lt with D.O.differenceInverse (1 + 2 * d) (strideBound d lt)
    ... | w , h = trans (prefixCong L _ _ (λ b →
      trans (cong P.rootPowerR (cong (b *_) (sym (strideExact d))))
        (sym (D.powerStride (stride d) b))))
      (D.Characters.cycleZero L (P.rootPowerR (stride d)) w (strideCloses d) (D.ext h))

    inner : Nat → C.Reduced
    inner a = square a *R prefix L (λ b → P.rootPowerR (b * (2 * a)))

    innerZero : ∀ d → suc d < L → inner (suc d) ≡ z
    innerZero d lt = trans (cong (square (suc d) *R_) (nonzeroStride d lt)) (D.zeroRight _)

    innerOrigin : inner zero ≡ scalar (natQ L)
    innerOrigin = trans (D.mulLeft _)
      (trans (prefixCong L _ _ (λ b → cong P.rootPowerR (*-zeroʳ b))) (sumOnes L))

    collapse : prefix L inner ≡ scalar (natQ L)
    collapse = trans (D.Characters.front halfIndex inner)
      (trans (cong₂ _+R_ innerOrigin tailZero) (D.addRight _))
      where
        tailZero : prefix halfIndex (λ a → inner (suc a)) ≡ z
        tailZero = trans (K.sumCong (allFin halfIndex) _ _
          (λ k → innerZero (Fin.toℕ k) (s≤s (FinP.toℕ<n k))))
          (B.sumAllZero (M.ops D.authority) D.laws (allFin halfIndex))

    H : C.Reduced
    H = prefix L square

    -- |H|^2 = 2N. This uses only the uniform primitive difference
    -- witnesses, square periodicity, Fubini and cyclic cancellation.
    halfMagnitude : star H *R H ≡ scalar (natQ L)
    halfMagnitude = trans (cong (_*R H) (starSum (allFin L) (λ k → square (Fin.toℕ k))))
      (trans (B.sumAllDoubleProduct (M.ops D.authority) D.laws (allFin L) (allFin L)
        (λ b → star (square (Fin.toℕ b))) (λ a → square (Fin.toℕ a)))
        (trans (K.sumCong (allFin L) _ _ translate)
          (trans (B.sumAllSwap (M.ops D.authority) D.laws (allFin L) (allFin L)
            (λ b a → square (Fin.toℕ a) *R P.rootPowerR (Fin.toℕ b * (2 * Fin.toℕ a))))
            (trans (K.sumCong (allFin L) _ _ (λ a →
              B.sumAllScaleLeft (M.ops D.authority) D.laws (square (Fin.toℕ a))
                (allFin L) (λ b → P.rootPowerR (Fin.toℕ b * (2 * Fin.toℕ a))))) collapse))))
      where
        translate : ∀ b → prefix L (λ a → star (square (Fin.toℕ b)) *R square a) ≡
          prefix L (λ a → square a *R P.rootPowerR (Fin.toℕ b * (2 * a)))
        translate b = trans (sym (shiftPrefix
          (λ a → star (square (Fin.toℕ b)) *R square a)
          (λ a → cong (star (square (Fin.toℕ b)) *R_) (squarePeriod a)) (Fin.toℕ b)))
          (prefixCong L _ _ (λ a → shiftedTerm a (Fin.toℕ b)))

    -- The literal original Gauss polynomial uses a modular square
    -- exponent. Root periodicity identifies it with the very same H.
    foldedReduce : ∀ a → C.reduce (gaussFolded M₀ a) ≡ prefix a square
    foldedReduce zero = refl
    foldedReduce (suc a) = trans (reduceAdd (gaussFolded M₀ a)
      (rawPower (DM._%_ (a * a) M₀ {{nonZero}})))
      (trans (cong₂ _+R_ (foldedReduce a)
        (trans (reducedPower (DM._%_ (a * a) M₀ {{nonZero}})) (sym (rootModulo (a * a)))))
        (sym (D.Characters.end a square)))

    actualHalfMagnitude : star (C.reduce (gaussFolded M₀ L)) *R
      C.reduce (gaussFolded M₀ L) ≡ scalar (natQ L)
    actualHalfMagnitude = trans (cong₂ _*R_ (cong star (foldedReduce L)) (foldedReduce L)) halfMagnitude

    -- Transport the magnitude through the actual (1-X^N)/(2N)
    -- normalization, rather than normalizing an independent Gauss sum.
    iRoot : C.Reduced
    iRoot = P.rootPowerR (suc n)

    halfRoot : C.Reduced
    halfRoot = P.rootPowerR L

    iSquare : iRoot *R iRoot ≡ halfRoot
    iSquare = trans (sym (D.ext (D.O.rootPowerAdd (suc n) (suc n))))
      (cong P.rootPowerR (cong (suc n +_) (sym (*-identityˡ (suc n)))))

    halfCloses : halfRoot *R halfRoot ≡ one
    halfCloses = trans (sym (D.ext (D.O.rootPowerAdd L L)))
      (trans (cong P.rootPowerR (trans (cong (L +_) (sym (*-identityˡ L))) twice))
        (D.ext D.O.rootCycle))

    halfBound : L ≤ fourIndex n
    halfBound = predLe (subst (suc L ≤_) twice
      (subst (_≤ 2 * L) (trans (+-suc L zero) (cong suc (+-identityʳ L)))
        (subst (L + 1 ≤_) (sym twiceSum) (+-monoʳ-≤ L (s≤s z≤n)))))
      where
        twiceSum : 2 * L ≡ L + L
        twiceSum = cong (L +_) (*-identityˡ L)

    halfInverse : Σ C.Reduced (λ w → w *R halfRoot ≡ w +R one)
    halfInverse with D.O.differenceInverse halfIndex halfBound
    ... | w , h = w , D.ext h

    halfPlusOne : halfRoot +R one ≡ z
    halfPlusOne with halfInverse
    ... | w , h = D.Characters.fixedZero halfRoot w (halfRoot +R one) h
      (trans (D.distribL halfRoot halfRoot one)
        (trans (cong₂ _+R_ halfCloses (D.mulRight halfRoot))
          (D.addComm one halfRoot)))

    iUnit : star iRoot *R iRoot ≡ one
    iUnit = trans (cong (_*R iRoot) (starRootPower (suc n))) (reciprocalPower (suc n))

    iRegular : Regular iRoot
    iRegular x h = trans (sym (D.mulLeft x))
      (trans (cong (_*R x) (sym iUnit))
        (trans (D.mulAssoc (star iRoot) iRoot x)
          (trans (cong (star iRoot *R_) h) (D.zeroRight _))))

    iStarPlus : star iRoot +R iRoot ≡ z
    iStarPlus = iRegular (star iRoot +R iRoot)
      (trans (D.mulComm iRoot (star iRoot +R iRoot))
        (trans (D.distribR (star iRoot) iRoot iRoot)
          (trans (cong₂ _+R_ iUnit iSquare)
            (trans (D.addComm one halfRoot) halfPlusOne))))

    starScalar : ∀ a → star (scalar a) ≡ scalar a
    starScalar a = trans (sym (S.starReduce (a ∷ [])))
      (trans (cong (_+R z) (D.mulRight (scalar a))) (D.addRight (scalar a)))

    factorRaw : Poly
    factorRaw = add (1ℚ ∷ []) (neg (rawPower (suc n)))

    factor : C.Reduced
    factor = C.reduce factorRaw

    factorPlus : factor +R iRoot ≡ one
    factorPlus = trans (cong (factor +R_) (sym (reducedPower (suc n))))
      (trans (sym (reduceAdd factorRaw (rawPower (suc n))))
        (reducedEval (add factorRaw (rawPower (suc n))) (1ℚ ∷ []) identity))
      where
        identity : ∀ x → eval x (add factorRaw (rawPower (suc n))) ≡ eval x (1ℚ ∷ [])
        identity x rewrite evalAdd x factorRaw (rawPower (suc n)) |
          evalAdd x (1ℚ ∷ []) (neg (rawPower (suc n))) |
          evalScale x (negR 1ℚ) (rawPower (suc n)) =
          solve 2 (λ a b → a :+ con (negR 1ℚ) :* b :+ b := a)
            refl (eval x (1ℚ ∷ [])) (eval x (rawPower (suc n)))

    starFactorPlus : star factor +R star iRoot ≡ one
    starFactorPlus = trans (sym (S.starAdd factor iRoot))
      (trans (cong star factorPlus) (starScalar 1ℚ))

    starFactor : star factor ≡ one +R iRoot
    starFactor = D.cancel (star iRoot) _ _
      (trans (D.addComm (star iRoot) (star factor))
        (trans starFactorPlus (sym other)))
      where
        other : star iRoot +R (one +R iRoot) ≡ one
        other = trans (sym (D.addAssoc (star iRoot) one iRoot))
          (trans (cong (_+R iRoot) (D.addComm (star iRoot) one))
            (trans (D.addAssoc one (star iRoot) iRoot)
              (trans (cong (one +R_) iStarPlus) (D.addRight one))))

    iFactor : iRoot *R factor ≡ iRoot +R one
    iFactor = D.cancel halfRoot _ _ (trans first (sym second))
      where
        first : halfRoot +R (iRoot *R factor) ≡ iRoot
        first = trans (cong (_+R (iRoot *R factor)) (sym iSquare))
          (trans (D.addComm (iRoot *R iRoot) (iRoot *R factor))
            (trans (sym (D.distribL iRoot factor iRoot))
              (trans (cong (iRoot *R_) factorPlus) (D.mulRight iRoot))))

        second : halfRoot +R (iRoot +R one) ≡ iRoot
        second = trans (sym (D.addAssoc halfRoot iRoot one))
          (trans (cong (_+R one) (D.addComm halfRoot iRoot))
            (trans (D.addAssoc iRoot halfRoot one)
              (trans (cong (iRoot +R_) halfPlusOne) (D.addRight iRoot))))

    twoQ : ℚ
    twoQ = 1ℚ ⊕ 1ℚ

    factorNorm : star factor *R factor ≡ scalar twoQ
    factorNorm = trans (cong (_*R factor) starFactor)
      (trans (D.distribR one iRoot factor)
        (trans (cong₂ _+R_ (D.mulLeft factor) iFactor)
          (trans (sym (D.addAssoc factor iRoot one))
            (trans (cong (_+R one) factorPlus) (sym (scalarAdd 1ℚ 1ℚ))))))

    reduceScale : ∀ a p → C.reduce (scale a p) ≡ scalar a *R C.reduce p
    reduceScale a p = trans (reducedEval (scale a p) (mul (a ∷ []) p) identity)
      (reduceMul (a ∷ []) p)
      where
        identity : ∀ x → eval x (scale a p) ≡ eval x (mul (a ∷ []) p)
        identity x = trans (evalScale x a p)
          (trans (cong (_⊗ eval x p) (sym (constantEval x a)))
            (sym (evalMul x (a ∷ []) p)))

    alphaParts : E.alphaR ≡ scalar E.inverseDenominator *R (factor *R H)
    alphaParts = trans (reduceScale E.inverseDenominator (C.coefficients E.foldedR))
      (cong (scalar E.inverseDenominator *R_)
        (trans (D.ext (C.reduceFixed E.foldedR))
          (trans (reduceMul factorRaw (gaussFolded M₀ L))
            (cong (factor *R_) (foldedReduce L)))))

    natQAdd : ∀ a b → natQ (a + b) ≡ natQ a ⊕ natQ b
    natQAdd zero b = sym (RP.+-identityˡ (natQ b))
    natQAdd (suc a) b = trans (cong (_⊕ 1ℚ) (natQAdd a b))
      (solve 2 (λ a b → (a :+ b) :+ con 1ℚ := (a :+ con 1ℚ) :+ b)
        refl (natQ a) (natQ b))

    doubleQ : twoQ ⊗ natQ (suc n) ≡ E.denominator
    doubleQ = trans (solve 1 (λ x → (con 1ℚ :+ con 1ℚ) :* x := x :+ x)
      refl (natQ (suc n)))
      (trans (sym (natQAdd (suc n) (suc n)))
        (cong natQ (cong (suc n +_) (sym (*-identityˡ (suc n))))))

    magnitudeRat : ℚ
    magnitudeRat = (E.inverseDenominator ⊗ E.inverseDenominator) ⊗ (twoQ ⊗ E.denominator)

    magnitudeRatExact : magnitudeRat ⊗ natQ (suc n) ≡ 1ℚ
    magnitudeRatExact = trans
      (solve 4 (λ v t d x → (v :* v) :* (t :* d) :* x :=
        (v :* d) :* (v :* (t :* x))) refl E.inverseDenominator twoQ
        E.denominator (natQ (suc n)))
      (trans (cong (λ a → (E.inverseDenominator ⊗ E.denominator) ⊗
          (E.inverseDenominator ⊗ a)) doubleQ)
        (trans (cong₂ _⊗_ inv inv) (RP.*-identityˡ 1ℚ)))
      where
        inv = RP.*-inverseˡ E.denominator {{Rat.≢-nonZero E.denominatorNonzero}}

    alphaNormScalar : star E.alphaR *R E.alphaR ≡ scalar magnitudeRat
    alphaNormScalar = trans (cong₂ _*R_ (cong star alphaParts) alphaParts)
      (trans (cong (_*R (scalar E.inverseDenominator *R (factor *R H)))
        (trans (S.starMul (scalar E.inverseDenominator) (factor *R H))
          (cong₂ _*R_ (starScalar E.inverseDenominator) (S.starMul factor H))))
        (trans (B.productShuffle4 (M.ops D.authority) D.laws
          (scalar E.inverseDenominator) (star factor *R star H)
          (scalar E.inverseDenominator) (factor *R H))
          (trans (cong (λ a → a *R ((star factor *R star H) *R (factor *R H)))
            (sym (scalarMul E.inverseDenominator E.inverseDenominator)))
            (trans (cong (scalar (E.inverseDenominator ⊗ E.inverseDenominator) *R_)
              (trans (B.productShuffle4 (M.ops D.authority) D.laws
                (star factor) (star H) factor H)
                (trans (cong₂ _*R_ factorNorm halfMagnitude)
                  (sym (scalarMul twoQ E.denominator)))))
              (sym (scalarMul (E.inverseDenominator ⊗ E.inverseDenominator)
                (twoQ ⊗ E.denominator)))))))

    -- All-order magnitude on the actual normalization. Reality is
    -- now the sole remaining scalar equality, plus nontriviality.
    alphaNorm : star E.alphaR *R E.alphaR ≡ D.beta
    alphaNorm = inverseUnique _ _ (scalar (natQ (suc n)))
      (trans (cong (_*R scalar (natQ (suc n))) alphaNormScalar)
        (trans (sym (scalarMul magnitudeRat (natQ (suc n)))) (cong scalar magnitudeRatExact)))
      (trans (sym (scalarMul _ (natQ (suc n))))
        (cong scalar (RP.*-inverseˡ (natQ (suc n)) {{Rat.≢-nonZero D.nNonzero}})))

    alphaSquareOfReal : star E.alphaR ≡ E.alphaR →
      E.alphaR *R E.alphaR ≡ D.beta
    alphaSquareOfReal real = trans (cong (_*R E.alphaR) (sym real)) alphaNorm

    -- Full-to-folded phase transport, before any analytic sign choice.
    -- Reuse the actual prefix fold and square periodicity, rather
    -- than introducing a second Gauss carrier.
    prefixPlus : ∀ a b f → prefix (a + b) f ≡
      prefix a f +R prefix b (λ k → f (a + k))
    prefixPlus a zero f = trans
      (cong (λ k → prefix k f) (+-identityʳ a))
      (sym (D.addRight (prefix a f)))
    prefixPlus a (suc b) f = trans
      (cong (λ k → prefix k f) (+-suc a b))
      (trans (D.Characters.end (a + b) f)
        (trans (cong (_+R f (a + b)) (prefixPlus a b f))
          (trans (D.addAssoc (prefix a f) (prefix b (λ k → f (a + k))) (f (a + b)))
            (cong (prefix a f +R_) (sym (D.Characters.end b (λ k → f (a + k))))))))

    -- Split the literal prefix into parity fibres.  No cardinality
    -- or floating point approximation is used in the quadratic sum.
    addShuffle : ∀ a b c d → (a +R b) +R (c +R d) ≡
      (a +R c) +R (b +R d)
    addShuffle a b c d = trans (D.addAssoc a b (c +R d))
      (trans (cong (a +R_) (sym (D.addAssoc b c d)))
        (trans (cong (λ x → a +R (x +R d)) (D.addComm b c))
          (trans (cong (a +R_) (D.addAssoc c b d))
            (sym (D.addAssoc a c (b +R d))))))

    parityPrefix : ∀ m f → prefix (2 * m) f ≡
      prefix m (λ k → f (2 * k)) +R
      prefix m (λ k → f (suc (2 * k)))
    parityPrefix zero f = sym (D.addRight z)
    parityPrefix (suc m) f =
      trans (cong (λ k → prefix k f) (*-suc 2 m))
        (trans (D.Characters.end (suc (2 * m)) f)
          (trans (cong (_+R f (suc (2 * m))) (D.Characters.end (2 * m) f))
            (trans (D.addAssoc (prefix (2 * m) f) (f (2 * m)) (f (suc (2 * m))))
              (trans (cong (_+R (f (2 * m) +R f (suc (2 * m)))) (parityPrefix m f))
                (trans (addShuffle _ _ _ _)
                  (cong₂ _+R_
                    (sym (D.Characters.end m (λ k → f (2 * k))))
                    (sym (D.Characters.end m (λ k → f (suc (2 * k)))))))))))

    scalePrefix : ∀ m r f →
      r *R prefix m f ≡ prefix m (λ k → r *R f k)
    scalePrefix m r f =
      sym (B.sumAllScaleLeft (M.ops D.authority) D.laws r (allFin m)
        (λ k → f (Fin.toℕ k)))

    shiftAnyPrefix : ∀ m f → (∀ a → f (a + m) ≡ f a) →
      ∀ b → prefix m (λ a → f (a + b)) ≡ prefix m f
    shiftAnyPrefix m f period zero =
      prefixCong m _ _ (λ a → cong f (+-identityʳ a))
    shiftAnyPrefix m f period (suc b) =
      trans (prefixCong m _ _ (λ a → cong f (+-suc a b)))
        (trans (D.Characters.slide m (λ a → f (a + b))
          (trans (cong f (+-comm m b)) (period b)))
          (shiftAnyPrefix m f period b))

    rootProduct : ∀ a b →
      P.rootPowerR (a + b) ≡ P.rootPowerR a *R P.rootPowerR b
    rootProduct a b = D.ext (D.O.rootPowerAdd a b)

    -- Reflection through a prescribed phase, using the original
    -- reciprocal involution and unit, not a new complex carrier.
    rootReflection : ∀ a b →
      P.rootPowerR (a + b) *R star (P.rootPowerR a) ≡ P.rootPowerR b
    rootReflection a b =
      trans (cong (_*R star (P.rootPowerR a)) (rootProduct a b))
        (trans (cong (_*R star (P.rootPowerR a))
          (D.mulComm (P.rootPowerR a) (P.rootPowerR b)))
          (trans (D.mulAssoc (P.rootPowerR b) (P.rootPowerR a) (star (P.rootPowerR a)))
            (trans (cong (P.rootPowerR b *R_)
              (trans (D.mulComm (P.rootPowerR a) (star (P.rootPowerR a)))
                (trans (cong (_*R P.rootPowerR a) (starRootPower a)) (reciprocalPower a))))
              (D.mulRight _))))

    -- Generic local conductor in the original parent: root^(h*c*x²).
    localGauss : Nat → Nat → Nat → C.Reduced
    localGauss m h c = prefix m (λ x → P.rootPowerR (h * c * (x * x)))

    -- Two-step dyadic recurrence, uniformly for every 16*d conductor.
    -- h is the exact parent-to-local stride, c is odd. The proof
    -- keeps the full original local sum and uses parity fibres.
    dyadicRecurrence : ∀ d h t → M₀ ≡ (16 * d) * h →
      localGauss (16 * d) h (suc (2 * t)) ≡
      localGauss (4 * d) (4 * h) (suc (2 * t)) +R
      localGauss (4 * d) (4 * h) (suc (2 * t))
    dyadicRecurrence d h t order =
      trans (cong (λ m → localGauss m h c) (*-assoc 2 8 d))
        (trans (parityPrefix (8 * d) term)
          (trans (cong₂ _+R_ evenSum oddSumZero)
            (D.addRight _)))
      where
        c = suc (2 * t)
        term : Nat → C.Reduced
        term x = P.rootPowerR (h * c * (x * x))
        ev : Nat → C.Reduced
        ev k = term (2 * k)
        od : Nat → C.Reduced
        od k = term (suc (2 * k))

        evenTerm : ∀ k → ev k ≡ P.rootPowerR ((4 * h) * c * (k * k))
        evenTerm k = cong P.rootPowerR
          (natSolve 3 (λ h c k → h :*N c :*N ((conN 2 :*N k) :*N (conN 2 :*N k)) :=N
            conN 4 :*N h :*N c :*N (k :*N k)) refl h c k)

        evenPeriod : ∀ k → ev (4 * d + k) ≡ ev k
        evenPeriod k = trans (cong P.rootPowerR ex)
          (rootPeriod (h * c * ((2 * k) * (2 * k))) (c * (2 * k + 4 * d)))
          where
            ex : h * c * ((2 * (4 * d + k)) * (2 * (4 * d + k))) ≡
              h * c * ((2 * k) * (2 * k)) + (c * (2 * k + 4 * d)) * M₀
            ex = trans
              (natSolve 4 (λ d h c k →
                h :*N c :*N ((conN 2 :*N (conN 4 :*N d :+N k)) :*N
                              (conN 2 :*N (conN 4 :*N d :+N k))) :=N
                h :*N c :*N ((conN 2 :*N k) :*N (conN 2 :*N k)) :+N
                (c :*N (conN 2 :*N k :+N conN 4 :*N d)) :*N
                  ((conN 16 :*N d) :*N h)) refl d h c k)
              (cong (λ m → h * c * ((2 * k) * (2 * k)) + (c * (2 * k + 4 * d)) * m)
                (sym order))

        evenSum : prefix (8 * d) ev ≡
          localGauss (4 * d) (4 * h) c +R localGauss (4 * d) (4 * h) c
        evenSum = trans (cong (λ m → prefix m ev)
          (natSolve 1 (λ d → conN 8 :*N d :=N conN 4 :*N d :+N conN 4 :*N d) refl d))
          (trans (prefixPlus (4 * d) (4 * d) ev)
            (cong₂ _+R_
              (prefixCong (4 * d) _ _ evenTerm)
              (prefixCong (4 * d) _ _ (λ k → trans (evenPeriod k) (evenTerm k)))))

        halfOrder : L ≡ (8 * d) * h
        halfOrder = *-cancelˡ-≡ L ((8 * d) * h) 2
          (trans twice (trans order (trans (cong (_* h) (*-assoc 2 8 d)) (*-assoc 2 (8 * d) h))))
        -- root exponent shift by 8*d in the parity coordinate is a
        -- whole parent period. Shift by 2*d is a half-turn.
        oddPeriod : ∀ k → od (k + 8 * d) ≡ od k
        oddPeriod k = trans (cong P.rootPowerR ex)
          (rootPeriod (h * c * (suc (2 * k) * suc (2 * k)))
            (c * (2 * suc (2 * k) + 16 * d)))
          where
            ex : h * c * (suc (2 * (k + 8 * d)) * suc (2 * (k + 8 * d))) ≡
              h * c * (suc (2 * k) * suc (2 * k)) +
              (c * (2 * suc (2 * k) + 16 * d)) * M₀
            ex = trans
              (natSolve 4 (λ d h c k →
                h :*N c :*N ((conN 1 :+N conN 2 :*N (k :+N conN 8 :*N d)) :*N
                             (conN 1 :+N conN 2 :*N (k :+N conN 8 :*N d))) :=N
                h :*N c :*N ((conN 1 :+N conN 2 :*N k) :*N (conN 1 :+N conN 2 :*N k)) :+N
                (c :*N (conN 2 :*N (conN 1 :+N conN 2 :*N k) :+N conN 16 :*N d)) :*N
                  ((conN 16 :*N d) :*N h)) refl d h c k)
              (cong (λ m → h * c * (suc (2 * k) * suc (2 * k)) +
                (c * (2 * suc (2 * k) + 16 * d)) * m) (sym order))

        oddHalfTurn : ∀ k → od (k + 2 * d) ≡ halfRoot *R od k
        oddHalfTurn k = trans (cong P.rootPowerR ex)
          (trans (rootPeriod (L + h * c * (suc (2 * k) * suc (2 * k)))
            (t + c * (k + d)))
            (rootProduct L (h * c * (suc (2 * k) * suc (2 * k)))))
          where
            ex : h * c * (suc (2 * (k + 2 * d)) * suc (2 * (k + 2 * d))) ≡
              L + h * c * (suc (2 * k) * suc (2 * k)) + (t + c * (k + d)) * M₀
            ex = trans
              (natSolve 4 (λ d h t k →
                h :*N (conN 1 :+N conN 2 :*N t) :*N
                  ((conN 1 :+N conN 2 :*N (k :+N conN 2 :*N d)) :*N
                   (conN 1 :+N conN 2 :*N (k :+N conN 2 :*N d))) :=N
                (conN 8 :*N d :*N h) :+N
                h :*N (conN 1 :+N conN 2 :*N t) :*N
                  ((conN 1 :+N conN 2 :*N k) :*N (conN 1 :+N conN 2 :*N k)) :+N
                (t :+N (conN 1 :+N conN 2 :*N t) :*N (k :+N d)) :*N
                  ((conN 16 :*N d) :*N h)) refl d h t k)
              (cong₂ (λ l m → l + h * c * (suc (2 * k) * suc (2 * k)) +
                (t + c * (k + d)) * m) (sym halfOrder) (sym order))

        fixed : halfRoot *R prefix (8 * d) od ≡ prefix (8 * d) od
        fixed = trans (scalePrefix (8 * d) halfRoot od)
          (trans (prefixCong (8 * d) _ _ (λ k → sym (oddHalfTurn k)))
            (shiftAnyPrefix (8 * d) od oddPeriod (2 * d)))

        oddSumZero : prefix (8 * d) od ≡ z
        oddSumZero with halfInverse
        ... | w , inv = D.Characters.fixedZero halfRoot w (prefix (8 * d) od) inv fixed

    -- Small bases are literal coefficient sums, not numerical tests.
    prefixTwo : ∀ f → prefix 2 f ≡ f 0 +R f 1
    prefixTwo f = cong (f 0 +R_) (D.addRight (f 1))

    prefixFour : ∀ f → prefix 4 f ≡
      (f 0 +R f 1) +R (f 2 +R f 3)
    prefixFour f = trans (prefixPlus 2 2 f)
      (cong₂ _+R_ (prefixTwo f) (prefixTwo (λ k → f (2 + k))))

    phaseAdd : ∀ r a b → r *R star a ≡ a → r *R star b ≡ b →
      r *R star (a +R b) ≡ a +R b
    phaseAdd r a b pa pb =
      trans (cong (r *R_) (S.starAdd a b))
        (trans (D.distribL r (star a) (star b)) (cong₂ _+R_ pa pb))

    -- A local square residue identity lifts directly to the parent.
    localSquareResidue : ∀ m h c x y k → M₀ ≡ m * h →
      x * x ≡ y + k * m →
      P.rootPowerR (h * c * (x * x)) ≡ P.rootPowerR (h * c * y)
    localSquareResidue m h c x y k order eq =
      trans (cong P.rootPowerR
        (trans (cong (h * c *_) eq)
          (trans (natSolve 5 (λ h c y k m →
            h :*N c :*N (y :+N k :*N m) :=N
            h :*N c :*N y :+N (c :*N k) :*N (m :*N h))
            refl h c y k m)
            (cong (λ p → h * c * y + (c * k) * p) (sym order)))))
        (rootPeriod (h * c * y) (c * k))

    dyadicBase4 : ∀ h c → M₀ ≡ 4 * h →
      localGauss 4 h c ≡
      (one +R P.rootPowerR (h * c)) +R (one +R P.rootPowerR (h * c))
    dyadicBase4 h c order =
      trans (prefixFour term) (cong₂ _+R_ (cong₂ _+R_ at0 at1)
        (cong₂ _+R_ at2 at3))
      where
        term : Nat → C.Reduced
        term x = P.rootPowerR (h * c * (x * x))
        at0 : term 0 ≡ one
        at0 = cong P.rootPowerR (*-zeroʳ (h * c))
        at1 : term 1 ≡ P.rootPowerR (h * c)
        at1 = cong P.rootPowerR (*-identityʳ (h * c))
        at2 : term 2 ≡ one
        at2 = trans (localSquareResidue 4 h c 2 0 1 order refl) at0
        at3 : term 3 ≡ P.rootPowerR (h * c)
        at3 = trans (localSquareResidue 4 h c 3 1 2 order refl) at1

    dyadicPhase4 : ∀ h c → M₀ ≡ 4 * h →
      P.rootPowerR (h * c) *R star (localGauss 4 h c) ≡ localGauss 4 h c
    dyadicPhase4 h c order =
      trans (cong (r *R_) (cong star base))
        (trans (phaseAdd r (one +R r) (one +R r) pairPhase pairPhase)
          (sym base))
      where
        r = P.rootPowerR (h * c)
        base = dyadicBase4 h c order
        pairPhase : r *R star (one +R r) ≡ one +R r
        pairPhase = trans (cong (r *R_) (S.starAdd one r))
          (trans (D.distribL r (star one) (star r))
            (trans (cong₂ _+R_ (rootReflection 0 (h * c))
              (trans (cong (_*R star r) (cong P.rootPowerR (sym (+-identityʳ (h * c)))))
                (rootReflection (h * c) 0)))
              (D.addComm r one)))

    dyadicBase8 : ∀ h t → M₀ ≡ 8 * h →
      localGauss 8 h (suc (2 * t)) ≡
      (P.rootPowerR (h * suc (2 * t)) +R P.rootPowerR (h * suc (2 * t))) +R
      (P.rootPowerR (h * suc (2 * t)) +R P.rootPowerR (h * suc (2 * t)))
    dyadicBase8 h t order =
      trans (parityPrefix 4 term)
        (trans (cong₂ _+R_ evenZero oddFour) (trans (D.addComm z _) (D.addRight _)))
      where
        c = suc (2 * t)
        a = P.rootPowerR (h * c)
        term : Nat → C.Reduced
        term x = P.rootPowerR (h * c * (x * x))
        halfOrder : L ≡ 4 * h
        halfOrder = *-cancelˡ-≡ L (4 * h) 2
          (trans twice (trans order (*-assoc 2 4 h)))
        zeroTerm : P.rootPowerR (h * c * 0) ≡ one
        zeroTerm = cong P.rootPowerR (*-zeroʳ (h * c))
        oneTerm : P.rootPowerR (h * c * 1) ≡ a
        oneTerm = cong P.rootPowerR (*-identityʳ (h * c))
        halfTerm : P.rootPowerR (h * c * 4) ≡ halfRoot
        halfTerm = trans (cong P.rootPowerR ex) (rootPeriod L t)
          where
            ex : h * c * 4 ≡ L + t * M₀
            ex = trans (natSolve 2 (λ h t →
              h :*N (conN 1 :+N conN 2 :*N t) :*N conN 4 :=N
              conN 4 :*N h :+N t :*N (conN 8 :*N h)) refl h t)
              (cong₂ (λ l m → l + t * m) (sym halfOrder) (sym order))
        evenZero : prefix 4 (λ k → term (2 * k)) ≡ z
        evenZero = trans (prefixFour (λ k → term (2 * k)))
          (trans (cong₂ _+R_
            (cong₂ _+R_ zeroTerm (trans
              (localSquareResidue 8 h c 2 4 0 order refl) halfTerm))
            (cong₂ _+R_ (trans
              (localSquareResidue 8 h c 4 0 2 order refl) zeroTerm)
              (trans (localSquareResidue 8 h c 6 4 4 order refl) halfTerm)))
            (trans (cong₂ _+R_ (trans (D.addComm one halfRoot) halfPlusOne)
              (trans (D.addComm one halfRoot) halfPlusOne)) (D.addRight z)))
        oddFour : prefix 4 (λ k → term (suc (2 * k))) ≡
          (a +R a) +R (a +R a)
        oddFour = trans (prefixFour (λ k → term (suc (2 * k))))
          (cong₂ _+R_
            (cong₂ _+R_ oneTerm (trans
              (localSquareResidue 8 h c 3 1 1 order refl) oneTerm))
            (cong₂ _+R_ (trans
              (localSquareResidue 8 h c 5 1 3 order refl) oneTerm)
              (trans (localSquareResidue 8 h c 7 1 6 order refl) oneTerm)))

    dyadicPhase8 : ∀ h t → M₀ ≡ 8 * h →
      P.rootPowerR ((2 * h) * suc (2 * t)) *R
        star (localGauss 8 h (suc (2 * t))) ≡ localGauss 8 h (suc (2 * t))
    dyadicPhase8 h t order =
      trans (cong (phaseR *R_) (cong star base))
        (trans (phaseAdd phaseR (r +R r) (r +R r) pairPhase pairPhase) (sym base))
      where
        c = suc (2 * t)
        r = P.rootPowerR (h * c)
        phaseR = P.rootPowerR ((2 * h) * c)
        base = dyadicBase8 h t order
        rootPhase : phaseR *R star r ≡ r
        rootPhase = trans (cong (_*R star r) (cong P.rootPowerR
          (natSolve 2 (λ h c → (conN 2 :*N h) :*N c :=N
            h :*N c :+N h :*N c) refl h c)))
          (rootReflection (h * c) (h * c))
        pairPhase = phaseAdd phaseR r r rootPhase rootPhase

    -- Uniform dyadic phase for all powers >=4, at the same parent.
    dyadicPhaseLocal : ∀ e h t → M₀ ≡ (4 * twoPower e) * h →
      P.rootPowerR ((twoPower e * h) * suc (2 * t)) *R
        star (localGauss (4 * twoPower e) h (suc (2 * t))) ≡
      localGauss (4 * twoPower e) h (suc (2 * t))
    dyadicPhaseLocal zero h t order =
      subst (λ x → P.rootPowerR (x * suc (2 * t)) *R
        star (localGauss 4 h (suc (2 * t))) ≡ localGauss 4 h (suc (2 * t)))
        (sym (*-identityˡ h)) (dyadicPhase4 h (suc (2 * t)) order)
    dyadicPhaseLocal (suc zero) h t order = dyadicPhase8 h t order
    dyadicPhaseLocal (suc (suc e)) h t order =
      trans (cong (r *R_) (cong star reduce))
        (trans (phaseAdd r lower lower lowerPhase lowerPhase) (sym reduce))
      where
        d = twoPower e
        c = suc (2 * t)
        m = 4 * twoPower (suc (suc e))
        r = P.rootPowerR ((twoPower (suc (suc e)) * h) * c)
        lower = localGauss (4 * d) (4 * h) c
        shape : m ≡ 16 * d
        shape = natSolve 1 (λ d → conN 4 :*N (conN 2 :*N (conN 2 :*N d)) :=N
          conN 16 :*N d) refl d
        order16 : M₀ ≡ (16 * d) * h
        order16 = trans order (cong (_* h) shape)
        lowerOrder : M₀ ≡ (4 * d) * (4 * h)
        lowerOrder = trans order16
          (natSolve 2 (λ d h → (conN 16 :*N d) :*N h :=N
            (conN 4 :*N d) :*N (conN 4 :*N h)) refl d h)
        reduce : localGauss m h c ≡ lower +R lower
        reduce = trans (cong (λ k → localGauss k h c) shape)
          (dyadicRecurrence d h t order16)
        lowerPhase : r *R star lower ≡ lower
        lowerPhase = trans (cong (_*R star lower) (cong P.rootPowerR
          (natSolve 3 (λ d h c →
            ((conN 2 :*N (conN 2 :*N d)) :*N h) :*N c :=N
            (d :*N (conN 4 :*N h)) :*N c) refl d h c)))
          (dyadicPhaseLocal e (4 * h) t lowerOrder)

    -- Exact product-index reindexing and primitive cyclic cancellation
    -- for the odd conductor reduction. These reuse the original
    -- finite-sum algebra rather than a second character evaluator.
    prefixBlocks : ∀ a b f → prefix (a * b) f ≡
      prefix a (λ j → prefix b (λ r → f (j * b + r)))
    prefixBlocks zero b f = refl
    prefixBlocks (suc a) b f =
      trans (cong (λ m → prefix m f) (+-comm b (a * b)))
        (trans (prefixPlus (a * b) b f)
          (trans (cong (_+R prefix b (λ r → f (a * b + r)))
            (prefixBlocks a b f))
            (sym (D.Characters.end a (λ j → prefix b (λ r → f (j * b + r)))))))

    prefixSwap : ∀ a b f → prefix a (λ j → prefix b (f j)) ≡
      prefix b (λ r → prefix a (λ j → f j r))
    prefixSwap a b f =
      B.sumAllSwap (M.ops D.authority) D.laws (allFin a) (allFin b)
        (λ j r → f (Fin.toℕ j) (Fin.toℕ r))

    rootCycleZero : ∀ p a k → p * a ≡ k * M₀ →
      ¬ (DM._%_ a M₀ {{nonZero}} ≡ zero) →
      prefix p (λ j → P.rootPowerR (j * a)) ≡ z
    rootCycleZero p a k closed apart with DM._%_ a M₀ {{nonZero}} in remEq
    ... | zero = ⊥-elim (apart remEq)
    ... | suc r with D.O.differenceInverse r
      (predLe (subst (_< M₀) remEq (DM.m%n<n a M₀)))
    ...   | w , inv =
      trans (prefixCong p _ _ (λ j → sym (D.powerStride a j)))
        (D.Characters.cycleZero p (P.rootPowerR a) w
          (trans (D.powerStride a p)
            (trans (cong P.rootPowerR closed) (D.rootMultiple k)))
          (trans (cong (w *R_) (trans (rootModulo a) (cong P.rootPowerR remEq)))
            (D.ext inv)))

    -- For any positive odd p and coefficient coprime to p, the
    -- classical prime-power reduction works even when p is composite:
    -- G(p²d,h,c)=p G(d,p²h,c). No primality or sign oracle is used.
    oddSquareReduction : ∀ t d′ h′ c →
      M₀ ≡ (suc (2 * t) * (suc (2 * t) * suc d′)) * suc h′ →
      Cp.Coprime (suc (2 * t)) c →
      localGauss (suc (2 * t) * (suc (2 * t) * suc d′)) (suc h′) c ≡
      scalar (natQ (suc (2 * t))) *R
        localGauss (suc d′) ((suc (2 * t) * suc (2 * t)) * suc h′) c
    oddSquareReduction t d′ h′ c order cp =
      trans (prefixBlocks p step term)
        (trans (prefixSwap p step (λ j r → term (j * step + r)))
          (trans (prefixCong step _ _ innerFactor)
            (trans (cong (λ m → prefix m inner) (*-comm p d))
              (trans (prefixBlocks d p inner)
                (trans (prefixCong d _ _ blockCollapse)
                  (sym (scalePrefix d (scalar (natQ p)) lowerTerm)))))))
      where
        p = suc (2 * t)
        d = suc d′
        h = suc h′
        step = p * d
        term : Nat → C.Reduced
        term r = P.rootPowerR (h * c * (r * r))
        lowerTerm : Nat → C.Reduced
        lowerTerm r = P.rootPowerR (((p * p) * h) * c * (r * r))
        stride : Nat → Nat
        stride r = (2 * c * r) * (step * h)

        termFactor : ∀ j r → term (j * step + r) ≡
          term r *R P.rootPowerR (j * stride r)
        termFactor j r = trans (cong P.rootPowerR exponent)
          (trans (rootPeriod (h * c * (r * r) + j * stride r) (c * j * j * d))
            (rootProduct (h * c * (r * r)) (j * stride r)))
          where
            exponent : h * c * ((j * step + r) * (j * step + r)) ≡
              h * c * (r * r) + j * stride r + (c * j * j * d) * M₀
            exponent = trans
              (natSolve 6 (λ p d h c j r →
                h :*N c :*N ((j :*N (p :*N d) :+N r) :*N (j :*N (p :*N d) :+N r)) :=N
                h :*N c :*N (r :*N r) :+N
                j :*N ((conN 2 :*N c :*N r) :*N ((p :*N d) :*N h)) :+N
                (c :*N j :*N j :*N d) :*N ((p :*N (p :*N d)) :*N h))
                refl p d h c j r)
              (cong (λ m → h * c * (r * r) + j * stride r + (c * j * j * d) * m)
                (sym order))

        inner : Nat → C.Reduced
        inner r = term r *R prefix p (λ j → P.rootPowerR (j * stride r))

        innerFactor : ∀ r → prefix p (λ j → term (j * step + r)) ≡ inner r
        innerFactor r =
          trans (prefixCong p _ _ (λ j → termFactor j r))
            (sym (scalePrefix p (term r) (λ j → P.rootPowerR (j * stride r))))

        orderFactor : M₀ ≡ p * (step * h)
        orderFactor = trans order (*-assoc p step h)

        cycleCloses : ∀ r → p * stride r ≡ (2 * c * r) * M₀
        cycleCloses r = trans
          (natSolve 3 (λ p a b → p :*N (a :*N b) :=N a :*N (p :*N b))
            refl p (2 * c * r) (step * h))
          (cong (2 * c * r *_) (sym orderFactor))

        cpTwoC : Cp.Coprime p (2 * c)
        cpTwoC = Cp.sym (coprimeDouble c p
          (Cp.sym (oddCoprimeTwo t)) (Cp.sym cp))

        strideDividesBack : ∀ r → Div._∣_ M₀ (stride r) → Div._∣_ p r
        strideDividesBack r div = Cp.coprime-divisor cpTwoC
          (Div.*-cancelʳ-∣ (step * h)
            (subst (λ m → Div._∣_ m (stride r)) orderFactor div))

        innerZero : ∀ r → ¬ (Div._∣_ p r) → inner r ≡ z
        innerZero r notDivides =
          trans (cong (term r *R_)
            (rootCycleZero p (stride r) (2 * c * r) (cycleCloses r)
              (λ eq → notDivides (strideDividesBack r
                (Div.m%n≡0⇒n∣m (stride r) M₀ eq)))))
            (D.zeroRight _)

        innerMultiple : ∀ k → inner (k * p) ≡ scalar (natQ p) *R lowerTerm k
        innerMultiple k =
          trans (cong₂ _*R_ termExact (trans
            (prefixCong p _ _ rootOne) (sumOnes p)))
            (D.mulComm (lowerTerm k) (scalar (natQ p)))
          where
            termExact : term (k * p) ≡ lowerTerm k
            termExact = cong P.rootPowerR
              (natSolve 4 (λ k p h c →
                h :*N c :*N ((k :*N p) :*N (k :*N p)) :=N
                ((p :*N p) :*N h) :*N c :*N (k :*N k)) refl k p h c)

            strideExact : stride (k * p) ≡ (2 * c * k) * M₀
            strideExact = trans
              (natSolve 4 (λ c k p b →
                (conN 2 :*N c :*N (k :*N p)) :*N b :=N
                (conN 2 :*N c :*N k) :*N (p :*N b)) refl c k p (step * h))
              (cong (2 * c * k *_) (sym orderFactor))

            rootOne : ∀ j → P.rootPowerR (j * stride (k * p)) ≡ one
            rootOne j = trans (cong P.rootPowerR
              (trans (cong (j *_) strideExact) (sym (*-assoc j (2 * c * k) M₀))))
              (D.rootMultiple (j * (2 * c * k)))

        blockApart : ∀ k b → suc b < p → ¬ (Div._∣_ p (k * p + suc b))
        blockApart k b bound div =
          impossible (trans (sym (DM.m<n⇒m%n≡m bound))
            (trans (sym (DM.[m+kn]%n≡m%n (suc b) k p))
              (trans (cong (λ x → DM._%_ x p {{nonZero}}) (+-comm (suc b) (k * p)))
                (Div.n∣m⇒m%n≡0 (k * p + suc b) p div))))
          where
            impossible : suc b ≡ zero → ⊥
            impossible ()

        blockCollapse : ∀ k → prefix p (λ b → inner (k * p + b)) ≡
          scalar (natQ p) *R lowerTerm k
        blockCollapse k =
          trans (D.Characters.front (2 * t) (λ b → inner (k * p + b)))
            (trans (cong₂ _+R_
              (trans (cong inner (+-identityʳ (k * p))) (innerMultiple k)) tail)
              (D.addRight _))
          where
            tail : prefix (2 * t) (λ b → inner (k * p + suc b)) ≡ z
            tail = trans (K.sumCong (allFin (2 * t)) _ _
              (λ b → innerZero (k * p + suc (Fin.toℕ b))
                (blockApart k (Fin.toℕ b) (s≤s (FinP.toℕ<n b)))))
              (B.sumAllZero (M.ops D.authority) D.laws (allFin (2 * t)))

    fullH : C.Reduced
    fullH = prefix M₀ square

    fullIsDouble : fullH ≡ H +R H
    fullIsDouble = trans (cong (λ k → prefix k square)
      (trans (sym twice) (cong (L +_) (*-identityˡ L))))
      (trans (prefixPlus L L square)
        (cong (H +R_) (prefixCong L _ _ (λ a →
          trans (cong square (+-comm L a)) (squarePeriod a)))))

    doubleScale : ∀ a → a +R a ≡ scalar twoQ *R a
    doubleScale a = trans (cong₂ _+R_ (sym (D.mulLeft a)) (sym (D.mulLeft a)))
      (trans (sym (D.distribR one one a)) (cong (_*R a) (sym (scalarAdd 1ℚ 1ℚ))))

    twoNZ : ¬ (twoQ ≡ 0ℚ)
    twoNZ h = RP.<⇒≢ (natQPositive 1) (sym h)

    halfQ : ℚ
    halfQ = Rat.1/_ twoQ {{Rat.≢-nonZero twoNZ}}

    halfUnit : scalar halfQ *R scalar twoQ ≡ one
    halfUnit = trans (sym (scalarMul halfQ twoQ))
      (cong scalar (RP.*-inverseˡ twoQ {{Rat.≢-nonZero twoNZ}}))

    doubleCancel : ∀ a b → a +R a ≡ b +R b → a ≡ b
    doubleCancel a b h = trans (sym (undo a))
      (trans (cong (scalar halfQ *R_)
        (trans (sym (doubleScale a)) (trans h (doubleScale b)))) (undo b))
      where
        undo : ∀ x → scalar halfQ *R (scalar twoQ *R x) ≡ x
        undo x = trans (sym (D.mulAssoc (scalar halfQ) (scalar twoQ) x))
          (trans (cong (_*R x) halfUnit) (D.mulLeft x))

    foldPhase : fullH ≡ iRoot *R star fullH → H ≡ iRoot *R star H
    foldPhase full = doubleCancel H (iRoot *R star H)
      (trans (sym fullIsDouble)
        (trans full
          (trans (cong (λ x → iRoot *R star x) fullIsDouble)
            (trans (cong (iRoot *R_) (S.starAdd H H))
              (D.distribL iRoot (star H) (star H))))))

    -- Classical CRT phase geometry. With odd q=2t+1, the dyadic
    -- factor has phase i^q and the odd factor has phase (-1)^t.
    -- Their product is i. The arithmetic reindexing/prime-power
    -- producers must establish the three actual equations below;
    -- this transport uses no field inversion or positive-root premise.
    oddOrder : Nat → Nat
    oddOrder t = suc (2 * t)

    -- Start at N, so the dyadic conductor is at least 4.
    record EnlargedConductor : Set where
      constructor enlarged
      field
        exponent oddIndex : Nat
        order : M₀ ≡ twoPower (suc (suc exponent)) * oddOrder oddIndex
        coprime : Cp.Coprime (twoPower (suc (suc exponent))) (oddOrder oddIndex)

    enlargedConductor : EnlargedConductor
    enlargedConductor with positiveConductor (suc n) (s≤s z≤n)
    ... | conductor e t fact = enlarged e t
      (trans D.fullOrderExact
        (trans (cong (4 *_) fact)
          (trans (sym (*-assoc 4 (twoPower e) (oddOrder t)))
            (cong (_* oddOrder t) (*-assoc 2 2 (twoPower e))))))
      (powerCoprimeOdd (suc (suc e)) t)

    dyadicSum : Nat → Nat → C.Reduced
    dyadicSum u t = prefix u (λ a → P.rootPowerR (oddOrder t * oddOrder t * (a * a)))

    oddSum : Nat → Nat → C.Reduced
    oddSum u t = prefix (oddOrder t) (λ b → P.rootPowerR (u * u * (b * b)))

    dyadicPhaseRoot : Nat → C.Reduced
    dyadicPhaseRoot t = P.rootPowerR (suc n * oddOrder t)

    -- Specialize the uniform local theorem to the original CRT
    -- dyadic factor (h=q, c=q), including its literal phase exponent.
    dyadicShape : ∀ e → twoPower (suc (suc e)) ≡ 4 * twoPower e
    dyadicShape e = sym (*-assoc 2 2 (twoPower e))

    dyadicPhaseUniform : ∀ e t →
      M₀ ≡ twoPower (suc (suc e)) * oddOrder t →
      dyadicSum (twoPower (suc (suc e))) t ≡
      dyadicPhaseRoot t *R star (dyadicSum (twoPower (suc (suc e))) t)
    dyadicPhaseUniform e t order =
      sym (trans (cong₂ _*R_ phase (cong star sameSum))
        (trans (dyadicPhaseLocal e q t orderLocal) (sym sameSum)))
      where
        q = oddOrder t
        u = twoPower (suc (suc e))
        d = twoPower e
        sameSum : dyadicSum u t ≡ localGauss (4 * d) q q
        sameSum = cong (λ m → localGauss m q q) (dyadicShape e)
        orderLocal : M₀ ≡ (4 * d) * q
        orderLocal = trans order (cong (_* q) (dyadicShape e))
        nFactor : suc n ≡ d * q
        nFactor = *-cancelˡ-≡ (suc n) (d * q) 4
          (trans (sym D.fullOrderExact) (trans orderLocal (*-assoc 4 d q)))
        phase : dyadicPhaseRoot t ≡ P.rootPowerR ((d * q) * q)
        phase = cong P.rootPowerR (cong (_* q) nFactor)

    oddPhaseRoot : Nat → C.Reduced
    oddPhaseRoot t = P.rootPowerR (L * t)

    phaseRoots : ∀ t → dyadicPhaseRoot t *R oddPhaseRoot t ≡ iRoot
    phaseRoots t = trans (sym (D.ext (D.O.rootPowerAdd
      (suc n * oddOrder t) (L * t))))
      (trans (cong P.rootPowerR exponent) (rootPeriod (suc n) t))
      where
        exponent : suc n * oddOrder t + L * t ≡ suc n + t * M₀
        exponent = trans
          (natSolve 2 (λ n t → n :*N (conN 1 :+N conN 2 :*N t) :+N
            (conN 2 :*N n) :*N t :=N n :+N t :*N (conN 4 :*N n))
            refl (suc n) t)
          (cong (λ m → suc n + t * m) (sym D.fullOrderExact))

    -- Literal CRT reindexing, on the same prefix fold. The remaining
    -- permutation certificate is purely on natural residue indices;
    -- it does not contain any coefficient or Fourier equality.
    sumPerm : ∀ {I : Set} {xs ys : List I} → xs Perm.↭ ys →
      ∀ f → K.sum xs f ≡ K.sum ys f
    sumPerm Perm.refl f = refl
    sumPerm (Perm.prep x h) f = cong (f x +R_) (sumPerm h f)
    sumPerm (Perm.swap {ys = ys} x y h) f =
      trans (cong (λ s → f x +R (f y +R s)) (sumPerm h f))
        (trans (sym (D.addAssoc (f x) (f y) (K.sum ys f)))
          (trans (cong (_+R K.sum ys f) (D.addComm (f x) (f y)))
            (D.addAssoc (f y) (f x) (K.sum ys f))))
    sumPerm (Perm.trans h j) f = trans (sumPerm h f) (sumPerm j f)

    residue : Nat → Nat
    residue x = DM._%_ x M₀ {{nonZero}}

    squareModulo : ∀ x → square x ≡ square (residue x)
    squareModulo x = trans (cong square (DM.m≡m%n+[m/n]*n x M₀))
      (trans (cong P.rootPowerR (expand (residue x) (DM._/_ x M₀ {{nonZero}})))
        (rootPeriod (residue x * residue x)
          (2 * residue x * DM._/_ x M₀ {{nonZero}} +
            DM._/_ x M₀ {{nonZero}} * DM._/_ x M₀ {{nonZero}} * M₀)))
      where
        expand : ∀ a k → (a + k * M₀) * (a + k * M₀) ≡
          a * a + (2 * a * k + k * k * M₀) * M₀
        expand a k = natSolve 3
          (λ a k m → (a :+N k :*N m) :*N (a :+N k :*N m) :=N
            a :*N a :+N (conN 2 :*N a :*N k :+N k :*N k :*N m) :*N m)
          refl a k M₀

    crtTerm : ∀ u t a b → M₀ ≡ u * oddOrder t →
      square (residue (oddOrder t * a + u * b)) ≡
        P.rootPowerR (oddOrder t * oddOrder t * (a * a)) *R
        P.rootPowerR (u * u * (b * b))
    crtTerm u t a b order = trans (sym (squareModulo (oddOrder t * a + u * b)))
      (trans (cong P.rootPowerR exponent)
        (trans (rootPeriod (oddOrder t * oddOrder t * (a * a) + u * u * (b * b)) (2 * a * b))
          (D.ext (D.O.rootPowerAdd (oddOrder t * oddOrder t * (a * a)) (u * u * (b * b))))))
      where
        exponent : (oddOrder t * a + u * b) * (oddOrder t * a + u * b) ≡
          oddOrder t * oddOrder t * (a * a) + u * u * (b * b) + (2 * a * b) * M₀
        exponent = trans
          (natSolve 4 (λ u v a b →
            (v :*N a :+N u :*N b) :*N (v :*N a :+N u :*N b) :=N
            v :*N v :*N (a :*N a) :+N u :*N u :*N (b :*N b) :+N
              (conN 2 :*N a :*N b) :*N (u :*N v)) refl u (oddOrder t) a b)
          (cong (λ m → oddOrder t * oddOrder t * (a * a) + u * u * (b * b) + (2 * a * b) * m)
            (sym order))

    -- Uniform injectivity of the ORIGINAL CRT residue map on the
    -- two bounded coordinates.  The parent reduction is transported
    -- to each divisor, then the other factor cancels by coprimality.
    crtCoordinatesInjective : ∀ u t →
      M₀ ≡ u * oddOrder t → Cp.Coprime u (oddOrder t) →
      (a a′ : Fin.Fin u) (b b′ : Fin.Fin (oddOrder t)) →
      residue (oddOrder t * Fin.toℕ a + u * Fin.toℕ b) ≡
      residue (oddOrder t * Fin.toℕ a′ + u * Fin.toℕ b′) →
      (a ≡ a′) × (b ≡ b′)
    crtCoordinatesInjective zero t order cp ()
    crtCoordinatesInjective (suc u) t order cp a a′ b b′ eq =
      FinP.toℕ-injective
        (coprimeScaledInjective u v (Fin.toℕ a) (Fin.toℕ a′) cp
          (FinP.toℕ<n a) (FinP.toℕ<n a′)
          (trans (sym (leftProjection (Fin.toℕ a) (Fin.toℕ b)))
            (trans (cong (modAt u) eq)
              (leftProjection (Fin.toℕ a′) (Fin.toℕ b′))))) ,
      FinP.toℕ-injective
        (coprimeScaledInjective (2 * t) (suc u) (Fin.toℕ b) (Fin.toℕ b′)
          (Cp.sym cp) (FinP.toℕ<n b) (FinP.toℕ<n b′)
          (trans (sym (rightProjection (Fin.toℕ a) (Fin.toℕ b)))
            (trans (cong (modAt (2 * t)) eq)
              (rightProjection (Fin.toℕ a′) (Fin.toℕ b′)))))
      where
        v = oddOrder t
        leftProjection : ∀ x y → modAt u (residue (v * x + suc u * y)) ≡
          modAt u (v * x)
        leftProjection x y = trans
          (DM.m∣n⇒o%n%m≡o%m (suc u) M₀ (v * x + suc u * y)
            (Div.divides v (trans order (*-comm (suc u) v))))
          (trans (cong (modAt u) (cong (v * x +_) (*-comm (suc u) y)))
            (DM.[m+kn]%n≡m%n (v * x) y (suc u)))

        rightProjection : ∀ x y → modAt (2 * t) (residue (v * x + suc u * y)) ≡
          modAt (2 * t) (suc u * y)
        rightProjection x y = trans
          (DM.m∣n⇒o%n%m≡o%m v M₀ (v * x + suc u * y)
            (Div.divides (suc u) order))
          (trans (cong (modAt (2 * t)) (+-comm (v * x) (suc u * y)))
            (trans (cong (modAt (2 * t)) (cong (suc u * y +_) (*-comm v x)))
              (DM.[m+kn]%n≡m%n (suc u * y) x v)))

    crtRow : ∀ u t → Fin.Fin u → List Nat
    crtRow u t a = map (λ b → residue (oddOrder t * Fin.toℕ a + u * Fin.toℕ b))
      (allFin (oddOrder t))

    crtIndices : Nat → Nat → List Nat
    crtIndices u t = Pairs.concatMapL (crtRow u t) (allFin u)

    -- The Cartesian enumeration is only a proof view of crtIndices.
    -- Its literal order agrees with the existing nested list.
    crtAddress : ∀ u t → Fin.Fin u × Fin.Fin (oddOrder t) → Nat
    crtAddress u t (a , b) =
      residue (oddOrder t * Fin.toℕ a + u * Fin.toℕ b)

    crtPairList : ∀ u t → List (Fin.Fin u × Fin.Fin (oddOrder t))
    crtPairList u t = cartesianProductWith _,_ (allFin u) (allFin (oddOrder t))

    crtIndicesAsPairs : ∀ u t →
      crtIndices u t ≡ map (crtAddress u t) (crtPairList u t)
    crtIndicesAsPairs u t = rows (allFin u)
      where
        appendExact : ∀ (xs ys : List Nat) → Pairs._++L_ xs ys ≡ xs ++ ys
        appendExact [] ys = refl
        appendExact (x ∷ xs) ys = cong (x ∷_) (appendExact xs ys)

        row : ∀ a (bs : List (Fin.Fin (oddOrder t))) →
          map (λ b → crtAddress u t (a , b)) bs ≡
          map (crtAddress u t) (map (λ b → a , b) bs)
        row a [] = refl
        row a (b ∷ bs) = cong (crtAddress u t (a , b) ∷_) (row a bs)

        rows : ∀ (as : List (Fin.Fin u)) →
          Pairs.concatMapL (crtRow u t) as ≡
          map (crtAddress u t) (cartesianProductWith _,_ as (allFin (oddOrder t)))
        rows [] = refl
        rows (a ∷ as) = trans (appendExact _ _)
          (trans (cong₂ _++_ (row a (allFin (oddOrder t))) (rows as))
            (sym (LP.map-++ (crtAddress u t)
              (map (λ b → a , b) (allFin (oddOrder t)))
              (cartesianProductWith _,_ as (allFin (oddOrder t))))))

    crtPairUnique : ∀ u t → Unique.Unique (crtPairList u t)
    crtPairUnique u t =
      UniqueP.cartesianProductWith⁺ _,_ pairInjective
        (UniqueP.allFin⁺ u) (UniqueP.allFin⁺ (oddOrder t))
      where
        pairInjective : ∀ {a a′ : Fin.Fin u} {b b′ : Fin.Fin (oddOrder t)} →
          (a , b) ≡ (a′ , b′) → (a ≡ a′) × (b ≡ b′)
        pairInjective refl = refl , refl

    lengthAllFin : ∀ k → length (allFin k) ≡ k
    lengthAllFin zero = refl
    lengthAllFin (suc k) =
      cong suc (trans (LP.length-map Fin.suc (allFin k)) (lengthAllFin k))

    appendLength : ∀ {A : Set} (as bs : List A) →
      length (as ++ bs) ≡ length as + length bs
    appendLength [] bs = refl
    appendLength (a ∷ as) bs = cong suc (appendLength as bs)

    lengthPairs : ∀ {A B : Set} (as : List A) (bs : List B) →
      length (cartesianProductWith _,_ as bs) ≡ length as * length bs
    lengthPairs [] bs = refl
    lengthPairs (a ∷ as) bs =
      trans (appendLength (map (λ b → a , b) bs) (cartesianProductWith _,_ as bs))
        (cong₂ _+_ (LP.length-map (λ b → a , b) bs) (lengthPairs as bs))

    crtPermutationUniform : ∀ u t →
      M₀ ≡ u * oddOrder t → Cp.Coprime u (oddOrder t) →
      crtIndices u t Perm.↭ map Fin.toℕ (allFin M₀)
    crtPermutationUniform u t order cp =
      subst (λ xs → xs Perm.↭ target) (sym (crtIndicesAsPairs u t))
        (Reindex.subsetSameLengthToPermutation
          (UniqueP.map⁺ injective (crtPairUnique u t)) count forward)
      where
        target = map Fin.toℕ (allFin M₀)
        pairs = crtPairList u t
        addr = crtAddress u t

        injective : ∀ {x y} → addr x ≡ addr y → x ≡ y
        injective {(a , b)} {(a′ , b′)} eq
          with crtCoordinatesInjective u t order cp a a′ b b′ eq
        ... | ea , eb = cong₂ _,_ ea eb

        count : length (map addr pairs) ≡ length target
        count =
          trans (LP.length-map addr pairs)
            (trans (lengthPairs (allFin u) (allFin (oddOrder t)))
              (trans (cong₂ _*_ (lengthAllFin u) (lengthAllFin (oddOrder t)))
                (trans (sym order)
                  (sym (trans (LP.length-map Fin.toℕ (allFin M₀))
                    (lengthAllFin M₀))))))

        bound : ∀ {z} (ps : List (Fin.Fin u × Fin.Fin (oddOrder t))) →
          z ∈ map addr ps → z < M₀
        bound [] ()
        bound ((a , b) ∷ ps) (Any.here eq) =
          subst (λ k → k < M₀) (sym eq)
            (DM.m%n<n (oddOrder t * Fin.toℕ a + u * Fin.toℕ b) M₀)
        bound (p ∷ ps) (Any.there member) = bound ps member

        forward : ∀ {z} → z ∈ map addr pairs → z ∈ target
        forward member =
          subst (λ k → k ∈ target) (FinP.toℕ-fromℕ< (bound pairs member))
            (MemP.∈-map⁺ Fin.toℕ (MemP.∈-allFin (Fin.fromℕ< (bound pairs member))))

    crtPermutationSplit : ∀ u t → M₀ ≡ u * oddOrder t →
      crtIndices u t Perm.↭ map Fin.toℕ (allFin M₀) →
      fullH ≡ dyadicSum u t *R oddSum u t
    crtPermutationSplit u t order perm =
      trans (sym (K.sumMap Fin.toℕ (allFin M₀) square))
        (trans (sumPerm (Perm.↭-sym perm) square)
          (trans (B.sumAllConcatMap (M.ops D.authority) D.laws
            (crtRow u t) (allFin u) square)
            (trans (K.sumCong (allFin u) _ _ (λ a →
              trans (K.sumMap (λ b → residue (oddOrder t * Fin.toℕ a + u * Fin.toℕ b))
                (allFin (oddOrder t)) square)
                (K.sumCong (allFin (oddOrder t)) _ _ (λ b →
                  crtTerm u t (Fin.toℕ a) (Fin.toℕ b) order))))
              (sym (B.sumAllDoubleProduct (M.ops D.authority) D.laws (allFin u)
                (allFin (oddOrder t))
                (λ a → P.rootPowerR (oddOrder t * oddOrder t * (Fin.toℕ a * Fin.toℕ a)))
                (λ b → P.rootPowerR (u * u * (Fin.toℕ b * Fin.toℕ b))))))))

    crtSplitUniform : ∀ u t → M₀ ≡ u * oddOrder t →
      Cp.Coprime u (oddOrder t) →
      fullH ≡ dyadicSum u t *R oddSum u t
    crtSplitUniform u t order cp =
      crtPermutationSplit u t order (crtPermutationUniform u t order cp)

    -- Generalize the existing outer CRT reindexing to ANY positive
    -- coprime local factors. The residue permutation is on the local
    -- conductor a*b; its coefficient interpretation still uses the
    -- original parent root with stride h. This is needed recursively
    -- in the odd conductor, not another cyclotomic carrier.
    module LocalCRT (u v : Nat) (cp : Cp.Coprime (suc u) (suc v)) where
      a = suc u
      b = suc v
      m = a * b

      localResidue : Nat → Nat
      localResidue x = DM._%_ x m {{nonZero}}

      addr : Fin.Fin a × Fin.Fin b → Nat
      addr (x , y) = localResidue (b * Fin.toℕ x + a * Fin.toℕ y)

      leftProjection : ∀ x y → modAt u (localResidue (b * x + a * y)) ≡
        modAt u (b * x)
      leftProjection x y = trans
        (DM.m∣n⇒o%n%m≡o%m a m (b * x + a * y)
          (Div.divides b (*-comm a b)))
        (trans (cong (modAt u) (cong (b * x +_) (*-comm a y)))
          (DM.[m+kn]%n≡m%n (b * x) y a))

      rightProjection : ∀ x y → modAt v (localResidue (b * x + a * y)) ≡
        modAt v (a * y)
      rightProjection x y = trans
        (DM.m∣n⇒o%n%m≡o%m b m (b * x + a * y)
          (Div.divides a refl))
        (trans (cong (modAt v) (+-comm (b * x) (a * y)))
          (trans (cong (modAt v) (cong (a * y +_) (*-comm b x)))
            (DM.[m+kn]%n≡m%n (a * y) x b)))

      injective : ∀ {x y} → addr x ≡ addr y → x ≡ y
      injective {(x , y)} {(x′ , y′)} eq =
        cong₂ _,_
          (FinP.toℕ-injective (coprimeScaledInjective u b
            (Fin.toℕ x) (Fin.toℕ x′) cp
            (FinP.toℕ<n x) (FinP.toℕ<n x′)
            (trans (sym (leftProjection _ _))
              (trans (cong (modAt u) eq) (leftProjection _ _)))))
          (FinP.toℕ-injective (coprimeScaledInjective v a
            (Fin.toℕ y) (Fin.toℕ y′) (Cp.sym cp)
            (FinP.toℕ<n y) (FinP.toℕ<n y′)
            (trans (sym (rightProjection _ _))
              (trans (cong (modAt v) eq) (rightProjection _ _)))))

      pairs : List (Fin.Fin a × Fin.Fin b)
      pairs = cartesianProductWith _,_ (allFin a) (allFin b)

      pairsUnique : Unique.Unique pairs
      pairsUnique = UniqueP.cartesianProductWith⁺ _,_
        (λ { refl → refl , refl }) (UniqueP.allFin⁺ a) (UniqueP.allFin⁺ b)

      target : List Nat
      target = map Fin.toℕ (allFin m)

      bound : ∀ {z} (ps : List (Fin.Fin a × Fin.Fin b)) →
        z ∈ map addr ps → z < m
      bound [] ()
      bound ((x , y) ∷ ps) (Any.here eq) =
        subst (λ k → k < m) (sym eq)
          (DM.m%n<n (b * Fin.toℕ x + a * Fin.toℕ y) m)
      bound (p ∷ ps) (Any.there member) = bound ps member

      count : length (map addr pairs) ≡ length target
      count = trans (LP.length-map addr pairs)
        (trans (lengthPairs (allFin a) (allFin b))
          (trans (cong₂ _*_ (lengthAllFin a) (lengthAllFin b))
            (sym (trans (LP.length-map Fin.toℕ (allFin m)) (lengthAllFin m)))))

      permutation : map addr pairs Perm.↭ target
      permutation = Reindex.subsetSameLengthToPermutation
        (UniqueP.map⁺ injective pairsUnique) count
        (λ member → subst (λ k → k ∈ target) (FinP.toℕ-fromℕ< (bound pairs member))
          (MemP.∈-map⁺ Fin.toℕ (MemP.∈-allFin (Fin.fromℕ< (bound pairs member)))))

      -- The proof view of the Cartesian enumeration has exactly
      -- the original nested row order, so sum transport is literal.
      row : Fin.Fin a → List Nat
      row x = map (λ y → addr (x , y)) (allFin b)

      rowsExact : ∀ (xs : List (Fin.Fin a)) →
        Pairs.concatMapL row xs ≡
          map addr (cartesianProductWith _,_ xs (allFin b))
      rowsExact [] = refl
      rowsExact (x ∷ xs) = trans (appendExact _ _)
        (trans (cong₂ _++_ (rowExact x (allFin b)) (rowsExact xs))
          (sym (LP.map-++ addr (map (λ y → x , y) (allFin b))
            (cartesianProductWith _,_ xs (allFin b)))))
        where
          appendExact : ∀ (ls rs : List Nat) → Pairs._++L_ ls rs ≡ ls ++ rs
          appendExact [] rs = refl
          appendExact (j ∷ js) rs = cong (j ∷_) (appendExact js rs)
          rowExact : ∀ i (ys : List (Fin.Fin b)) →
            map (λ y → addr (i , y)) ys ≡ map addr (map (λ y → i , y) ys)
          rowExact i [] = refl
          rowExact i (j ∷ js) = cong (addr (i , j) ∷_) (rowExact i js)

      term : Nat → Nat → Nat → C.Reduced
      term h c x = P.rootPowerR (h * c * (x * x))

      moduloTerm : ∀ h c x → M₀ ≡ m * h →
        term h c x ≡ term h c (localResidue x)
      moduloTerm h c x order =
        trans (cong (term h c) (DM.m≡m%n+[m/n]*n x m))
          (trans (cong P.rootPowerR exponent)
            (rootPeriod (h * c * (r * r)) (c * (2 * r * k + k * k * m))))
        where
          r = localResidue x
          k = DM._/_ x m {{nonZero}}
          exponent : h * c * ((r + k * m) * (r + k * m)) ≡
            h * c * (r * r) + (c * (2 * r * k + k * k * m)) * M₀
          exponent = trans
            (natSolve 5 (λ h c r k m →
              h :*N c :*N ((r :+N k :*N m) :*N (r :+N k :*N m)) :=N
              h :*N c :*N (r :*N r) :+N
                (c :*N (conN 2 :*N r :*N k :+N k :*N k :*N m)) :*N (m :*N h))
              refl h c r k m)
            (cong (λ z′ → h * c * (r * r) +
              (c * (2 * r * k + k * k * m)) * z′) (sym order))

      splitTerm : ∀ h c x y → M₀ ≡ m * h →
        term h c (localResidue (b * x + a * y)) ≡
          term (b * h) (b * c) x *R term (a * h) (a * c) y
      splitTerm h c x y order =
        trans (sym (moduloTerm h c (b * x + a * y) order))
          (trans (cong P.rootPowerR exponent)
            (trans (rootPeriod
              ((b * h) * (b * c) * (x * x) + (a * h) * (a * c) * (y * y))
              (2 * c * x * y))
              (rootProduct ((b * h) * (b * c) * (x * x))
                ((a * h) * (a * c) * (y * y)))))
        where
          exponent : h * c * ((b * x + a * y) * (b * x + a * y)) ≡
            (b * h) * (b * c) * (x * x) + (a * h) * (a * c) * (y * y) +
              (2 * c * x * y) * M₀
          exponent = trans
            (natSolve 6 (λ a b h c x y →
              h :*N c :*N ((b :*N x :+N a :*N y) :*N (b :*N x :+N a :*N y)) :=N
              (b :*N h) :*N (b :*N c) :*N (x :*N x) :+N
              (a :*N h) :*N (a :*N c) :*N (y :*N y) :+N
              (conN 2 :*N c :*N x :*N y) :*N ((a :*N b) :*N h))
              refl a b h c x y)
            (cong (λ z′ → (b * h) * (b * c) * (x * x) +
              (a * h) * (a * c) * (y * y) + (2 * c * x * y) * z′) (sym order))

      -- Uniform local coprime Gauss product. The stride and the
      -- coefficient are both transported, including cross-term period.
      split : ∀ h c → M₀ ≡ m * h →
        localGauss m h c ≡
          localGauss a (b * h) (b * c) *R localGauss b (a * h) (a * c)
      split h c order =
        trans (sym (K.sumMap Fin.toℕ (allFin m) (term h c)))
          (trans (sumPerm (Perm.↭-sym permutation) (term h c))
            (trans (cong (λ xs → K.sum xs (term h c)) (sym (rowsExact (allFin a))))
              (trans (B.sumAllConcatMap (M.ops D.authority) D.laws
                row (allFin a) (term h c))
                (trans (K.sumCong (allFin a) _ _ (λ x →
                  trans (K.sumMap (λ y → addr (x , y)) (allFin b) (term h c))
                    (K.sumCong (allFin b) _ _ (λ y →
                      splitTerm h c (Fin.toℕ x) (Fin.toℕ y) order))))
                  (sym (B.sumAllDoubleProduct (M.ops D.authority) D.laws
                    (allFin a) (allFin b)
                    (λ x → term (b * h) (b * c) (Fin.toℕ x))
                    (λ y → term (a * h) (a * c) (Fin.toℕ y))))))))

    -- Odd local phase composition, in the actual half-turn chart.
    -- The two odd factors have sign indices u,v. Their product
    -- index is u+v+2uv; the extra even term contributes a full period.
    oddProductIndex : Nat → Nat → Nat
    oddProductIndex u v = u + v + 2 * u * v

    oddProductOrder : ∀ u v → oddOrder u * oddOrder v ≡
      oddOrder (oddProductIndex u v)
    oddProductOrder u v = natSolve 2 (λ u v →
      (conN 1 :+N conN 2 :*N u) :*N (conN 1 :+N conN 2 :*N v) :=N
      conN 1 :+N conN 2 :*N (u :+N v :+N conN 2 :*N u :*N v))
      refl u v

    oddPhaseEvenShift : ∀ t k → oddPhaseRoot (t + 2 * k) ≡ oddPhaseRoot t
    oddPhaseEvenShift t k = trans (cong P.rootPowerR exponent)
      (rootPeriod (L * t) k)
      where
        exponent : L * (t + 2 * k) ≡ L * t + k * M₀
        exponent = trans (natSolve 3 (λ l t k →
          l :*N (t :+N conN 2 :*N k) :=N
          l :*N t :+N k :*N (conN 2 :*N l)) refl L t k)
          (cong (λ m → L * t + k * m) twice)

    oddPhaseProduct : ∀ u v → oddPhaseRoot u *R oddPhaseRoot v ≡
      oddPhaseRoot (oddProductIndex u v)
    oddPhaseProduct u v =
      trans (sym (rootProduct (L * u) (L * v)))
        (trans (cong P.rootPowerR (sym (*-distribˡ-+ L u v)))
          (sym (trans (cong oddPhaseRoot
            (cong (u + v +_) (*-assoc 2 u v)))
            (oddPhaseEvenShift (u + v) (u * v)))))

    -- These two closure operations are on the same reduced carrier.
    -- They never inspect a positive analytic square-root branch.
    phaseProduct : ∀ r s x y →
      x ≡ r *R star x → y ≡ s *R star y →
      x *R y ≡ (r *R s) *R star (x *R y)
    phaseProduct r s x y px py =
      trans (cong₂ _*R_ px py)
        (trans (B.productShuffle4 (M.ops D.authority) D.laws
          r (star x) s (star y))
          (cong ((r *R s) *R_) (sym (S.starMul x y))))

    phaseScale : ∀ q r x → x ≡ r *R star x →
      scalar q *R x ≡ r *R star (scalar q *R x)
    phaseScale q r x px =
      trans (cong (scalar q *R_) px)
        (trans (sym (D.mulAssoc (scalar q) r (star x)))
          (trans (cong (_*R star x) (D.mulComm (scalar q) r))
            (trans (D.mulAssoc r (scalar q) (star x))
              (cong (r *R_)
                (sym (trans (S.starMul (scalar q) x)
                  (cong (_*R star x) (starScalar q))))))))

    localOddCRTPhase : ∀ u v h c →
      M₀ ≡ (oddOrder u * oddOrder v) * h →
      Cp.Coprime (oddOrder u) (oddOrder v) →
      localGauss (oddOrder u) (oddOrder v * h) (oddOrder v * c) ≡
        oddPhaseRoot u *R star (localGauss (oddOrder u) (oddOrder v * h) (oddOrder v * c)) →
      localGauss (oddOrder v) (oddOrder u * h) (oddOrder u * c) ≡
        oddPhaseRoot v *R star (localGauss (oddOrder v) (oddOrder u * h) (oddOrder u * c)) →
      localGauss (oddOrder u * oddOrder v) h c ≡
        oddPhaseRoot (oddProductIndex u v) *R
          star (localGauss (oddOrder u * oddOrder v) h c)
    localOddCRTPhase u v h c order cp left right =
      trans split (trans (phaseProduct (oddPhaseRoot u) (oddPhaseRoot v) x y left right)
        (trans (cong (_*R star (x *R y)) (oddPhaseProduct u v))
          (cong (λ z′ → oddPhaseRoot (oddProductIndex u v) *R star z′) (sym split))))
      where
        module CRT = LocalCRT (2 * u) (2 * v) cp
        x = localGauss (oddOrder u) (oddOrder v * h) (oddOrder v * c)
        y = localGauss (oddOrder v) (oddOrder u * h) (oddOrder u * c)
        split = CRT.split h c order

    -- Removing an odd square does not change the phase index modulo
    -- two: (2t+1)^2(2s+1) = 2(s+2t(t+1)(2s+1))+1.
    oddSquareIndex : Nat → Nat → Nat
    oddSquareIndex t s = s + 2 * (t * suc t * oddOrder s)

    oddSquareOrder : ∀ t s →
      oddOrder t * (oddOrder t * oddOrder s) ≡ oddOrder (oddSquareIndex t s)
    oddSquareOrder t s = natSolve 2 (λ t s →
      (conN 1 :+N conN 2 :*N t) :*N
        ((conN 1 :+N conN 2 :*N t) :*N (conN 1 :+N conN 2 :*N s)) :=N
      conN 1 :+N conN 2 :*N (s :+N conN 2 :*N
        (t :*N (t :+N conN 1) :*N (conN 1 :+N conN 2 :*N s))))
      refl t s

    localOddSquarePhase : ∀ t s h′ c →
      M₀ ≡ (oddOrder t * (oddOrder t * oddOrder s)) * suc h′ →
      Cp.Coprime (oddOrder t) c →
      localGauss (oddOrder s) ((oddOrder t * oddOrder t) * suc h′) c ≡
        oddPhaseRoot s *R star
          (localGauss (oddOrder s) ((oddOrder t * oddOrder t) * suc h′) c) →
      localGauss (oddOrder t * (oddOrder t * oddOrder s)) (suc h′) c ≡
        oddPhaseRoot (oddSquareIndex t s) *R
          star (localGauss (oddOrder t * (oddOrder t * oddOrder s)) (suc h′) c)
    localOddSquarePhase t s h′ c order cp lower =
      trans reduction
        (trans (phaseScale (natQ (oddOrder t)) (oddPhaseRoot s) y lower)
          (trans (cong (_*R star (scalar (natQ (oddOrder t)) *R y))
            (sym (oddPhaseEvenShift s (t * suc t * oddOrder s))))
            (cong (λ z′ → oddPhaseRoot (oddSquareIndex t s) *R star z′) (sym reduction))))
      where
        y = localGauss (oddOrder s) ((oddOrder t * oddOrder t) * suc h′) c
        reduction = oddSquareReduction t (2 * s) h′ c order cp

    localOddOnePhase : ∀ h c → localGauss 1 h c ≡
      oddPhaseRoot zero *R star (localGauss 1 h c)
    localOddOnePhase h c =
      trans base (sym (trans (cong₂ _*R_ phaseZero (cong star base))
        (trans (D.mulLeft (star one)) (starScalar 1ℚ))))
      where
        base : localGauss 1 h c ≡ one
        base = trans (D.Characters.end zero (λ x → P.rootPowerR (h * c * (x * x))))
          (trans (D.addLeft _) (cong P.rootPowerR (*-zeroʳ (h * c))))
        phaseZero : oddPhaseRoot zero ≡ one
        phaseZero = cong P.rootPowerR (*-zeroʳ L)

    -- Literal positive and negative square-residue multisets.
    -- The uniform odd-prime theorem is an arithmetic statement on
    -- these lists, independent of h,c and the parent carrier.
    module PrimeHistogram (t : Nat) where
      p = oddOrder t
      residues : List Nat
      residues = map Fin.toℕ (allFin p)

      plusIndex : Nat → Nat
      plusIndex x = modAt (2 * t) (x * x)

      minusIndex : Nat → Nat
      minusIndex x = modAt (2 * t) ((2 * t) * (x * x))

      positive negative : List Nat
      positive = map plusIndex residues
      negative = map minusIndex residues

      EvenHistogram : Set
      EvenHistogram = positive Perm.↭ negative

      OddHistogram : Set
      OddHistogram = (positive ++ negative) Perm.↭ (residues ++ residues)

      evenHistogram? : Dec EvenHistogram
      evenHistogram? = Reindex.permutationDecision _≟_ positive negative

      oddHistogram? : Dec OddHistogram
      oddHistogram? = Reindex.permutationDecision _≟_
        (positive ++ negative) (residues ++ residues)

      -- The finite decider refuses rather than asserting a missing
      -- universal prime theorem. No equality of carrier values is
      -- supplied by the certificate.
      data Histogram : Set where
        evenH : ∀ k → t ≡ 2 * k → EvenHistogram → Histogram
        oddH : ∀ k → t ≡ suc (2 * k) → OddHistogram → Histogram

      histogram? : Maybe Histogram
      histogram? with parityWitness t
      ... | inj₁ (k , eq) with evenHistogram?
      ...   | yes perm = just (evenH k eq perm)
      ...   | no _ = nothing
      histogram? | inj₂ (k , eq) with oddHistogram?
      ...   | yes perm = just (oddH k eq perm)
      ...   | no _ = nothing

      -- Completeness of the literal decider, conditional on the two
      -- arithmetic parity cases, with no proof-irrelevance assumption.
      histogramComplete : (∀ k → t ≡ 2 * k → EvenHistogram) →
        (∀ k → t ≡ suc (2 * k) → OddHistogram) →
        Σ Histogram (λ h → histogram? ≡ just h)
      histogramComplete even odd with parityWitness t
      ... | inj₁ (k , eq) with evenHistogram?
      ...   | yes perm = evenH k eq perm , refl
      ...   | no apart = ⊥-elim (apart (even k eq))
      histogramComplete even odd | inj₂ (k , eq) with oddHistogram?
      ...   | yes perm = oddH k eq perm , refl
      ...   | no apart = ⊥-elim (apart (odd k eq))

      -- Actual native residue enumeration is unique and exhaustive.
      residuesUnique : Unique.Unique residues
      residuesUnique = UniqueP.map⁺ FinP.toℕ-injective (UniqueP.allFin⁺ p)

      residueMember : ∀ r → r < p → r ∈ residues
      residueMember r bound =
        subst (_∈ residues) (FinP.toℕ-fromℕ< bound)
          (MemP.∈-map⁺ Fin.toℕ (MemP.∈-allFin (Fin.fromℕ< bound)))

      -- A lower-half representative of every bounded residue.
      -- The witness retains the actual square, not only membership
      -- of a separately supplied quotient.
      halfRepresentative : ∀ x → x < p →
        Σ Nat (λ y → (y ≤ t) × (plusIndex x ≡ plusIndex y))
      halfRepresentative x bound with x ≤? t
      ... | yes lower = x , lower , refl
      ... | no upper = (p ∸ x) , lower , squareAntipodal (2 * t) x (p ∸ x) sum
        where
          sum : x + (p ∸ x) ≡ p
          sum = trans (+-comm x (p ∸ x)) (m∸n+n≡m (<⇒≤ bound))
          lower : p ∸ x ≤ t
          lower = subst (p ∸ x ≤_) exact
            (∸-monoʳ-≤ p (≰⇒> upper))
            where
              exact : p ∸ suc t ≡ t
              exact = trans (cong (_∸ suc t) shape) (m+n∸n≡m t (suc t))
              shape : p ≡ t + suc t
              shape = trans (cong suc (cong (t +_) (*-identityˡ t)))
                (sym (+-suc t t))

      halfResidues : List Nat
      halfResidues = map Fin.toℕ (allFin (suc t))

      halfSquareImage : List Nat
      halfSquareImage = map plusIndex halfResidues

      halfResiduesUnique : Unique.Unique halfResidues
      halfResiduesUnique = UniqueP.map⁺ FinP.toℕ-injective (UniqueP.allFin⁺ (suc t))

      halfImageUnique : Prime.Prime p → Unique.Unique halfSquareImage
      halfImageUnique pr = subst Unique.Unique
        (sym (LP.map-compose (allFin (suc t))))
        (UniqueP.map⁺ (λ {a} {b} eq →
          FinP.toℕ-injective (halfSquareInjective t (Fin.toℕ a) (Fin.toℕ b)
            pr (predLe (FinP.toℕ<n a)) (predLe (FinP.toℕ<n b)) eq))
          (UniqueP.allFin⁺ (suc t)))


      -- Reuse the canonical governed-square owner, with actual bounded
      -- residue input and the already constructed half representative.
      -- The bottom path is the original square index, not a new observer.
      halfChart : Fin.Fin p → Fin.Fin (suc t)
      halfChart x with halfRepresentative (Fin.toℕ x) (FinP.toℕ<n x)
      ... | y , bound , same = Fin.fromℕ< (s≤s bound)

      halfChartCommutes : ∀ x →
        plusIndex (Fin.toℕ (halfChart x)) ≡ plusIndex (Fin.toℕ x)
      halfChartCommutes x with halfRepresentative (Fin.toℕ x) (FinP.toℕ<n x)
      ... | y , bound , same =
        trans (cong plusIndex (FinP.toℕ-fromℕ< (s≤s bound))) (sym same)

      squareChart : G.GovernedSquare
      squareChart = record
        { A = Fin.Fin p
        ; B = Fin.Fin (suc t)
        ; C = Nat
        ; D = Nat
        ; top = halfChart
        ; left = Fin.toℕ
        ; right = λ y → plusIndex (Fin.toℕ y)
        ; bottom = plusIndex
        ; Commutes = λ x → plusIndex (Fin.toℕ (halfChart x)) ≡ plusIndex (Fin.toℕ x)
        ; Residual = λ x → Fin.Fin p
        ; comparisonNeverMeansTruth = ChartBool.true
        ; residualPromotesTruth = ChartBool.false
        }

      squareChartWitness : G.CommutingSquareWitness squareChart
      squareChartWitness = G.commutingSquareWitness halfChartCommutes

      squareChartBoundary : G.CanonicalGovernanceBoundary squareChart
      squareChartBoundary = G.canonicalGovernanceBoundary refl refl

      -- Reverse path: equality of square observations determines the
      -- exact same lower representative, by prime half-injectivity.
      halfChartReflects : Prime.Prime p → ∀ x y →
        plusIndex (Fin.toℕ x) ≡ plusIndex (Fin.toℕ y) →
        halfChart x ≡ halfChart y
      halfChartReflects pr x y same = FinP.toℕ-injective
        (halfSquareInjective t _ _ pr
          (predLe (FinP.toℕ<n (halfChart x)))
          (predLe (FinP.toℕ<n (halfChart y)))
          (trans (halfChartCommutes x) (trans same (sym (halfChartCommutes y)))))

      halfChartPreserves : ∀ x y → halfChart x ≡ halfChart y →
        plusIndex (Fin.toℕ x) ≡ plusIndex (Fin.toℕ y)
      halfChartPreserves x y same = trans (sym (halfChartCommutes x))
        (trans (cong (λ k → plusIndex (Fin.toℕ k)) same) (halfChartCommutes y))

      -- Every downstream weighted observer follows the same square.
      halfChartConsumer : ∀ {Y : Set} (observe : Nat → Y) x →
        observe (plusIndex (Fin.toℕ (halfChart x))) ≡
        observe (plusIndex (Fin.toℕ x))
      halfChartConsumer observe x = cong observe (G.commutes squareChartWitness x)

      -- A genuine cube: representative reduction, square observation,
      -- and arbitrary downstream observation. The upper/lower square
      -- faces use the same native halfChart; no orientation recovery
      -- is inferred from a commuting endpoint.
      observerCube : ∀ {Y : Set} → (Nat → Y) → Cube.Cube
      observerCube {Y} observe = record
        { A = Fin.Fin p ; B = Fin.Fin (suc t)
        ; C = Nat ; D = Nat
        ; E = Fin.Fin p ; F = Fin.Fin (suc t)
        ; H = Y ; I = Y
        ; x00 = halfChart ; x10 = plusIndex
        ; x01 = halfChart ; x11 = λ y → y
        ; y00 = Fin.toℕ ; y10 = λ y → plusIndex (Fin.toℕ y)
        ; y01 = λ x → observe (plusIndex (Fin.toℕ x))
        ; y11 = λ y → observe (plusIndex (Fin.toℕ y))
        ; z00 = λ x → x ; z10 = λ y → y
        ; z01 = λ x → observe (plusIndex x)
        ; z11 = observe
        }

      observerFaces : ∀ {Y : Set} (observe : Nat → Y) →
        Cube.Faces (observerCube observe)
      observerFaces observe = record
        { Rxy0 = λ x → Fin.Fin p ; Rxz0 = λ x → Fin.Fin p
        ; Ryz0 = λ x → Fin.Fin p ; Rxy1 = λ x → Fin.Fin p
        ; Rxz1 = λ x → Nat ; Ryz1 = λ x → Fin.Fin (suc t)
        }

      observerExactFaces : ∀ {Y : Set} (observe : Nat → Y) →
        Cube.ExactFaces (observerCube observe) (observerFaces observe)
      observerExactFaces observe = record
        { pxy0 = squareChartWitnessForFace
        ; pxz0 = G.commutingSquareWitness (λ x → refl)
        ; pyz0 = G.commutingSquareWitness (λ x → refl)
        ; pxy1 = G.commutingSquareWitness (halfChartConsumer observe)
        ; pxz1 = G.commutingSquareWitness (λ x → refl)
        ; pyz1 = G.commutingSquareWitness (λ x → refl)
        }
        where
          squareChartWitnessForFace =
            G.commutingSquareWitness halfChartCommutes

      observerAllPaths : ∀ {Y : Set} (observe : Nat → Y) x →
        Cube.xyz (observerCube observe) x ≡ Cube.zyx (observerCube observe) x
      observerAllPaths observe x =
        Cube.xyz-zyx (observerExactFaces observe) x

      -- Split the literal allFin enumeration into zero and two
      -- nonzero sheets. The upper sheet is the reflected lower
      -- sheet, in reverse order. No prime hypothesis is required.
      lowerSheet : List Nat
      lowerSheet = map (λ i → suc (Fin.toℕ i)) (allFin t)

      upperSheet : List Nat
      upperSheet = map (p ∸_) lowerSheet

      pointedSheets : List Nat
      pointedSheets = zero ∷ (lowerSheet ++ upperSheet)

      lowerSheetBound : ∀ i : Fin.Fin t → suc (Fin.toℕ i) ≤ t
      lowerSheetBound i = FinP.toℕ<n i

      twiceIndex : 2 * t ≡ t + t
      twiceIndex = cong (t +_) (*-identityˡ t)

      halfBelowConductor : t < p
      halfBelowConductor = s≤s
        (subst (t ≤_) (sym twiceIndex) (m≤m+n t t))

      lowerSheetSmall : ∀ i : Fin.Fin t → suc (Fin.toℕ i) < p
      lowerSheetSmall i = ≤-<-trans (lowerSheetBound i) halfBelowConductor

      upperSheetPositive : ∀ i : Fin.Fin t → 0 < p ∸ suc (Fin.toℕ i)
      upperSheetPositive i = m<n⇒0<n∸m (lowerSheetSmall i)

      sheetPairSum : ∀ i : Fin.Fin t →
        suc (Fin.toℕ i) + (p ∸ suc (Fin.toℕ i)) ≡ p
      sheetPairSum i =
        trans (+-comm _ _) (m∸n+n≡m (<⇒≤ (lowerSheetSmall i)))

      sheetSquareAgreement : ∀ i : Fin.Fin t →
        plusIndex (suc (Fin.toℕ i)) ≡
        plusIndex (p ∸ suc (Fin.toℕ i))
      sheetSquareAgreement i = squareAntipodal (2 * t) _ _ (sheetPairSum i)

      -- Exact cardinality of the pointed chart, independent of its
      -- enumeration permutation (which still needs uniqueness).
      pointedSheetsLength : length pointedSheets ≡ p
      pointedSheetsLength = cong suc
        (trans (appendLength lowerSheet upperSheet)
          (trans (cong₂ _+_ lowerLength upperLength) (sym twiceIndex)))
        where
          lowerLength : length lowerSheet ≡ t
          lowerLength = trans (LP.length-map _ (allFin t)) (lengthAllFin t)
          upperLength : length upperSheet ≡ t
          upperLength = trans (LP.length-map _ lowerSheet) lowerLength

      -- Every weighted downstream observer agrees on opposite sheets.
      -- This is the actual pointwise transport used by the fold.
      pairedSheetFold : (f : Nat → Nat) →
        Reindex.foldNat (λ x → f (plusIndex x)) lowerSheet ≡
        Reindex.foldNat (λ x → f (plusIndex x)) upperSheet
      pairedSheetFold f =
        trans (Reindex.foldMap (λ x → f (plusIndex x))
          (λ i → suc (Fin.toℕ i)) (allFin t))
          (trans (Reindex.foldPointwise _ _ (allFin t)
            (λ i → cong f (sheetSquareAgreement i)))
            (trans (sym (Reindex.foldMap
              (λ x → f (plusIndex (p ∸ x)))
              (λ i → suc (Fin.toℕ i)) (allFin t)))
              (sym (Reindex.foldMap (λ x → f (plusIndex x))
                (p ∸_) lowerSheet))))

      -- Boundedness and separation of the actual two sheets.
      lowerMemberBound : ∀ {x} → x ∈ lowerSheet → (0 < x) × (x ≤ t)
      lowerMemberBound mem with Reindex.mapMemberBack
        (λ i → suc (Fin.toℕ i)) (allFin t) mem
      ... | i , member , refl = s≤s z≤n , lowerSheetBound i

      upperMemberBound : ∀ {x} → x ∈ upperSheet → (t < x) × (x < p)
      upperMemberBound mem with Reindex.mapMemberBack (p ∸_) lowerSheet mem
      ... | y , member , refl with lowerMemberBound member
      ...   | positive , lower = upper , small
        where
          yBound : y < p
          yBound = ≤-<-trans lower halfBelowConductor
          pair : (p ∸ y) + y ≡ p
          pair = m∸n+n≡m (<⇒≤ yBound)
          upper : t < p ∸ y
          upper with p ∸ y ≤? t
          ... | no apart = ≰⇒> apart
          ... | yes le = ⊥-elim (<⇒≱ (s≤s (≤-refl {2 * t}))
            (subst (_≤ 2 * t) pair
              (subst ((p ∸ y) + y ≤_) (sym twiceIndex) (+-mono-≤ le lower))))
          small : p ∸ y < p
          small = subst (p ∸ y <_) pair (m<m+n (p ∸ y) positive)

      lowerUnique : Unique.Unique lowerSheet
      lowerUnique = UniqueP.map⁺
        (λ eq → FinP.toℕ-injective (suc-injective eq)) (UniqueP.allFin⁺ t)

      -- Use bounded subtraction cancellation at actual members,
      -- rather than requiring subtraction to be globally injective.
      upperInjectiveOnLower : ∀ {x y} → x ∈ lowerSheet → y ∈ lowerSheet →
        p ∸ x ≡ p ∸ y → x ≡ y
      upperInjectiveOnLower {x} {y} mx my eq =
        +-cancelˡ-≡ (p ∸ x)
          (trans (m∸n+n≡m (<⇒≤ (≤-<-trans (proj₂ (lowerMemberBound mx)) halfBelowConductor)))
            (trans (sym (m∸n+n≡m (<⇒≤ (≤-<-trans (proj₂ (lowerMemberBound my)) halfBelowConductor))))
              (cong (_+ y) (sym eq))))

      lowerUpperApart : ∀ {x} → x ∈ lowerSheet → x ∈ upperSheet → ⊥
      lowerUpperApart l u = <⇒≱ (proj₁ (upperMemberBound u)) (proj₂ (lowerMemberBound l))

      pointedBound : ∀ {x} → x ∈ pointedSheets → x < p
      pointedBound (Any.here refl) = s≤s z≤n
      pointedBound (Any.there mem) with Reindex.appendMemberSplit lowerSheet upperSheet mem
      ... | inj₁ l = ≤-<-trans (proj₂ (lowerMemberBound l)) halfBelowConductor
      ... | inj₂ u = proj₂ (upperMemberBound u)

      pointedUniqueFromUpper : Unique.Unique upperSheet → Unique.Unique pointedSheets
      pointedUniqueFromUpper uniqueU = AllPairs._∷_
        (Reindex.allFromMembers (lowerSheet ++ upperSheet) centreApart)
        (Reindex.uniqueAppendSeparated lowerSheet upperSheet lowerUnique uniqueU lowerUpperApart)
        where
          centreApart : ∀ {x} → x ∈ (lowerSheet ++ upperSheet) → zero ≢ x
          centreApart mem refl with Reindex.appendMemberSplit lowerSheet upperSheet mem
          ... | inj₁ l = <-irrefl refl (proj₁ (lowerMemberBound l))
          ... | inj₂ u = <⇒≱ (proj₁ (upperMemberBound u)) z≤n

      pointedPermutationFromUpper : Unique.Unique upperSheet → pointedSheets Perm.↭ residues
      pointedPermutationFromUpper uniqueU =
        Reindex.subsetSameLengthToPermutation (pointedUniqueFromUpper uniqueU)
          (trans pointedSheetsLength
            (sym (trans (LP.length-map Fin.toℕ (allFin p)) (lengthAllFin p))))
          (λ mem → residueMember _ (pointedBound mem))

      pointedWeighted : Unique.Unique upperSheet → (f : Nat → Nat) →
        Reindex.foldNat f positive ≡
        f (plusIndex zero) + (Reindex.foldNat (λ x → f (plusIndex x)) lowerSheet +
          Reindex.foldNat (λ x → f (plusIndex x)) lowerSheet)
      pointedWeighted uniqueU f =
        trans (Reindex.foldMap f plusIndex residues)
          (trans (Reindex.foldPermutationInvariant (λ x → f (plusIndex x))
            (Perm.↭-sym (pointedPermutationFromUpper uniqueU)))
            (cong (f (plusIndex zero) +_)
              (trans (Reindex.foldAppend (λ x → f (plusIndex x)) lowerSheet upperSheet)
                (cong (Reindex.foldNat (λ x → f (plusIndex x)) lowerSheet +_)
                  (sym (pairedSheetFold f))))))

      upperUnique : Unique.Unique upperSheet
      upperUnique = Reindex.uniqueMapOnMembers (p ∸_) lowerSheet
        lowerUnique upperInjectiveOnLower

      pointedPermutation : pointedSheets Perm.↭ residues
      pointedPermutation = pointedPermutationFromUpper upperUnique

      pointedWeightedExact : (f : Nat → Nat) →
        Reindex.foldNat f positive ≡
        f (plusIndex zero) + (Reindex.foldNat (λ x → f (plusIndex x)) lowerSheet +
          Reindex.foldNat (λ x → f (plusIndex x)) lowerSheet)
      pointedWeightedExact = pointedWeighted upperUnique

      pointedCountExact : ∀ r →
        Reindex.countNat _≟_ r positive ≡
        Reindex.indicator _≟_ r (plusIndex zero) +
          (Reindex.foldNat (λ x → Reindex.indicator _≟_ r (plusIndex x)) lowerSheet +
           Reindex.foldNat (λ x → Reindex.indicator _≟_ r (plusIndex x)) lowerSheet)
      pointedCountExact r = pointedWeightedExact (Reindex.indicator _≟_ r)

      -- A nonzero prime scalar is an injective endomorphism of the
      -- original finite residue enumeration. Equal cardinality pays
      -- surjectivity as a permutation, not an independent inverse oracle.
      scalarChart : Nat → Fin.Fin p → Fin.Fin p
      scalarChart c x = Fin.fromℕ< (DM.m%n<n (c * Fin.toℕ x) p)

      scalarChartValue : ∀ c x →
        Fin.toℕ (scalarChart c x) ≡ modAt (2 * t) (c * Fin.toℕ x)
      scalarChartValue c x = FinP.toℕ-fromℕ< (DM.m%n<n (c * Fin.toℕ x) p)

      scalarChartInjective : ∀ c → Cp.Coprime p c → ∀ {x y} →
        scalarChart c x ≡ scalarChart c y → x ≡ y
      scalarChartInjective c cp {x} {y} eq =
        FinP.toℕ-injective (coprimeScaledInjective (2 * t) c
          (Fin.toℕ x) (Fin.toℕ y) cp (FinP.toℕ<n x) (FinP.toℕ<n y)
          (trans (sym (scalarChartValue c x))
            (trans (cong Fin.toℕ eq) (scalarChartValue c y))))

      scalarPermutation : ∀ c → Cp.Coprime p c →
        map (scalarChart c) (allFin p) Perm.↭ allFin p
      scalarPermutation c cp = Reindex.subsetSameLengthToPermutation
        (UniqueP.map⁺ (scalarChartInjective c cp) (UniqueP.allFin⁺ p))
        (LP.length-map (scalarChart c) (allFin p))
        (λ {x} mem → MemP.∈-allFin x)

      scalarWeighted : ∀ c → Cp.Coprime p c → (f : Fin.Fin p → Nat) →
        Reindex.foldNat (λ x → f (scalarChart c x)) (allFin p) ≡
        Reindex.foldNat f (allFin p)
      scalarWeighted c cp f =
        Reindex.mappedPermutationPreservesFold f (scalarChart c)
          (allFin p) (scalarPermutation c cp)

      -- Surjectivity is extracted from the actual finite permutation.
      scalarPreimage : ∀ c → Cp.Coprime p c → (y : Fin.Fin p) →
        Σ (Fin.Fin p) (λ x → scalarChart c x ≡ y)
      scalarPreimage c cp y with Reindex.mapMemberBack (scalarChart c) (allFin p)
        (PermP.∈-resp-↭ (Perm.↭-sym (scalarPermutation c cp)) (MemP.∈-allFin y))
      ... | x , member , eq = x , sym eq

      inverseWitness : ∀ c → Cp.Coprime p c → 1 < p →
        Σ Nat (λ x → (x < p) × (modAt (2 * t) (c * x) ≡ 1))
      inverseWitness c cp large with scalarPreimage c cp (Fin.fromℕ< large)
      ... | x , eq = Fin.toℕ x , FinP.toℕ<n x ,
        trans (sym (scalarChartValue c x))
          (trans (cong Fin.toℕ eq) (FinP.toℕ-fromℕ< large))

      inverseUnique : ∀ c x y → Cp.Coprime p c → x < p → y < p →
        modAt (2 * t) (c * x) ≡ 1 →
        modAt (2 * t) (c * y) ≡ 1 → x ≡ y
      inverseUnique c x y cp xb yb left right =
        coprimeScaledInjective (2 * t) c x y cp xb yb (trans left (sym right))

      -- Squaring an inverse gives the inverse of the original square.
      -- This identity is on the literal natural residue carrier.
      squareInverseProduct : ∀ x y → 1 < p →
        modAt (2 * t) (x * y) ≡ 1 →
        modAt (2 * t) (plusIndex x * plusIndex y) ≡ 1
      squareInverseProduct x y large inv =
        trans (modMulCong (2 * t) (plusIndex x) (x * x)
          (plusIndex y) (y * y)
          (DM.m<n⇒m%n≡m (DM.m%n<n (x * x) p))
          (DM.m<n⇒m%n≡m (DM.m%n<n (y * y) p)))
          (trans (cong (modAt (2 * t)) (natSolve 2 (λ a b →
            (a :*N a) :*N (b :*N b) :=N (a :*N b) :*N (a :*N b))
            refl x y))
            (trans (modMulCong (2 * t) (x * y) 1 (x * y) 1
              (trans inv (sym (DM.m<n⇒m%n≡m large)))
              (trans inv (sym (DM.m<n⇒m%n≡m large))))
              (DM.m<n⇒m%n≡m large)))

      squareInverseWitness : ∀ x → Cp.Coprime p x → 1 < p →
        Σ Nat (λ y → (y < p) ×
          (modAt (2 * t) (plusIndex x * plusIndex y) ≡ 1))
      squareInverseWitness x cp large with inverseWitness x cp large
      ... | y , bound , inv = y , bound , squareInverseProduct x y large inv

      -- The actual inverse of a square has a canonical half witness.
      squareInverseHalfWitness : ∀ x → Cp.Coprime p x → 1 < p →
        Σ Nat (λ y → (y ≤ t) ×
          (modAt (2 * t) (plusIndex x * plusIndex y) ≡ 1))
      squareInverseHalfWitness x cp large with squareInverseWitness x cp large
      ... | y , bound , inv with halfRepresentative y bound
      ...   | z , lower , same = z , lower ,
        trans (cong (λ v → modAt (2 * t) (plusIndex x * v)) (sym same)) inv

      -- Self-inverse residues are exactly the two poles, by the
      -- already constructed square fibre theorem at the unit.
      selfInversePoles : Prime.Prime p → 1 < p → ∀ x → x < p →
        modAt (2 * t) (x * x) ≡ 1 →
        (x ≡ 1) ⊎ (x + 1 ≡ p)
      selfInversePoles prime large x bound eq =
        primeSquareFibre (2 * t) x 1 prime bound large
          (trans eq (sym (DM.m<n⇒m%n≡m large)))

      -- Native total inverse, admitted only on the bounded nonzero
      -- carrier. No proof of global invertibility is required.
      module PrimeInverse (pr : Prime.Prime p) (large : 1 < p) where
        inverse : Nat → Nat
        inverse x with x ≟ zero | x <? p
        ... | yes _ | _ = zero
        ... | no nz | no _ = zero
        ... | no nz | yes bound =
          proj₁ (inverseWitness x
            (primeBoundedCoprime p x pr (m≢0⇒0<m nz) bound) large)

        inverseLaw : ∀ x → 0 < x → x < p →
          (inverse x < p) × (modAt (2 * t) (x * inverse x) ≡ 1)
        inverseLaw x positive bound with x ≟ zero | x <? p
        ... | yes eq | _ = ⊥-elim (<-irrefl eq positive)
        ... | no nz | no apart = ⊥-elim (apart bound)
        ... | no nz | yes xb =
          proj₂ (inverseWitness x
            (primeBoundedCoprime p x pr (m≢0⇒0<m nz) xb) large)

        productNonzeroRight : ∀ x y →
          modAt (2 * t) (x * y) ≡ 1 → 0 < y
        productNonzeroRight x zero eq =
          ⊥-elim (zero≢suc (trans (sym (cong (modAt (2 * t)) (*-zeroʳ x))) eq))
        productNonzeroRight x (suc y) eq = s≤s z≤n

        inversePositive : ∀ x → 0 < x → x < p → 0 < inverse x
        inversePositive x positive bound =
          productNonzeroRight x (inverse x) (proj₂ (inverseLaw x positive bound))

        inverseInvolutive : ∀ x → 0 < x → x < p → inverse (inverse x) ≡ x
        inverseInvolutive x positive bound =
          inverseUnique (inverse x) (inverse (inverse x)) x
            (primeBoundedCoprime p (inverse x) pr positiveInv boundInv)
            (proj₁ (inverseLaw (inverse x) positiveInv boundInv)) bound
            (proj₂ (inverseLaw (inverse x) positiveInv boundInv))
            (trans (cong (modAt (2 * t)) (*-comm (inverse x) x))
              (proj₂ (inverseLaw x positive bound)))
          where
            positiveInv = inversePositive x positive bound
            boundInv = proj₁ (inverseLaw x positive bound)

        squareImage : List Nat
        squareImage = map plusIndex lowerSheet

        squareImageLength : length squareImage ≡ t
        squareImageLength = trans (LP.length-map plusIndex lowerSheet)
          (trans (LP.length-map _ (allFin t)) (lengthAllFin t))

        squareImageUnique : Unique.Unique squareImage
        squareImageUnique = Reindex.uniqueMapOnMembers plusIndex lowerSheet
          lowerUnique (λ {x} {y} mx my →
            halfSquareInjective t x y pr
              (proj₂ (lowerMemberBound mx)) (proj₂ (lowerMemberBound my)))

        squareNonzero : ∀ x → 0 < x → x < p → 0 < plusIndex x
        squareNonzero x positive bound with plusIndex x ≟ zero
        ... | no nz = m≢0⇒0<m nz
        ... | yes eq with primeSquareFibre (2 * t) x zero pr bound
          (s≤s z≤n) eq
        ...   | inj₁ same = ⊥-elim (<-irrefl same positive)
        ...   | inj₂ sum = ⊥-elim (<-irrefl (trans (sym (+-identityʳ x)) sum) bound)

        imageBounds : ∀ {x} → x ∈ squareImage → (0 < x) × (x < p)
        imageBounds mem with Reindex.mapMemberBack plusIndex lowerSheet mem
        ... | y , member , refl =
          squareNonzero y (proj₁ (lowerMemberBound member))
            (≤-<-trans (proj₂ (lowerMemberBound member)) halfBelowConductor) ,
          DM.m%n<n (y * y) p

        lowerMember : ∀ x → 0 < x → x ≤ t → x ∈ lowerSheet
        lowerMember zero () bound
        lowerMember (suc x) positive bound =
          subst (_∈ lowerSheet) (cong suc (FinP.toℕ-fromℕ< bound))
            (MemP.∈-map⁺ (λ i → suc (Fin.toℕ i))
              (MemP.∈-allFin (Fin.fromℕ< bound)))

        inverseImageClosed : ∀ {x} → x ∈ squareImage → inverse x ∈ squareImage
        inverseImageClosed mem with Reindex.mapMemberBack plusIndex lowerSheet mem
        ... | y , member , refl with squareInverseHalfWitness y
          (primeBoundedCoprime p y pr (proj₁ (lowerMemberBound member))
            (≤-<-trans (proj₂ (lowerMemberBound member)) halfBelowConductor)) large
        ...   | z , lower , product =
          subst (_∈ squareImage) (sym same)
            (MemP.∈-map⁺ plusIndex (lowerMember z positiveZ lower))
          where
            positiveZ : 0 < z
            positiveZ with z ≟ zero
            ... | no nz = m≢0⇒0<m nz
            ... | yes refl = productNonzeroRight (plusIndex y) zero product
            bounds = imageBounds (MemP.∈-map⁺ plusIndex member)
            same : inverse (plusIndex y) ≡ plusIndex z
            same = inverseUnique (plusIndex y) (inverse (plusIndex y)) (plusIndex z)
              (primeBoundedCoprime p (plusIndex y) pr (proj₁ bounds) (proj₂ bounds))
              (proj₁ (inverseLaw (plusIndex y) (proj₁ bounds) (proj₂ bounds)))
              (DM.m%n<n (z * z) p)
              (proj₂ (inverseLaw (plusIndex y) (proj₁ bounds) (proj₂ bounds))) product

        imageInvolutive : ∀ {x} → x ∈ squareImage → inverse (inverse x) ≡ x
        imageInvolutive {x} mem =
          inverseInvolutive x (proj₁ (imageBounds mem)) (proj₂ (imageBounds mem))

        fixedPole : ∀ {x} → x ∈ squareImage → inverse x ≡ x →
          (x ≡ 1) ⊎ (x + 1 ≡ p)
        fixedPole {x} mem fixed = selfInversePoles pr large x (proj₂ bounds)
          (trans (cong (λ y → modAt (2 * t) (x * y)) (sym fixed))
            (proj₂ (inverseLaw x (proj₁ bounds) (proj₂ bounds))))
          where bounds = imageBounds mem

        -- Remove the unit, and optionally its antipode, from the
        -- actual image list. Both are fixed by the same inverse.
        unitMember : 1 ≤ t → 1 ∈ squareImage
        unitMember lower =
          subst (_∈ squareImage) (DM.m<n⇒m%n≡m large)
            (MemP.∈-map⁺ plusIndex (lowerMember 1 (s≤s z≤n) lower))

        unitFixed : inverse 1 ≡ 1
        unitFixed = inverseUnique 1 (inverse 1) 1
          (primeBoundedCoprime p 1 pr (s≤s z≤n) large)
          (proj₁ (inverseLaw 1 (s≤s z≤n) large)) large
          (proj₂ (inverseLaw 1 (s≤s z≤n) large))
          (DM.m<n⇒m%n≡m large)

        poleFixed : ∀ x → 0 < x → x < p →
          modAt (2 * t) (x * x) ≡ 1 → inverse x ≡ x
        poleFixed x positive bound self =
          inverseUnique x (inverse x) x
            (primeBoundedCoprime p x pr positive bound)
            (proj₁ (inverseLaw x positive bound)) bound
            (proj₂ (inverseLaw x positive bound)) self

        -- A single fixed point leaves an even remainder.
        onlyUnitParity : (lower : 1 ≤ t) →
          (∀ {x} → x ∈ squareImage → x + 1 ≢ p) →
          Σ Nat (λ k → t ≡ suc (k + k))
        onlyUnitParity lower noAntipode =
          finish (Reindex.InvolutionPairs.evenCardinality inverse remainder
            (Reindex.removeAtUnique squareImageUnique selected)
            (Reindex.fixedRemovalClosed inverse selected squareImageUnique
              inverseImageClosed imageInvolutive unitFixed)
            (λ mem → imageInvolutive (Reindex.removeAtMemberOriginal selected mem))
            free)
          where
            selected = unitMember lower
            remainder = Reindex.removeAt selected
            free : ∀ {x} → x ∈ remainder → inverse x ≢ x
            free mem fixed with fixedPole (Reindex.removeAtMemberOriginal selected mem) fixed
            ... | inj₁ eq = Reindex.remainderMemberDifferent squareImageUnique selected mem eq
            ... | inj₂ eq = noAntipode (Reindex.removeAtMemberOriginal selected mem) eq
            finish : Σ Nat (λ k → length remainder ≡ k + k) →
              Σ Nat (λ k → t ≡ suc (k + k))
            finish (k , eq) = k , trans (sym squareImageLength)
              (trans (Reindex.removeAtLength selected) (cong suc eq))

        -- Two known distinct fixed points leave an even remainder.
        twoPoleParity : (lower : 1 ≤ t) → ∀ a →
          (mem : a ∈ squareImage) → a ≢ 1 → a + 1 ≡ p →
          inverse a ≡ a → Σ Nat (λ k → t ≡ suc (suc (k + k)))
        twoPoleParity lower a mem apart pole fixed =
          finish (Reindex.InvolutionPairs.evenCardinality inverse remainder
            (Reindex.removeAtUnique uniqueTail selectedA)
            (Reindex.fixedRemovalClosed inverse selectedA uniqueTail
              tailClosed tailInv fixed)
            (λ m → tailInv (Reindex.removeAtMemberOriginal selectedA m))
            free)
          where
            selected = unitMember lower
            tail = Reindex.removeAt selected
            uniqueTail = Reindex.removeAtUnique squareImageUnique selected
            selectedA : a ∈ tail
            selectedA = Reindex.otherMemberSurvivesRemoval selected mem apart
            remainder = Reindex.removeAt selectedA
            tailClosed : ∀ {x} → x ∈ tail → inverse x ∈ tail
            tailClosed = Reindex.fixedRemovalClosed inverse selected squareImageUnique
              inverseImageClosed imageInvolutive unitFixed
            tailInv : ∀ {x} → x ∈ tail → inverse (inverse x) ≡ x
            tailInv m = imageInvolutive (Reindex.removeAtMemberOriginal selected m)
            free : ∀ {x} → x ∈ remainder → inverse x ≢ x
            free m eq with fixedPole (Reindex.removeAtMemberOriginal selected
              (Reindex.removeAtMemberOriginal selectedA m)) eq
            ... | inj₁ one = Reindex.remainderMemberDifferent squareImageUnique selected
              (Reindex.removeAtMemberOriginal selectedA m) one
            ... | inj₂ other = Reindex.remainderMemberDifferent uniqueTail selectedA m
              (+-cancelʳ-≡ 1 (trans other (sym pole)))
            finish : Σ Nat (λ k → length remainder ≡ k + k) →
              Σ Nat (λ k → t ≡ suc (suc (k + k)))
            finish (k , eq) = k , trans (sym squareImageLength)
              (trans (Reindex.removeAtLength selected)
                (cong suc (trans (Reindex.removeAtLength selectedA) (cong suc eq))))

        -- Supplementary law on the actual square image, in both directions.
        negativeUnitBound : 2 * t < p
        negativeUnitBound = s≤s ≤-refl

        negativeUnitSquare : modAt (2 * t) ((2 * t) * (2 * t)) ≡ 1
        negativeUnitSquare =
          trans (squareAntipodal (2 * t) (2 * t) 1
            (+-comm (2 * t) 1))
            (DM.m<n⇒m%n≡m large)

        negativeUnitApart : 1 ≤ t → 2 * t ≢ 1
        negativeUnitApart lower eq =
          <⇒≱ (s≤s (s≤s z≤n))
            (subst (2 ≤_) eq
              (subst (2 ≤_) (sym twiceIndex) (+-mono-≤ lower lower)))

        parityApart : ∀ a b → a + a ≢ suc (b + b)
        parityApart zero b ()
        parityApart (suc a) zero eq =
          1+n≢0 (suc-injective eq)
        parityApart (suc a) (suc b) eq =
          parityApart a b
            (suc-injective (suc-injective
              (trans (cong suc (sym (+-suc a a)))
                (trans eq (cong (λ n → suc (suc n)) (+-suc b b))))))

        noNegativeUnitOdd : (lower : 1 ≤ t) → ∀ k →
          t ≡ suc (2 * k) → 2 * t ∈ squareImage → ⊥
        noNegativeUnitOdd lower k odd mem
          with twoPoleParity lower (2 * t) mem (negativeUnitApart lower)
            (+-comm (2 * t) 1)
            (poleFixed (2 * t) (proj₁ (imageBounds mem))
              negativeUnitBound negativeUnitSquare)
        ... | j , even = parityApart (suc j) k
          (trans (cong suc (+-suc j j))
            (trans (sym even)
              (trans odd (cong suc (cong (k +_) (*-identityˡ k))))))

        negativeUnitEven : (lower : 1 ≤ t) → ∀ k →
          t ≡ 2 * k → 2 * t ∈ squareImage
        negativeUnitEven lower k even with Reindex.memberDecision _≟_ (2 * t) squareImage
        ... | yes mem = mem
        ... | no absent with onlyUnitParity lower
          (λ {x} mem eq → absent
            (subst (_∈ squareImage) (+-cancelʳ-≡ 1
              (trans eq (sym (+-comm (2 * t) 1)))) mem))
        ...   | j , odd = ⊥-elim (parityApart k j
          (trans (sym (cong (k +_) (*-identityˡ k)))
            (trans (sym even) odd)))

        rootFromEven : (lower : 1 ≤ t) → ∀ k → t ≡ 2 * k →
          Σ Nat (λ i → Cp.Coprime p i ×
            (modAt (2 * t) (i * i) ≡ modAt (2 * t) (2 * t)))
        rootFromEven lower k even with Reindex.mapMemberBack plusIndex lowerSheet
          (negativeUnitEven lower k even)
        ... | i , mem , eq =
          i , primeBoundedCoprime p i pr (proj₁ (lowerMemberBound mem))
            (≤-<-trans (proj₂ (lowerMemberBound mem)) halfBelowConductor) ,
          trans (sym eq) (sym (DM.m<n⇒m%n≡m negativeUnitBound))

      quarterTurnChartSquare : ∀ i x →
        modAt (2 * t) (i * i) ≡ modAt (2 * t) (2 * t) →
        plusIndex (Fin.toℕ (scalarChart i x)) ≡ minusIndex (Fin.toℕ x)
      quarterTurnChartSquare i x root =
        trans (cong plusIndex (scalarChartValue i x))
          (quarterTurnSquare (2 * t) i (Fin.toℕ x) root)

      -- Direct weighted reflection on the original natural lists.
      -- The root and coprimality are explicit arithmetic premises.
      evenWeightedFromRoot : ∀ i → Cp.Coprime p i →
        modAt (2 * t) (i * i) ≡ modAt (2 * t) (2 * t) →
        (f : Nat → Nat) → Reindex.foldNat f positive ≡ Reindex.foldNat f negative
      evenWeightedFromRoot i cp root f =
        trans (Reindex.foldMap f plusIndex residues)
          (trans (Reindex.foldMap (λ x → f (plusIndex x)) Fin.toℕ (allFin p))
            (trans (sym (scalarWeighted i cp (λ x → f (plusIndex (Fin.toℕ x)))))
              (trans (Reindex.foldPointwise _ _ (allFin p)
                (λ x → cong f (quarterTurnChartSquare i x root)))
                (trans (sym (Reindex.foldMap (λ x → f (minusIndex x)) Fin.toℕ (allFin p)))
                  (sym (Reindex.foldMap f minusIndex residues))))))

      evenHistogramFromRoot : ∀ i → Cp.Coprime p i →
        modAt (2 * t) (i * i) ≡ modAt (2 * t) (2 * t) → EvenHistogram
      evenHistogramFromRoot i cp root =
        Reindex.countComplete _≟_ positive negative
          (λ r → evenWeightedFromRoot i cp root (Reindex.indicator _≟_ r))

      -- Odd case: the two nonzero image sheets are complementary.
      module OddComplement (pr : Prime.Prime p) (large : 1 < p)
        (lower : 1 ≤ t) (k : Nat) (odd : t ≡ suc (2 * k)) where
        module I = PrimeInverse pr large

        negScalar : Nat → Nat
        negScalar x = modAt (2 * t) ((2 * t) * x)

        negPositive : ∀ x → 0 < x → x < p → 0 < negScalar x
        negPositive x positive bound with negScalar x ≟ zero
        ... | no nz = m≢0⇒0<m nz
        ... | yes eq = ⊥-elim (<-irrefl same positive)
          where
            same : x ≡ zero
            same = coprimeScaledInjective (2 * t) (2 * t) x zero
              (primeBoundedCoprime p (2 * t) pr
                (<-≤-trans (s≤s z≤n) (subst (1 ≤_) (sym twiceIndex)
                  (≤-trans lower (m≤m+n t t)))) I.negativeUnitBound)
              bound (s≤s z≤n)
              (trans eq (sym (cong (modAt (2 * t)) (*-zeroʳ (2 * t)))))

        negativeImage : List Nat
        negativeImage = map negScalar I.squareImage

        negScalarCP : Cp.Coprime p (2 * t)
        negScalarCP = primeBoundedCoprime p (2 * t) pr
          (subst (0 <_) (sym twiceIndex) (<-≤-trans (s≤s z≤n)
            (≤-trans lower (m≤m+n t t)))) I.negativeUnitBound

        negImageUnique : Unique.Unique negativeImage
        negImageUnique = Reindex.uniqueMapOnMembers negScalar I.squareImage
          I.squareImageUnique (λ {x} {y} mx my →
            coprimeScaledInjective (2 * t) (2 * t) x y negScalarCP
              (proj₂ (I.imageBounds mx)) (proj₂ (I.imageBounds my)))

        negImageBounds : ∀ {x} → x ∈ negativeImage → (0 < x) × (x < p)
        negImageBounds mem with Reindex.mapMemberBack negScalar I.squareImage mem
        ... | y , source , refl = negPositive y (proj₁ (I.imageBounds source))
          (proj₂ (I.imageBounds source)) , DM.m%n<n ((2 * t) * y) p

        -- Multiplication of square witnesses, reduced in the same carrier.
        productSquare : ∀ x y →
          plusIndex (modAt (2 * t) (x * y)) ≡
          modAt (2 * t) (plusIndex x * plusIndex y)
        productSquare x y =
          trans (modMulCong (2 * t) (modAt (2 * t) (x * y)) (x * y)
            (modAt (2 * t) (x * y)) (x * y)
            (DM.m<n⇒m%n≡m (DM.m%n<n (x * y) p))
            (DM.m<n⇒m%n≡m (DM.m%n<n (x * y) p)))
            (trans (cong (modAt (2 * t)) (natSolve 2 (λ x y →
              (x :*N y) :*N (x :*N y) :=N (x :*N x) :*N (y :*N y))
              refl x y))
              (sym (modMulCong (2 * t) (plusIndex x) (x * x)
                (plusIndex y) (y * y)
                (DM.m<n⇒m%n≡m (DM.m%n<n (x * x) p))
                (DM.m<n⇒m%n≡m (DM.m%n<n (y * y) p)))))

        imageProductClosed : ∀ {a b} → a ∈ I.squareImage → b ∈ I.squareImage →
          modAt (2 * t) (a * b) ∈ I.squareImage
        imageProductClosed ma mb with Reindex.mapMemberBack plusIndex lowerSheet ma
          | Reindex.mapMemberBack plusIndex lowerSheet mb
        ... | x , mx , refl | y , my , refl
          with halfRepresentative (modAt (2 * t) (x * y)) (DM.m%n<n (x * y) p)
        ...   | z , zb , same =
          subst (_∈ I.squareImage) (trans (sym same) (productSquare x y))
            (MemP.∈-map⁺ plusIndex (I.lowerMember z positiveZ zb))
          where
            productPositive : 0 < modAt (2 * t) (plusIndex x * plusIndex y)
            productPositive with modAt (2 * t) (plusIndex x * plusIndex y) ≟ zero
            ... | no nz = m≢0⇒0<m nz
            ... | yes eq = ⊥-elim (<-irrefl
              (coprimeScaledInjective (2 * t) (plusIndex x) (plusIndex y) zero
                (primeBoundedCoprime p (plusIndex x) pr (proj₁ (I.imageBounds ma))
                  (proj₂ (I.imageBounds ma)))
                (proj₂ (I.imageBounds mb)) (s≤s z≤n)
                (trans eq (sym (cong (modAt (2 * t)) (*-zeroʳ (plusIndex x))))))
              (proj₁ (I.imageBounds mb)))
            positiveZ : 0 < z
            positiveZ with z ≟ zero
            ... | no nz = m≢0⇒0<m nz
            ... | yes refl = ⊥-elim (<-irrefl
              (sym (trans (sym (productSquare x y)) same)) productPositive)

        -- If a = -b with both a,b squares, then a*b^-1 = -1 is square.
        imageDisjoint : ∀ {a} → a ∈ I.squareImage → a ∈ negativeImage → ⊥
        imageDisjoint ma mn with Reindex.mapMemberBack negScalar I.squareImage mn
        ... | b , mb , eq = I.noNegativeUnitOdd lower k odd negativeMember
          where
            binv = I.inverse b
            bounds = I.imageBounds mb
            member = imageProductClosed ma (I.inverseImageClosed mb)
            productEq : modAt (2 * t) (_ * binv) ≡ 2 * t
            productEq = trans (cong (λ v → modAt (2 * t) (v * binv)) eq)
              (trans (sym (modMulReduceLeft (2 * t) ((2 * t) * b) binv))
                (trans (cong (modAt (2 * t)) (*-assoc (2 * t) b binv))
                  (trans (modMulReduceRight (2 * t) (2 * t) (b * binv))
                    (trans (cong (λ v → modAt (2 * t) ((2 * t) * v))
                      (proj₂ (I.inverseLaw b (proj₁ bounds) (proj₂ bounds))))
                      (trans (cong (modAt (2 * t)) (*-identityʳ (2 * t)))
                        (DM.m<n⇒m%n≡m I.negativeUnitBound))))))
            negativeMember : 2 * t ∈ I.squareImage
            negativeMember = subst (_∈ I.squareImage) productEq member

        complement : List Nat
        complement = zero ∷ (I.squareImage ++ negativeImage)

        complementUnique : Unique.Unique complement
        complementUnique = AllPairs._∷_
          (Reindex.allFromMembers (I.squareImage ++ negativeImage) fresh)
          (Reindex.uniqueAppendSeparated I.squareImage negativeImage
            I.squareImageUnique negImageUnique imageDisjoint)
          where
            fresh : ∀ {x} → x ∈ (I.squareImage ++ negativeImage) → zero ≢ x
            fresh mem refl with Reindex.appendMemberSplit I.squareImage negativeImage mem
            ... | inj₁ m = <-irrefl refl (proj₁ (I.imageBounds m))
            ... | inj₂ m = <-irrefl refl (proj₁ (negImageBounds m))

        complementLength : length complement ≡ p
        complementLength = cong suc
          (trans (appendLength I.squareImage negativeImage)
            (trans (cong₂ _+_ I.squareImageLength
              (trans (LP.length-map negScalar I.squareImage) I.squareImageLength))
              (sym twiceIndex)))

        complementPermutation : complement Perm.↭ residues
        complementPermutation = Reindex.subsetSameLengthToPermutation
          complementUnique
          (trans complementLength
            (sym (trans (LP.length-map Fin.toℕ (allFin p)) (lengthAllFin p))))
          forward
          where
            forward : ∀ {x} → x ∈ complement → x ∈ residues
            forward (Any.here refl) = residueMember zero (s≤s z≤n)
            forward (Any.there mem) with Reindex.appendMemberSplit I.squareImage negativeImage mem
            ... | inj₁ m = residueMember _ (proj₂ (I.imageBounds m))
            ... | inj₂ m = residueMember _ (proj₂ (negImageBounds m))

        -- Both weighted sheets retain the same pointed source list.
        negativeWeighted : (f : Nat → Nat) →
          Reindex.foldNat f negative ≡
          f zero + (Reindex.foldNat f negativeImage + Reindex.foldNat f negativeImage)
        negativeWeighted f =
          trans (Reindex.foldMap f minusIndex residues)
            (trans (Reindex.foldPointwise _ _ residues
              (λ x → cong f (modMulReduceRight (2 * t) (2 * t) (x * x))))
              (trans (sym (Reindex.foldMap (λ x → f (negScalar x)) plusIndex residues))
                (trans (pointedWeightedExact (λ x → f (negScalar x)))
                  (cong (f zero +_)
                    (cong₂ _+_ (sym imageFold) (sym imageFold))))))
          where
            imageFold : Reindex.foldNat f negativeImage ≡
              Reindex.foldNat (λ x → f (negScalar (plusIndex x))) lowerSheet
            imageFold = trans (Reindex.foldMap f negScalar I.squareImage)
              (Reindex.foldMap (λ x → f (negScalar x)) plusIndex lowerSheet)

        positiveWeighted : (f : Nat → Nat) →
          Reindex.foldNat f positive ≡
          f zero + (Reindex.foldNat f I.squareImage + Reindex.foldNat f I.squareImage)
        positiveWeighted f = trans (pointedWeightedExact f)
          (cong (f zero +_) (cong₂ _+_ (sym imageFold) (sym imageFold)))
          where
            imageFold = Reindex.foldMap f plusIndex lowerSheet

        residueWeighted : (f : Nat → Nat) →
          Reindex.foldNat f residues ≡
          f zero + (Reindex.foldNat f I.squareImage + Reindex.foldNat f negativeImage)
        residueWeighted f =
          trans (Reindex.foldPermutationInvariant f (Perm.↭-sym complementPermutation))
            (cong (f zero +_) (Reindex.foldAppend f I.squareImage negativeImage))

        oddWeighted : (f : Nat → Nat) →
          Reindex.foldNat f (positive ++ negative) ≡
          Reindex.foldNat f (residues ++ residues)
        oddWeighted f =
          trans (Reindex.foldAppend f positive negative)
            (trans (cong₂ _+_ (positiveWeighted f) (negativeWeighted f))
              (trans shuffle
                (trans (cong₂ _+_ (sym (residueWeighted f)) (sym (residueWeighted f)))
                  (sym (Reindex.foldAppend f residues residues)))))
          where
            z = f zero
            a = Reindex.foldNat f I.squareImage
            b = Reindex.foldNat f negativeImage
            shuffle : (z + (a + a)) + (z + (b + b)) ≡
              (z + (a + b)) + (z + (a + b))
            shuffle = natSolve 3 (λ z a b →
              (z :+N (a :+N a)) :+N (z :+N (b :+N b)) :=N
              (z :+N (a :+N b)) :+N (z :+N (a :+N b))) refl z a b

        oddHistogram : OddHistogram
        oddHistogram = Reindex.countComplete _≟_ (positive ++ negative)
          (residues ++ residues) (λ r → oddWeighted (Reindex.indicator _≟_ r))

      primeHistogram : Prime.Prime p → 1 < p → 1 ≤ t → Histogram
      primeHistogram pr large lower with parityWitness t
      ... | inj₁ (k , even) with PrimeInverse.rootFromEven pr large lower k even
      ...   | i , cp , root = evenH k even (evenHistogramFromRoot i cp root)
      primeHistogram pr large lower | inj₂ (k , odd) =
        oddH k odd (OddComplement.oddHistogram pr large lower k odd)

      primeHistogramComplete : (pr : Prime.Prime p) → (large : 1 < p) →
        (lower : 1 ≤ t) → Σ Histogram (λ h → histogram? ≡ just h)
      primeHistogramComplete pr large lower =
        histogramComplete even odd
        where
          even : ∀ k → t ≡ 2 * k → EvenHistogram
          even k eq with PrimeInverse.rootFromEven pr large lower k eq
          ... | i , cp , root = evenHistogramFromRoot i cp root
          odd : ∀ k → t ≡ suc (2 * k) → OddHistogram
          odd k eq = OddComplement.oddHistogram pr large lower k eq

      -- The pure arithmetic residual can now be supplied binwise;
      -- no separate permutation or decision-completeness premise.
      evenFromCounts : (∀ r → Reindex.countNat _≟_ r positive ≡
        Reindex.countNat _≟_ r negative) → EvenHistogram
      evenFromCounts = Reindex.countComplete _≟_ positive negative

      oddFromCounts : (∀ r → Reindex.countNat _≟_ r (positive ++ negative) ≡
        Reindex.countNat _≟_ r (residues ++ residues)) → OddHistogram
      oddFromCounts = Reindex.countComplete _≟_
        (positive ++ negative) (residues ++ residues)

      histogramFromCounts : (∀ k → t ≡ 2 * k → ∀ r →
        Reindex.countNat _≟_ r positive ≡ Reindex.countNat _≟_ r negative) →
        (∀ k → t ≡ suc (2 * k) → ∀ r →
        Reindex.countNat _≟_ r (positive ++ negative) ≡
        Reindex.countNat _≟_ r (residues ++ residues)) → Histogram
      histogramFromCounts even odd with parityWitness t
      ... | inj₁ (k , eq) = evenH k eq (evenFromCounts (even k eq))
      ... | inj₂ (k , eq) = oddH k eq (oddFromCounts (odd k eq))

      sumAppend : ∀ (xs ys : List Nat) f →
        K.sum (xs ++ ys) f ≡ K.sum xs f +R K.sum ys f
      sumAppend [] ys f = sym (D.addLeft (K.sum ys f))
      sumAppend (x ∷ xs) ys f =
        trans (cong (f x +R_) (sumAppend xs ys f))
          (sym (D.addAssoc (f x) (K.sum xs f) (K.sum ys f)))

      weight : Nat → Nat → Nat → C.Reduced
      weight h c r = P.rootPowerR (h * c * r)

      weightModulo : ∀ h c r → M₀ ≡ p * h →
        weight h c r ≡ weight h c (modAt (2 * t) r)
      weightModulo h c r order =
        trans (cong (weight h c) (DM.m≡m%n+[m/n]*n r p))
          (trans (cong P.rootPowerR exponent)
            (rootPeriod (h * c * rr) (c * k)))
        where
          rr = modAt (2 * t) r
          k = quotAt (2 * t) r
          exponent : h * c * (rr + k * p) ≡ h * c * rr + (c * k) * M₀
          exponent = trans (natSolve 5 (λ h c rr k p →
            h :*N c :*N (rr :+N k :*N p) :=N
            h :*N c :*N rr :+N (c :*N k) :*N (p :*N h))
            refl h c rr k p)
            (cong (λ m → h * c * rr + (c * k) * m) (sym order))

      reflectedTerm : ∀ h c x → M₀ ≡ p * h →
        star (weight h c (x * x)) ≡ weight h c ((2 * t) * (x * x))
      reflectedTerm h c x order =
        trans (sym (D.mulLeft (star (weight h c (x * x)))))
          (trans (cong (_*R star (weight h c (x * x))) (sym cycle))
            (rootReflection (h * c * (x * x)) (h * c * ((2 * t) * (x * x)))))
        where
          cycle : P.rootPowerR
            (h * c * (x * x) + h * c * ((2 * t) * (x * x))) ≡ one
          cycle = trans (cong P.rootPowerR exponent)
            (D.rootMultiple (c * (x * x)))
          exponent : h * c * (x * x) + h * c * ((2 * t) * (x * x)) ≡
            (c * (x * x)) * M₀
          exponent = trans (natSolve 4 (λ h c t x →
            h :*N c :*N (x :*N x) :+N h :*N c :*N ((conN 2 :*N t) :*N (x :*N x)) :=N
            (c :*N (x :*N x)) :*N ((conN 1 :+N conN 2 :*N t) :*N h))
            refl h c t x)
            (cong ((c * (x * x)) *_) (sym order))

      positiveSum : ∀ h c → M₀ ≡ p * h →
        localGauss p h c ≡ K.sum positive (weight h c)
      positiveSum h c order =
        trans (prefixCong p _ _ (λ x → weightModulo h c (x * x) order))
          (trans (sym (K.sumMap Fin.toℕ (allFin p)
            (λ x → weight h c (plusIndex x))))
            (sym (K.sumMap plusIndex residues (weight h c))))

      negativeSum : ∀ h c → M₀ ≡ p * h →
        star (localGauss p h c) ≡ K.sum negative (weight h c)
      negativeSum h c order =
        trans (starSum (allFin p) (λ k → weight h c (Fin.toℕ k * Fin.toℕ k)))
          (trans (K.sumCong (allFin p) _ _ (λ k →
            trans (reflectedTerm h c (Fin.toℕ k) order)
              (weightModulo h c ((2 * t) * (Fin.toℕ k * Fin.toℕ k)) order)))
            (trans (sym (K.sumMap Fin.toℕ (allFin p)
              (λ x → weight h c (minusIndex x))))
              (sym (K.sumMap minusIndex residues (weight h c)))))

      evenSum : ∀ h c → M₀ ≡ p * h → EvenHistogram →
        localGauss p h c ≡ star (localGauss p h c)
      evenSum h c order perm = trans (positiveSum h c order)
        (trans (sumPerm perm (weight h c)) (sym (negativeSum h c order)))

      complementarySum : ∀ h c → M₀ ≡ p * h → OddHistogram →
        localGauss p h c +R star (localGauss p h c) ≡
        K.sum residues (weight h c) +R K.sum residues (weight h c)
      complementarySum h c order perm =
        trans (cong₂ _+R_ (positiveSum h c order) (negativeSum h c order))
          (trans (sym (sumAppend positive negative (weight h c)))
            (trans (sumPerm perm (weight h c))
              (sumAppend residues residues (weight h c))))

      -- Cycle cancellation for the actual coefficient, not a
      -- supplied zero of an arbitrary complex character.
      cycleZero : ∀ h c → 1 < p → M₀ ≡ p * h → Cp.Coprime p c →
        K.sum residues (weight h c) ≡ z
      cycleZero zero c large order cp with trans order (*-zeroʳ p)
      ... | ()
      cycleZero h@(suc h′) c large order cp =
        trans (K.sumMap Fin.toℕ (allFin p) (weight h c))
          (trans (prefixCong p _ _ (λ j → cong P.rootPowerR (*-comm (h * c) j)))
            (rootCycleZero p (h * c) c closed apart))
        where
          closed : p * (h * c) ≡ c * M₀
          closed = trans (natSolve 3 (λ p h c →
            p :*N (h :*N c) :=N c :*N (p :*N h)) refl p h c)
            (cong (c *_) (sym order))
          apart : ¬ (DM._%_ (h * c) M₀ {{nonZero}} ≡ zero)
          apart eq = <-irrefl (sym (cp (Div.∣-refl , dividesC))) large
            where
              dividesC : Div._∣_ p c
              dividesC = Div.*-cancelʳ-∣ h
                (subst (λ x → Div._∣_ (p * h) x) (*-comm h c)
                  (subst (λ m → Div._∣_ m (h * c)) order
                    (Div.m%n≡0⇒n∣m (h * c) M₀ eq)))

      antiSum : ∀ h c → 1 < p → M₀ ≡ p * h → Cp.Coprime p c →
        OddHistogram → localGauss p h c ≡ halfRoot *R star (localGauss p h c)
      antiSum h c large order cp perm =
        D.cancel (star g) g (halfRoot *R star g)
          (trans (D.addComm (star g) g)
            (trans total (sym other)))
        where
          g = localGauss p h c
          total : g +R star g ≡ z
          total = trans (complementarySum h c order perm)
            (trans (cong₂ _+R_ (cycleZero h c large order cp)
              (cycleZero h c large order cp)) (D.addLeft z))
          other : star g +R (halfRoot *R star g) ≡ z
          other = trans (cong₂ _+R_ (sym (D.mulLeft (star g))) refl)
            (trans (sym (D.distribR one halfRoot (star g)))
              (trans (cong (_*R star g) (trans (D.addComm one halfRoot) halfPlusOne))
                (D.zeroLeft (star g))))

      phase : Histogram → ∀ h c → 1 < p → M₀ ≡ p * h → Cp.Coprime p c →
        localGauss p h c ≡ oddPhaseRoot t *R star (localGauss p h c)
      phase (evenH k eq perm) h c large order cp =
        trans (evenSum h c order perm)
          (trans (sym (D.mulLeft (star (localGauss p h c))))
            (cong (_*R star (localGauss p h c)) (sym phaseOne)))
        where
          phaseOne : oddPhaseRoot t ≡ one
          phaseOne = trans (cong oddPhaseRoot eq)
            (trans (oddPhaseEvenShift zero k) (cong P.rootPowerR (*-zeroʳ L)))
      phase (oddH k eq perm) h c large order cp =
        trans (antiSum h c large order cp perm)
          (cong (_*R star (localGauss p h c)) (sym phaseHalf))
        where
          phaseHalf : oddPhaseRoot t ≡ halfRoot
          phaseHalf = trans (cong oddPhaseRoot eq)
            (trans (oddPhaseEvenShift 1 k) (cong P.rootPowerR (*-identityʳ L)))

    -- Small prime-divisor selector extracted from the existing
    -- master-side HyperfabricFreshPrimeAtlasExact.primeFactor
    -- (blob 689993b2fbf4a761e1ad0fc4d8aedf16825b7b57).
    -- The original stdlib factorisation is the producer. We avoid
    -- importing the unrelated compiler/atlas dependency chain.
    primeDivisor : (m : Nat) → 1 < m →
      Σ Nat (λ p → Prime.Prime p × Div._∣_ p m)
    primeDivisor zero ()
    primeDivisor (suc zero) ()
    primeDivisor m@(suc (suc k)) large =
      choose (Fact.PrimeFactorisation.factors fac)
        (Fact.PrimeFactorisation.isFactorisation fac)
        (Fact.PrimeFactorisation.factorsPrime fac)
      where
        fac : Fact.PrimeFactorisation m
        fac = Fact.factorise m

        choose : (xs : List Nat) → m ≡ Prod.product xs →
          All.All Prime.Prime xs → Σ Nat (λ p → Prime.Prime p × Div._∣_ p m)
        choose [] () All.[]
        choose (p ∷ ps) eq (All._∷_ pr prs) =
          p , pr , subst (Div._∣_ p) (sym eq) (Div.m∣m*n (Prod.product ps))

    oddLarge : ∀ t → 1 < oddOrder (suc t)
    oddLarge t = s≤s (s≤s z≤n)

    primeOddLarge : ∀ t → Prime.Prime (oddOrder t) → 1 < oddOrder t
    primeOddLarge zero pr = ⊥-elim (Prime.¬prime[1] pr)
    primeOddLarge (suc t) pr = oddLarge t

    oddOrderInjective : ∀ u v → oddOrder u ≡ oddOrder v → u ≡ v
    oddOrderInjective u v eq = *-cancelˡ-≡ u v 2 (suc-injective eq)

    oddIndexStrict : ∀ u v → oddOrder u < oddOrder v → u < v
    oddIndexStrict u v (s≤s lt) = *-cancelˡ-< 2 u v lt

    -- A factor of an odd positive number cannot have an even
    -- parity witness. This pays both nonzero factors, including
    -- the unit case, without a primality or factoring oracle.
    oddFactorIndex : ∀ t a b → oddOrder t ≡ a * b →
      Σ Nat (λ u → a ≡ oddOrder u)
    oddFactorIndex t a b eq with parityWitness a
    ... | inj₂ odd = odd
    ... | inj₁ (k , even) = ⊥-elim (twoNotOne (oddCoprimeTwo t
        (Div.divides (k * b) evenProduct , Div.∣-refl)))
      where
        twoNotOne : 2 ≡ 1 → ⊥
        twoNotOne ()
        evenProduct : oddOrder t ≡ (k * b) * 2
        evenProduct = trans eq (trans (cong (_* b) even)
          (trans (*-assoc 2 k b) (*-comm 2 (k * b))))

    leftSmaller : ∀ t u v → oddOrder t ≡ oddOrder u * oddOrder v →
      1 < oddOrder v → u < t
    leftSmaller t u v eq hv =
      oddIndexStrict u t (subst (oddOrder u <_) (sym eq)
        (m<m*n (oddOrder u) (oddOrder v) hv))

    rightSmaller : ∀ t u v → oddOrder t ≡ oddOrder u * oddOrder v →
      1 < oddOrder u → v < t
    rightSmaller t u v eq hu =
      leftSmaller t v u (trans eq (*-comm (oddOrder u) (oddOrder v))) hu

    primeApartCoprime : ∀ p r → Prime.Prime p → ¬ (Div._∣_ p r) →
      Cp.Coprime p r
    primeApartCoprime p r pr apart (dp , dr) with Prime.prime⇒irreducible pr dp
    ... | inj₁ one = one
    ... | inj₂ refl = ⊥-elim (apart dr)

    -- This is the actual decreasing case selector, not an assumed
    -- decomposition. Every recursive child carries a smaller index.
    data OddStep (t : Nat) : Set where
      unitStep : t ≡ zero → OddStep t
      primeStep : Prime.Prime (oddOrder t) → OddStep t
      squareStep : ∀ u v → v < t →
        oddOrder t ≡ oddOrder u * (oddOrder u * oddOrder v) → OddStep t
      coprimeStep : ∀ u v → u < t → v < t →
        Cp.Coprime (oddOrder u) (oddOrder v) →
        oddOrder t ≡ oddOrder u * oddOrder v → OddStep t

    stepFromOddFactors : ∀ t u v → Prime.Prime (oddOrder u) →
      oddOrder t ≡ oddOrder u * oddOrder v → OddStep t
    stepFromOddFactors t u zero pr eq =
      primeStep (subst Prime.Prime
        (sym (trans eq (*-identityʳ (oddOrder u)))) pr)
    stepFromOddFactors t u v@(suc v′) pr eq
      with Div._∣?_ (oddOrder u) (oddOrder v)
    ... | no apart = coprimeStep u v
        (leftSmaller t u v eq (oddLarge v′))
        (rightSmaller t u v eq (primeOddLarge u pr))
        (primeApartCoprime (oddOrder u) (oddOrder v) pr apart) eq
    ... | yes (Div.divides d deq) with oddFactorIndex v d (oddOrder u) deq
    ...   | w , weq = squareStep u w
          (<-trans (rightSmaller v u w lower (primeOddLarge u pr))
            (rightSmaller t u v eq (primeOddLarge u pr)))
          (trans eq (cong (oddOrder u *_) lower))
      where
        lower : oddOrder v ≡ oddOrder u * oddOrder w
        lower = trans deq (trans (*-comm d (oddOrder u))
          (cong (oddOrder u *_) weq))

    stepFromFactors : ∀ t p r → Prime.Prime p →
      oddOrder t ≡ p * r → OddStep t
    stepFromFactors t p r pr eq
      with oddFactorIndex t p r eq | oddFactorIndex t r p (trans eq (*-comm p r))
    ... | u , pu | v , rv =
      stepFromOddFactors t u v (subst Prime.Prime pu pr)
        (trans eq (cong₂ _*_ pu rv))

    oddStep : ∀ t → OddStep t
    oddStep zero = unitStep refl
    oddStep (suc t) with primeDivisor (oddOrder (suc t)) (oddLarge t)
    ... | p , pr , Div.divides r eq =
      stepFromFactors (suc t) p r pr (trans eq (*-comm r p))

    factorCoprimeLeft : ∀ a b c → Cp.Coprime (a * b) c → Cp.Coprime a c
    factorCoprimeLeft a b c cp (da , dc) = cp (Div.∣m⇒∣m*n b da , dc)

    factorCoprimeRight : ∀ a b c → Cp.Coprime (a * b) c → Cp.Coprime b c
    factorCoprimeRight a b c cp (db , dc) = cp (Div.∣n⇒∣m*n a db , dc)

    coprimeProductRight : ∀ a b c → Cp.Coprime a b → Cp.Coprime a c →
      Cp.Coprime a (b * c)
    coprimeProductRight a b c ab ac {d} (da , dbc) =
      ac (da , Cp.coprime-divisor db dbc)
      where
        db : Cp.Coprime d b
        db (kd , kb) = ab (Div.∣-trans kd da , kb)

    -- Close the decreasing recursion using the actual local phase
    -- composition above. Only the uniform prime BASE is an input.
    OddLocalLaw : Nat → Set
    OddLocalLaw t = ∀ h c → M₀ ≡ oddOrder t * h →
      Cp.Coprime (oddOrder t) c →
      localGauss (oddOrder t) h c ≡
        oddPhaseRoot t *R star (localGauss (oddOrder t) h c)

    oddLawSplit : ∀ t u v → oddOrder t ≡ oddOrder u * oddOrder v →
      Cp.Coprime (oddOrder u) (oddOrder v) →
      OddLocalLaw u → OddLocalLaw v → OddLocalLaw t
    oddLawSplit t u v eq ab left right h c order cp =
      trans sameG (trans local
        (cong₂ _*R_ (cong oddPhaseRoot (sym sameIndex))
          (cong star (sym sameG))))
      where
        a = oddOrder u
        b = oddOrder v
        productOrder : M₀ ≡ (a * b) * h
        productOrder = trans order (cong (_* h) eq)
        productCP : Cp.Coprime (a * b) c
        productCP = subst (λ m → Cp.Coprime m c) eq cp
        sameG : localGauss (oddOrder t) h c ≡ localGauss (a * b) h c
        sameG = cong (λ m → localGauss m h c) eq
        sameIndex : t ≡ oddProductIndex u v
        sameIndex = oddOrderInjective t _ (trans eq (oddProductOrder u v))
        local : localGauss (a * b) h c ≡
          oddPhaseRoot (oddProductIndex u v) *R star (localGauss (a * b) h c)
        local = localOddCRTPhase u v h c productOrder ab
          (left (b * h) (b * c) (trans productOrder (*-assoc a b h))
            (coprimeProductRight a b c ab (factorCoprimeLeft a b c productCP)))
          (right (a * h) (a * c)
            (trans productOrder (trans (cong (_* h) (*-comm a b)) (*-assoc b a h)))
            (coprimeProductRight b a c (Cp.sym ab) (factorCoprimeRight a b c productCP)))

    oddLawSquare : ∀ t u v → oddOrder t ≡ oddOrder u * (oddOrder u * oddOrder v) →
      OddLocalLaw v → OddLocalLaw t
    oddLawSquare t u v eq lower zero c order cp
      with trans order (*-zeroʳ (oddOrder t))
    ... | ()
    oddLawSquare t u v eq lower (suc h′) c order cp =
      trans sameG (trans local
        (cong₂ _*R_ (cong oddPhaseRoot (sym sameIndex))
          (cong star (sym sameG))))
      where
        a = oddOrder u
        b = oddOrder v
        h = suc h′
        productOrder : M₀ ≡ (a * (a * b)) * h
        productOrder = trans order (cong (_* h) eq)
        productCP : Cp.Coprime (a * (a * b)) c
        productCP = subst (λ m → Cp.Coprime m c) eq cp
        sameG : localGauss (oddOrder t) h c ≡ localGauss (a * (a * b)) h c
        sameG = cong (λ m → localGauss m h c) eq
        sameIndex : t ≡ oddSquareIndex u v
        sameIndex = oddOrderInjective t _ (trans eq (oddSquareOrder u v))
        lowerOrder : M₀ ≡ b * ((a * a) * h)
        lowerOrder = trans productOrder (natSolve 3 (λ a b h →
          (a :*N (a :*N b)) :*N h :=N b :*N ((a :*N a) :*N h)) refl a b h)
        local : localGauss (a * (a * b)) h c ≡
          oddPhaseRoot (oddSquareIndex u v) *R star (localGauss (a * (a * b)) h c)
        local = localOddSquarePhase u v h′ c productOrder
          (factorCoprimeLeft a (a * b) c productCP)
          (lower ((a * a) * h) c lowerOrder
            (factorCoprimeRight a b c (factorCoprimeRight a (a * b) c productCP)))

    oddLawAcc : (∀ t → Prime.Prime (oddOrder t) → OddLocalLaw t) →
      ∀ t → Acc _<_ t → OddLocalLaw t
    oddLawAcc primeBase t (acc smaller) with oddStep t
    ... | unitStep refl = λ h c order cp → localOddOnePhase h c
    ... | primeStep pr = primeBase t pr
    ... | squareStep u v vt eq = oddLawSquare t u v eq
      (oddLawAcc primeBase v (smaller vt))
    ... | coprimeStep u v ut vt cp eq = oddLawSplit t u v eq cp
      (oddLawAcc primeBase u (smaller ut)) (oddLawAcc primeBase v (smaller vt))

    oddLawFromPrime : (∀ t → Prime.Prime (oddOrder t) → OddLocalLaw t) →
      ∀ t → OddLocalLaw t
    oddLawFromPrime primeBase t = oddLawAcc primeBase t (NI.<-wellFounded t)

    -- The universal residual premise is now a PURE Nat-list
    -- permutation theorem, independent of any reduced-ring object.
    oddLawFromHistogram : (∀ t → Prime.Prime (oddOrder t) →
      PrimeHistogram.Histogram t) → ∀ t → OddLocalLaw t
    oddLawFromHistogram hist = oddLawFromPrime (λ t pr h c order cp →
      PrimeHistogram.phase t (hist t pr) h c (primeOddLarge t pr) order cp)

    -- Executable finite proof search along the SAME decreasing
    -- decomposition. Failure is explicit, and no phase equality
    -- is decided by inspecting a floating-point root.
    oddLawMaybeAcc : ∀ t → Acc _<_ t → Maybe (OddLocalLaw t)
    oddLawMaybeAcc t (acc smaller) with oddStep t
    ... | unitStep refl = just (λ h c order cp → localOddOnePhase h c)
    ... | primeStep pr with PrimeHistogram.histogram? t
    ...   | nothing = nothing
    ...   | just hist = just (λ h c order cp →
      PrimeHistogram.phase t hist h c (primeOddLarge t pr) order cp)
    oddLawMaybeAcc t (acc smaller) | squareStep u v vt eq
      with oddLawMaybeAcc v (smaller vt)
    ... | nothing = nothing
    ... | just lower = just (oddLawSquare t u v eq lower)
    oddLawMaybeAcc t (acc smaller) | coprimeStep u v ut vt cp eq
      with oddLawMaybeAcc u (smaller ut) | oddLawMaybeAcc v (smaller vt)
    ... | just left | just right = just (oddLawSplit t u v eq cp left right)
    ... | _ | _ = nothing

    oddLawMaybe : ∀ t → Maybe (OddLocalLaw t)
    oddLawMaybe t = oddLawMaybeAcc t (NI.<-wellFounded t)

    -- Lift completeness of the prime decider through the actual
    -- accessibility recursion. The witness is the returned law,
    -- not an asserted equality with a separately constructed proof.
    oddLawMaybeAccComplete :
      (∀ t → Prime.Prime (oddOrder t) →
        Σ (PrimeHistogram.Histogram t)
          (λ h → PrimeHistogram.histogram? t ≡ just h)) →
      ∀ t (a : Acc _<_ t) →
      Σ (OddLocalLaw t) (λ law → oddLawMaybeAcc t a ≡ just law)
    oddLawMaybeAccComplete base t (acc smaller) with oddStep t
    ... | unitStep refl = _ , refl
    ... | primeStep pr with base t pr
    ...   | hist , eq rewrite eq = _ , refl
    oddLawMaybeAccComplete base t (acc smaller) | squareStep u v vt eq
      with oddLawMaybeAccComplete base v (smaller vt)
    ... | lower , accepted rewrite accepted = _ , refl
    oddLawMaybeAccComplete base t (acc smaller) | coprimeStep u v ut vt cp eq
      with oddLawMaybeAccComplete base u (smaller ut) |
           oddLawMaybeAccComplete base v (smaller vt)
    ... | left , acceptedL | right , acceptedR
      rewrite acceptedL | acceptedR = _ , refl

    oddLawMaybeComplete :
      (∀ t → Prime.Prime (oddOrder t) →
        Σ (PrimeHistogram.Histogram t)
          (λ h → PrimeHistogram.histogram? t ≡ just h)) →
      ∀ t → Σ (OddLocalLaw t) (λ law → oddLawMaybe t ≡ just law)
    oddLawMaybeComplete base t =
      oddLawMaybeAccComplete base t (NI.<-wellFounded t)

    -- Exact finite proof producer for the literal CRT address map.
    -- Independent finite decision; the uniform coprime path above
    -- does not rely on this search.
    crtPermutation? : ∀ u t → Dec
      (crtIndices u t Perm.↭ map Fin.toℕ (allFin M₀))
    crtPermutation? u t =
      Reindex.permutationDecision _≟_ (crtIndices u t)
        (map Fin.toℕ (allFin M₀))

    -- All remaining phase arithmetic is local to the actual CRT
    -- factors, not a supplied equality of the final folded alpha.
    fromCRTPhase : ∀ u t →
      fullH ≡ dyadicSum u t *R oddSum u t →
      dyadicSum u t ≡ dyadicPhaseRoot t *R star (dyadicSum u t) →
      oddSum u t ≡ oddPhaseRoot t *R star (oddSum u t) →
      H ≡ iRoot *R star H
    fromCRTPhase u t split evenPhase oddPhase = foldPhase full
      where
        full : fullH ≡ iRoot *R star fullH
        full = trans split
          (trans (cong₂ _*R_ evenPhase oddPhase)
            (trans (B.productShuffle4 (M.ops D.authority) D.laws
              (dyadicPhaseRoot t) (star (dyadicSum u t))
              (oddPhaseRoot t) (star (oddSum u t)))
              (trans (cong₂ _*R_ (phaseRoots t)
                (sym (S.starMul (dyadicSum u t) (oddSum u t))))
                (cong (λ a → iRoot *R star a) (sym split)))))

    -- The exact remaining phase relation has no positivity/sign
    -- premise. Transport it through the ORIGINAL folded alpha.
    alphaRealOfPhase : H ≡ iRoot *R star H → star E.alphaR ≡ E.alphaR
    alphaRealOfPhase phase = finish (trans (cong star alphaParts)
      (trans (S.starMul (scalar E.inverseDenominator) (factor *R H))
        (trans (cong₂ _*R_ (starScalar E.inverseDenominator) (S.starMul factor H))
          (cong (scalar E.inverseDenominator *R_)
            (trans (cong (_*R star H) starFactor)
              (trans (cong (_*R star H)
                (trans (D.addComm one iRoot) (sym iFactor)))
                (trans (cong (_*R star H) (D.mulComm iRoot factor))
                  (trans (D.mulAssoc factor iRoot (star H))
                    (cong (factor *R_) (sym phase)))))))))
      )
      where
        finish : star E.alphaR ≡ scalar E.inverseDenominator *R (factor *R H) →
          star E.alphaR ≡ E.alphaR
        finish h = trans h (sym alphaParts)

  module Normalized (alphaSquare : C.mulR E.alphaR E.alphaR ≡ D.beta)
    (alphaReal : star E.alphaR ≡ E.alphaR) where
    norm : D.Characters.scale *R K.sum K.indices (λ _ → one) ≡ one
    norm = trans (cong₂ _*R_ alphaSquare (sumOnes (suc n)))
      (trans (sym (scalarMul _ (natQ (suc n))))
        (cong scalar (RP.*-inverseˡ (natQ (suc n)) {{Rat.≢-nonZero D.nNonzero}})))

    pairNormalized : ∀ i j → D.Characters.scale *R pairSum (Fin.toℕ i) (Fin.toℕ j)
      ≡ K.select i j one
    pairNormalized i j with FinP._≟_ i j
    ... | yes refl = trans (cong (D.Characters.scale *R_) (pairSame (Fin.toℕ i)))
      (trans norm (sym (D.Characters.selectSame i)))
    ... | no ne = trans (cong (D.Characters.scale *R_)
      (pairApart (Fin.toℕ i) (Fin.toℕ j) (finBound i) (finBound j)
        (λ h → ne (FinP.toℕ-injective h))))
      (trans (D.zeroRight _) (sym (D.Characters.selectApart i j ne)))

    selectSym : ∀ i j → K.select i j one ≡ K.select j i one
    selectSym i j with FinP._≟_ i j
    ... | yes refl = refl
    ... | no ne = trans (D.Characters.selectApart i j ne)
      (sym (D.Characters.selectApart j i (λ h → ne (sym h))))

    left : ∀ i j → K.product K.inverse K.forward i j ≡ K.select i j one
    left i j = trans (D.Characters.productScale (A.inversePhase D.authority i)
      (λ k → A.phase D.authority k j))
      (trans (cong (D.Characters.scale *R_) (K.sumCong K.indices _ _ (leftRaw i j)))
        (pairNormalized i j))

    right : ∀ i j → K.product K.forward K.inverse i j ≡ K.select i j one
    right i j = trans (D.Characters.productScale (A.phase D.authority i)
      (λ k → A.inversePhase D.authority k j))
      (trans (cong (D.Characters.scale *R_) (K.sumCong K.indices _ _ (rightRaw i j)))
        (trans (pairNormalized j i) (selectSym j i)))

    adjoint : ∀ i k → star (K.forward k i) ≡ K.inverse i k
    adjoint i k = trans (S.starMul E.alphaR (phase (Fin.toℕ k) (Fin.toℕ i)))
      (cong₂ _*R_ alphaReal
        (trans (cong star (phaseSym (Fin.toℕ k) (Fin.toℕ i)))
          (phaseConjugate (Fin.toℕ i) (Fin.toℕ k) (<⇒≤ (FinP.toℕ<n k)))))

    -- Direct original admission: only actual scalar normalization and
    -- nontriviality remain; no enumeration of any Fourier matrix.
    admission : ¬ (one ≡ z) → D.Admission
    admission nz = record { nontrivial = nz ; alphaSquare = alphaSquare
      ; alphaReal = alphaReal ; left = left ; right = right ; adjoint = adjoint }

  -- Literal unreduced reciprocal substitution, for the faithful
  -- mathematical receipt interpreter. This is NOT a new carrier.
  reciprocalRaw : Poly → Poly
  reciprocalRaw [] = []
  reciprocalRaw (a ∷ as) =
    add (shift (a ∷ []) (fourIndex n * length as)) (reciprocalRaw as)

  reciprocalTerm : ∀ a k → C.reduce (shift (a ∷ []) k) ≡ scalar a *R P.rootPowerR k
  reciprocalTerm a k = trans (reducedEval (shift (a ∷ []) k) (mul (a ∷ []) (rawPower k))
    (λ x → trans (evalShift x (a ∷ []) k)
      (trans (cong (eval x (a ∷ []) ⊗_) (sym (rawPowerEval k x)))
        (sym (evalMul x (a ∷ []) (rawPower k))))))
    (trans (reduceMul (a ∷ []) (rawPower k))
      (cong (scalar a *R_) (reducedPower k)))

  reciprocalRawExact : ∀ as → C.reduce (reciprocalRaw as) ≡ starList as
  reciprocalRawExact [] = refl
  reciprocalRawExact (a ∷ as) =
    trans (reduceAdd (shift (a ∷ []) (fourIndex n * length as)) (reciprocalRaw as))
      (cong₂ _+R_
        (trans (reciprocalTerm a (fourIndex n * length as))
          (cong (scalar a *R_)
            (trans (cong P.rootPowerR (*-comm (fourIndex n) (length as)))
              (sym (D.powerStride (fourIndex n) (length as))))))
        (reciprocalRawExact as))

  starReceipt : ∀ a → Σ Poly (λ q → ∀ x →
    eval x (reciprocalRaw (C.coefficients a)) ≡
      eval x (C.coefficients (star a)) ⊕ eval x C.p ⊗ eval x q)
  starReceipt a with Q.reduction (reciprocalRaw (C.coefficients a))
  ... | q , h = q , λ x → trans (h x)
    (cong (_⊕ eval x C.p ⊗ eval x q)
      (cong (eval x) (cong C.coefficients (reciprocalRawExact (C.coefficients a)))))

  squareReceipt : ∀ a → Σ Poly (λ q → ∀ x →
    eval x (C.coefficients a) ⊗ eval x (C.coefficients a) ≡
      eval x (C.coefficients (a *R a)) ⊕ eval x C.p ⊗ eval x q)
  squareReceipt a with Q.reduction (mul (C.coefficients a) (C.coefficients a))
  ... | q , h = q , λ x → trans (sym (evalMul x (C.coefficients a) (C.coefficients a))) (h x)

  -- The actual native forward table, not an independently supplied
  -- complex table, exports a conservation receipt for each entry.
  rawForwardTerm : ∀ (v : Fin.Fin (suc n) → C.Reduced) (k x : Fin.Fin (suc n)) → Poly
  rawForwardTerm v k x = mul (mul (C.coefficients E.alphaR)
    (rawPower (4 * (Fin.toℕ k * Fin.toℕ x)))) (C.coefficients (v x))

  rawForwardTermExact : ∀ v k x → C.reduce (rawForwardTerm v k x) ≡ K.forward k x *R v x
  rawForwardTermExact v k x =
    trans (reduceMul (mul (C.coefficients E.alphaR)
      (rawPower (4 * (Fin.toℕ k * Fin.toℕ x)))) (C.coefficients (v x)))
      (cong₂ _*R_
        (trans (reduceMul (C.coefficients E.alphaR)
          (rawPower (4 * (Fin.toℕ k * Fin.toℕ x))))
          (cong₂ _*R_ (D.ext (C.reduceFixed E.alphaR))
            (reducedPower (4 * (Fin.toℕ k * Fin.toℕ x)))))
        (D.ext (C.reduceFixed (v x))))

  rawForwardSum : ∀ (v : Fin.Fin (suc n) → C.Reduced) (k : Fin.Fin (suc n)) →
    List (Fin.Fin (suc n)) → Poly
  rawForwardSum v k [] = []
  rawForwardSum v k (x ∷ xs) = add (rawForwardTerm v k x) (rawForwardSum v k xs)

  rawForwardSumExact : ∀ v k xs →
    C.reduce (rawForwardSum v k xs) ≡ K.sum xs (λ x → K.forward k x *R v x)
  rawForwardSumExact v k [] = refl
  rawForwardSumExact v k (x ∷ xs) =
    trans (reduceAdd (rawForwardTerm v k x) (rawForwardSum v k xs))
      (cong₂ _+R_ (rawForwardTermExact v k x) (rawForwardSumExact v k xs))

  rawTableForward : ∀ {T} → V.AmplitudeTable C.Reduced (suc n) T →
    Fin.Fin (suc n) → Fin.Fin (suc T) → Poly
  rawTableForward table k j = rawForwardSum (λ x → V.tableLookup table x j) k K.indices

  rawTableForwardExact : ∀ {T} (table : V.AmplitudeTable C.Reduced (suc n) T) k j →
    C.reduce (rawTableForward table k j) ≡
      V.tableLookup (V.vectorForwardTable D.authority table) k j
  rawTableForwardExact table k j =
    trans (rawForwardSumExact (λ x → V.tableLookup table x j) k K.indices)
      (trans (sym (K.forwardExact (λ x → V.tableLookup table x j) k))
        (sym (R.vectorForwardLookup D.authority table k j)))

  forwardReceipt : ∀ {T} (table : V.AmplitudeTable C.Reduced (suc n) T) k j →
    Σ Poly (λ q → ∀ x →
      eval x (rawTableForward table k j) ≡
      eval x (C.coefficients (V.tableLookup (V.vectorForwardTable D.authority table) k j))
        ⊕ eval x C.p ⊗ eval x q)
  forwardReceipt table k j with Q.reduction (rawTableForward table k j)
  ... | q , h = q , λ x → trans (h x)
    (cong (_⊕ eval x C.p ⊗ eval x q)
      (cong (eval x) (cong C.coefficients (rawTableForwardExact table k j))))

  nontrivialFromDegree : 0 < length D.O.ps → ¬ (one ≡ z)
  nontrivialFromDegree positive eq = impossible
    (trans (sym oneLiteral) (trans (cong C.coefficients eq) zeroLiteral))
    where
      oneSmall : C.Reduced
      oneSmall = C.reduced (1ℚ ∷ []) (trimNonzero 1ℚ [] RP.1≢0) (s≤s positive)

      oneLiteral : C.coefficients one ≡ 1ℚ ∷ []
      oneLiteral = C.reduceFixed oneSmall

      zeroSmall : C.Reduced
      zeroSmall = C.reduced [] refl (s≤s z≤n)

      zeroLiteral : C.coefficients z ≡ []
      zeroLiteral = C.reduceFixed zeroSmall

      impossible : 1ℚ ∷ [] ≡ [] → ⊥
      impossible ()

  record Admission : Set where
    field
      matrix : D.Admission
      modulusZero : starList C.p ≡ z

  fromScalar : ¬ (one ≡ z) →
    C.mulR E.alphaR E.alphaR ≡ D.beta → star E.alphaR ≡ E.alphaR → Admission
  fromScalar nz sq real = record
    { matrix = Normalized.admission sq real nz
    ; modulusZero = modulusZeroUniform }

  -- Retain the exhaustive independent matrix checker as a reference.
  admitByMatrices : Maybe Admission
  admitByMatrices with D.admit
  ... | just h = just (record { matrix = h ; modulusZero = modulusZeroUniform })
  ... | nothing = nothing

  -- The original production admission now checks only the scalar
  -- conditions; the all-index matrix and conjugation proofs are derived.
  -- This is still algebraic admission, not positive physical admission.
  admitByScalars : Maybe Admission
  admitByScalars with D.decReduced one z
  ... | yes _ = nothing
  ... | no nz with D.decReduced (C.mulR E.alphaR E.alphaR) D.beta |
    D.decReduced (star E.alphaR) E.alphaR
  ...   | yes sq | yes real = just (fromScalar nz sq real)
  ...   | _ | _ = nothing

  -- The magnitude theorem pays alphaSquare. Keep the older independent
  -- scalar and matrix routes for acceptance; reality and nontriviality
  -- are still checked, and physical positivity is a separate receiver.
  nontrivialUniform : ¬ (one ≡ z)
  nontrivialUniform = nontrivialFromDegree (Degree.degreePositive (fourIndex n))

  fromPhase : FoldedMagnitude.H ≡ FoldedMagnitude.iRoot *R star FoldedMagnitude.H → Admission
  fromPhase phase = fromScalar nontrivialUniform
    (FoldedMagnitude.alphaSquareOfReal real) real
    where
      real = FoldedMagnitude.alphaRealOfPhase phase

  fromCRT : ∀ u t →
    FoldedMagnitude.fullH ≡ FoldedMagnitude.dyadicSum u t *R FoldedMagnitude.oddSum u t →
    FoldedMagnitude.dyadicSum u t ≡ FoldedMagnitude.dyadicPhaseRoot t *R star (FoldedMagnitude.dyadicSum u t) →
    FoldedMagnitude.oddSum u t ≡ FoldedMagnitude.oddPhaseRoot t *R star (FoldedMagnitude.oddSum u t) →
    Admission
  fromCRT u t split dyadic odd =
    fromPhase (FoldedMagnitude.fromCRTPhase u t split dyadic odd)

  -- Uniform arithmetic entry: no supplied permutation or CRT split.
  -- The remaining premises are the two actual local phase identities.
  fromCoprimeCRT : ∀ u t →
    FoldedMagnitude.M₀ ≡ u * FoldedMagnitude.oddOrder t →
    Cp.Coprime u (FoldedMagnitude.oddOrder t) →
    FoldedMagnitude.dyadicSum u t ≡ FoldedMagnitude.dyadicPhaseRoot t *R star (FoldedMagnitude.dyadicSum u t) →
    FoldedMagnitude.oddSum u t ≡ FoldedMagnitude.oddPhaseRoot t *R star (FoldedMagnitude.oddSum u t) →
    Admission
  fromCoprimeCRT u t order cp =
    fromCRT u t (FoldedMagnitude.crtSplitUniform u t order cp)

  -- The conductor decomposition, coprimality, CRT factorization and
  -- full dyadic phase are produced internally. Only the odd phase
  -- remains in this uniform original admission entry.
  fromOddPhase : (∀ e t →
    FoldedMagnitude.M₀ ≡ twoPower (suc (suc e)) * FoldedMagnitude.oddOrder t →
    FoldedMagnitude.oddSum (twoPower (suc (suc e))) t ≡
    FoldedMagnitude.oddPhaseRoot t *R
      star (FoldedMagnitude.oddSum (twoPower (suc (suc e))) t)) → Admission
  fromOddPhase oddLaw with FoldedMagnitude.enlargedConductor
  ... | FoldedMagnitude.enlarged e t order cp =
    fromCoprimeCRT (twoPower (suc (suc e))) t order cp
      (FoldedMagnitude.dyadicPhaseUniform e t order) (oddLaw e t order)

  -- The remaining general odd law is now independent of the outer
  -- dyadic conductor. Its coefficient is coprime to the local order.
  -- LocalCRT.split and localOddSquarePhase provide its recursive
  -- cases; the odd-prime histogram base remains a genuine obligation.
  fromOddLocalLaw : (∀ t h c →
    FoldedMagnitude.M₀ ≡ FoldedMagnitude.oddOrder t * h →
    Cp.Coprime (FoldedMagnitude.oddOrder t) c →
    FoldedMagnitude.localGauss (FoldedMagnitude.oddOrder t) h c ≡
    FoldedMagnitude.oddPhaseRoot t *R
      star (FoldedMagnitude.localGauss (FoldedMagnitude.oddOrder t) h c)) →
    Admission
  fromOddLocalLaw oddLaw = fromOddPhase (λ e t order →
    oddLaw t (twoPower (suc (suc e))) (twoPower (suc (suc e)))
      (trans order (*-comm _ _))
      (Cp.sym (powerCoprimeOdd (suc (suc e)) t)))

  fromOddPrimeBase : (∀ t → Prime.Prime (FoldedMagnitude.oddOrder t) →
    FoldedMagnitude.OddLocalLaw t) → Admission
  fromOddPrimeBase base = fromOddLocalLaw (FoldedMagnitude.oddLawFromPrime base)

  fromOddPrimeHistogram : (∀ t → Prime.Prime (FoldedMagnitude.oddOrder t) →
    FoldedMagnitude.PrimeHistogram.Histogram t) → Admission
  fromOddPrimeHistogram hist = fromOddLocalLaw (FoldedMagnitude.oddLawFromHistogram hist)

  -- Concrete finite admission route. This is intentionally Maybe:
  -- correctness of success does not assert totality for all primes.
  admissionFromHistogram? : Maybe Admission
  admissionFromHistogram? with FoldedMagnitude.enlargedConductor
  ... | FoldedMagnitude.enlarged e t order cp
    with FoldedMagnitude.oddLawMaybe t
  ...   | nothing = nothing
  ...   | just law = just (fromCoprimeCRT (twoPower (suc (suc e))) t order cp
      (FoldedMagnitude.dyadicPhaseUniform e t order)
      (law (twoPower (suc (suc e))) (twoPower (suc (suc e)))
        (trans order (*-comm _ _)) (Cp.sym cp)))

  -- Conditional totality of the ORIGINAL finite admission producer.
  -- This pays the recursion/decision weld, not the prime arithmetic
  -- premises or a bit-polynomial bound on list materialization.
  admissionFromHistogramComplete :
    (∀ t → Prime.Prime (FoldedMagnitude.oddOrder t) →
      Σ (FoldedMagnitude.PrimeHistogram.Histogram t)
        (λ h → FoldedMagnitude.PrimeHistogram.histogram? t ≡ just h)) →
    Σ Admission (λ a → admissionFromHistogram? ≡ just a)
  admissionFromHistogramComplete base with FoldedMagnitude.enlargedConductor
  ... | FoldedMagnitude.enlarged e t order cp
    with FoldedMagnitude.oddLawMaybeComplete base t
  ...   | law , accepted rewrite accepted = _ , refl

  -- Uniform prime producers: the prime-1 case is impossible.
  nativePrimeHistogram : ∀ t → Prime.Prime (FoldedMagnitude.oddOrder t) →
    FoldedMagnitude.PrimeHistogram.Histogram t
  nativePrimeHistogram zero pr = ⊥-elim (Prime.¬prime[1] pr)
  nativePrimeHistogram (suc t) pr =
    FoldedMagnitude.PrimeHistogram.primeHistogram (suc t) pr
      (FoldedMagnitude.primeOddLarge (suc t) pr) (s≤s z≤n)

  nativePrimeHistogramComplete : ∀ t →
    Prime.Prime (FoldedMagnitude.oddOrder t) →
    Σ (FoldedMagnitude.PrimeHistogram.Histogram t)
      (λ h → FoldedMagnitude.PrimeHistogram.histogram? t ≡ just h)
  nativePrimeHistogramComplete zero pr = ⊥-elim (Prime.¬prime[1] pr)
  nativePrimeHistogramComplete (suc t) pr =
    FoldedMagnitude.PrimeHistogram.primeHistogramComplete (suc t) pr
      (FoldedMagnitude.primeOddLarge (suc t) pr) (s≤s z≤n)

  uniformAdmission : Admission
  uniformAdmission = fromOddPrimeHistogram nativePrimeHistogram

  uniformAdmissionComplete :
    Σ Admission (λ a → admissionFromHistogram? ≡ just a)
  uniformAdmissionComplete =
    admissionFromHistogramComplete nativePrimeHistogramComplete

  -- Original execution uses binary Fourier order. The odd conductor
  -- is then absent: the full Gauss sum is literally the dyadic factor.
  -- This entry does not require CRT enumeration or odd-prime phase.
  fromPowerTwo : ∀ e → suc n ≡ twoPower e → Admission
  fromPowerTwo e dimension = fromPhase (FoldedMagnitude.foldPhase fullPhase)
    where
      open FoldedMagnitude
      order : M₀ ≡ twoPower (suc (suc e)) * oddOrder zero
      order = trans D.fullOrderExact
        (trans (cong (4 *_) dimension)
          (trans (sym (dyadicShape e))
            (sym (*-identityʳ (twoPower (suc (suc e)))))))

      sameOrder : M₀ ≡ twoPower (suc (suc e))
      sameOrder = trans order (*-identityʳ _)

      sameTerm : ∀ k → square k ≡ P.rootPowerR
        (oddOrder zero * oddOrder zero * (k * k))
      sameTerm k = cong P.rootPowerR (sym (*-identityˡ (k * k)))

      sameSum : fullH ≡ dyadicSum (twoPower (suc (suc e))) zero
      sameSum = trans (prefixCong M₀ _ _ sameTerm)
        (cong (λ m → dyadicSum m zero) sameOrder)

      sameRoot : dyadicPhaseRoot zero ≡ iRoot
      sameRoot = cong P.rootPowerR (*-identityʳ (suc n))

      fullPhase : fullH ≡ iRoot *R star fullH
      fullPhase = trans sameSum
        (trans (dyadicPhaseUniform e zero order)
          (cong₂ _*R_ sameRoot (cong star (sym sameSum))))

  -- Independent local CRT acceptance, with actual permutation and
  -- local phase witnesses.  No check of final alpha reality, no
  -- matrix enumeration, and no assumed CRT split.  This is a finite
  -- acceptance path only; keep the uniform arithmetic proof debt.
  admitByLocalCRT : ∀ u t → FoldedMagnitude.M₀ ≡ u * FoldedMagnitude.oddOrder t →
    Maybe Admission
  admitByLocalCRT u t order with FoldedMagnitude.crtPermutation? u t |
    D.decReduced (FoldedMagnitude.dyadicSum u t)
      (FoldedMagnitude.dyadicPhaseRoot t *R star (FoldedMagnitude.dyadicSum u t)) |
    D.decReduced (FoldedMagnitude.oddSum u t)
      (FoldedMagnitude.oddPhaseRoot t *R star (FoldedMagnitude.oddSum u t))
  ... | yes perm | yes dyadic | yes odd =
    just (fromCRT u t (FoldedMagnitude.crtPermutationSplit u t order perm) dyadic odd)
  ... | _ | _ | _ = nothing

  admit : Maybe Admission
  admit with D.decReduced (star E.alphaR) E.alphaR
  ... | yes real = just (fromScalar nontrivialUniform
    (FoldedMagnitude.alphaSquareOfReal real) real)
  ... | no _ = nothing

  fromDegreeAndReal : 0 < length D.O.ps → star E.alphaR ≡ E.alphaR → Admission
  fromDegreeAndReal degree real =
    fromScalar (nontrivialFromDegree degree) (FoldedMagnitude.alphaSquareOfReal real) real

  -- Keep the native square and the reduction of its specified constant
  -- together. No external interpreter may replace the reduced beta by
  -- an unrelated literal without checking this second conservation law.
  betaInput : Poly
  betaInput = (Rat.1/_ (natQ (suc n)) {{Rat.≢-nonZero D.nNonzero}}) ∷ []

  betaReceipt : Σ Poly (λ q → ∀ x →
    eval x betaInput ≡ eval x (C.coefficients D.beta) ⊕ eval x C.p ⊗ eval x q)
  betaReceipt = Q.reduction betaInput

  admittedSquareReceipt : (h : Admission) → Σ Poly (λ q → ∀ x →
    eval x (C.coefficients E.alphaR) ⊗ eval x (C.coefficients E.alphaR) ≡
    eval x (C.coefficients D.beta) ⊕ eval x C.p ⊗ eval x q)
  admittedSquareReceipt h with squareReceipt E.alphaR
  ... | q , eq = q , λ x → trans (eq x)
    (cong (_⊕ eval x C.p ⊗ eval x q)
      (cong (eval x) (cong C.coefficients
        (D.Admission.alphaSquare (Admission.matrix h)))))

  -- Ordered table projection: one entry at each actual Fin index,
  -- retaining the raw expression as well as its reduced quotient.
  -- The executable projection erases the proof but not any data.
  record ForwardCell {T : Nat}
    (t : V.AmplitudeTable C.Reduced (suc n) T)
    (k : Fin.Fin (suc n)) (j : Fin.Fin (suc T)) : Set where
    field
      quotient : Poly
      conservation : ∀ x →
        eval x (rawTableForward t k j) ≡
        eval x (C.coefficients
          (V.tableLookup (V.vectorForwardTable D.authority t) k j))
        ⊕ eval x C.p ⊗ eval x quotient

  makeCell : ∀ {T} (t : V.AmplitudeTable C.Reduced (suc n) T) k j →
    ForwardCell t k j
  makeCell t k j with forwardReceipt t k j
  ... | q , eq = record { quotient = q ; conservation = eq }

  tableCoefficients : ∀ {T} → V.AmplitudeTable C.Reduced (suc n) T →
    List (List Poly)
  tableCoefficients {T} t = map (λ k → map
    (λ j → C.coefficients (V.tableLookup t k j)) (allFin (suc T)))
    (allFin (suc n))

  tableQuotients : ∀ {T} → V.AmplitudeTable C.Reduced (suc n) T →
    List (List Poly)
  tableQuotients {T} t = map (λ k → map
    (λ j → ForwardCell.quotient (makeCell t k j)) (allFin (suc T)))
    (allFin (suc n))

  tableRaw : ∀ {T} → V.AmplitudeTable C.Reduced (suc n) T →
    List (List Poly)
  tableRaw {T} t = map (λ k → map (rawTableForward t k)
    (allFin (suc T))) (allFin (suc n))

  -- Wire-neutral integer representation. Agda's actual rational
  -- numerator and positive denominator are retained without float
  -- conversion. The decoder/transport is an independent boundary.
  rationalWire : ℚ → Σ Agda.Builtin.Int.Int (λ _ → Nat)
  rationalWire x = Rat.↥ x , Rat.↧ₙ x

  polynomialWire : Poly → List (Σ Agda.Builtin.Int.Int (λ _ → Nat))
  polynomialWire = map rationalWire

  tableWire : List (List Poly) → List (List (List (Σ Agda.Builtin.Int.Int (λ _ → Nat))))
  tableWire = map (map polynomialWire)

  -- Whole prefix witness on the actual native Vec tables. Data is
  -- produced in the original Fin order, with the literal oracle
  -- target index retained separately for the receiving interpreter.
  module WholeReceipt {T : Nat} (h : Admission)
    (qNZ : B369.NonZero (suc n)) (tNZ : B369.NonZero T)
    (base : Nat) (input : V.AmplitudeTable C.Reduced (suc n) T) where

    prep = V.vectorForwardTable D.authority input
    interacted = V.vectorOracleTable qNZ tNZ base D.authority prep
    output = V.vectorForwardTable D.authority interacted

    preparationCell : ∀ k j → ForwardCell input k j
    preparationCell = makeCell input

    outputCell : ∀ k j → ForwardCell interacted k j
    outputCell = makeCell interacted

    oracleIndex : List (List Nat)
    oracleIndex = map (λ k → map (λ j → Fin.toℕ
      (V.oracleTargetIndex qNZ tNZ base k j)) (allFin (suc T)))
      (allFin (suc n))

    -- This is an ordered typed payload, not yet a wire-format
    -- specification or authenticated cross-kernel serialization.
    record Payload : Set where
      field
        modulus alpha betaConstant betaReduced alphaSquareQ betaQ : Poly
        initial prepared oracleTable finalTable : List (List Poly)
        preparationRaw preparationQ finalRaw finalQ : List (List Poly)
        targetIndices : List (List Nat)

    payload : Payload
    payload = record
      { modulus = C.p ; alpha = C.coefficients E.alphaR
      ; betaConstant = betaInput ; betaReduced = C.coefficients D.beta
      ; alphaSquareQ = fst (admittedSquareReceipt h)
      ; betaQ = fst betaReceipt
      ; initial = tableCoefficients input
      ; prepared = tableCoefficients prep
      ; oracleTable = tableCoefficients interacted
      ; finalTable = tableCoefficients output
      ; preparationRaw = tableRaw input
      ; preparationQ = tableQuotients input
      ; finalRaw = tableRaw interacted
      ; finalQ = tableQuotients interacted
      ; targetIndices = oracleIndex }

    -- Fixed field order for the wire-neutral integer payload.
    -- Group lengths are respectively 6 scalars, 8 tables, one chart.
    -- Shape, field order and dimension are not inferred from a hash.
    wireScalars : List (List (Σ Agda.Builtin.Int.Int (λ _ → Nat)))
    wireScalars = map polynomialWire
      (Payload.modulus payload ∷ Payload.alpha payload ∷
       Payload.betaConstant payload ∷ Payload.betaReduced payload ∷
       Payload.alphaSquareQ payload ∷ Payload.betaQ payload ∷ [])

    wireTables : List (List (List (List (Σ Agda.Builtin.Int.Int (λ _ → Nat)))))
    wireTables = map tableWire
      (Payload.initial payload ∷ Payload.prepared payload ∷
       Payload.oracleTable payload ∷ Payload.finalTable payload ∷
       Payload.preparationRaw payload ∷ Payload.preparationQ payload ∷
       Payload.finalRaw payload ∷ Payload.finalQ payload ∷ [])

    wireDimensions : List Nat
    wireDimensions = suc n ∷ suc T ∷ []

    wireOracle : List (List Nat)
    wireOracle = Payload.targetIndices payload


  module Accepted (h : Admission) where
    module S = Descend (Admission.modulusZero h)
    matrix = Admission.matrix h
    module Actual = D.WithStar matrix S.starZero S.starAdd S.starMul

    forwardZeroColumn : ∀ k → K.forward k Fin.zero ≡ E.alphaR
    forwardZeroColumn k rewrite *-zeroʳ (Fin.toℕ k) = D.mulRight E.alphaR

    inverseZeroRow : ∀ k → K.inverse Fin.zero k ≡ E.alphaR
    inverseZeroRow k = D.mulRight E.alphaR

    weightSum : ∀ {I : Set} (xs : List I) (f : I → C.Reduced) →
      W.sumWeights D.weights f xs ≡ K.sum xs f
    weightSum [] f = refl
    weightSum (x ∷ xs) f = cong (f x +R_) (weightSum xs f)

    -- The same normalized matrix diagonal pays the ORIGINAL uniform
    -- preparation's total algebraic mass, not an independent mass law.
    uniformNorm : W.sumWeights D.weights
      (λ _ → W.normSquared D.weights E.alphaR) (allFin (suc n)) ≡ one
    uniformNorm = trans (weightSum (allFin (suc n)) _)
      (trans (K.sumCong K.indices _ _ (λ k →
        trans (cong (_*R E.alphaR) (D.Admission.alphaReal matrix))
          (sym (cong₂ _*R_ (inverseZeroRow k) (forwardZeroColumn k)))))
        (D.Admission.left matrix Fin.zero Fin.zero))

    module Reachable {N} (qNZ : B369.NonZero (suc n))
      (nNZ : B369.NonZero N) (base : Nat) where
      module Oracle = D.Mass.Oracle qNZ nNZ base
      module Prep = Oracle.Preparation D.laws (D.inversion matrix)
        Actual.Born.totalPreserved

      reachableMassOne : ∀ tag → W.totalVectorWeight D.weights
        (Prep.Reach.final (Prep.Reach.uniform tag)) ≡ one
      reachableMassOne tag = trans (Prep.prefixMass (Prep.Reach.uniform tag))
        (trans (Prep.uniformMass tag) uniformNorm)

-- This supplies exact algebraic Gram and original oracle mass
-- preservation for admitted orders. Real positivity, faithful sign
-- interpretation, normalized division and event law remain separate.
