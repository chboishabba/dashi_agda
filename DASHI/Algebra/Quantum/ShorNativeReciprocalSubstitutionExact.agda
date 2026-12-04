module DASHI.Algebra.Quantum.ShorNativeReciprocalSubstitutionExact where

-- Prove the arbitrary-input conjugation laws from a finite certificate
-- on the ACTUAL modulus, not from finite sampling of coefficient pairs.
-- All evaluation and remainder operations stay in the same reduced list.
open import DASHI.Core.Prelude
open import Data.List.Base using (length; replicate; _++_; allFin)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ)
import Data.Rational.Properties as RP
open import Relation.Nullary using (yes; no)
import Data.Fin.Base as Fin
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
import DASHI.Crypto.ShorFiniteVectorBornWeightsExact as W

open import Data.Rational.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; con; _:=_)
open import DASHI.Algebra.Quantum.ShorNativeAllOrderCarrierExact using (rawPower; rawPowerEval)
open import DASHI.Algebra.Quantum.ShorNativeProperProductExact using (binomialEval; DividesP; headDivides)
open import DASHI.Algebra.Quantum.ShorNativeFamilyIndexWeldExact using (BuiltThrough; builtZero; builtNext)
open import DASHI.Algebra.Quantum.ShorNativeMonicFactorReceiptExact using (factorList; factorListEval)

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
  regularDivisor p f (q , h) rf x zero = rf x
    (trans (cong (_*R x)
      (trans (starRespect f (mul p q)
        (λ t → trans (h t) (sym (evalMul t p q)))) (starMulRaw p q)))
      (trans (D.mulComm (starList p *R starList q) x)
        (trans (sym (D.mulAssoc x (starList p) (starList q)))
          (trans (cong (_*R starList q) (trans (D.mulComm x (starList p)) zero))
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

  record Admission : Set where
    field
      matrix : D.Admission
      modulusZero : starList C.p ≡ z

  admit : Maybe Admission
  admit with D.admit
  ... | just h = just (record { matrix = h ; modulusZero = modulusZeroUniform })
  ... | nothing = nothing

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
