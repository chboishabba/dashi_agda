module DASHI.Analysis.BishopMachinPositiveCompositionCoefficientsExact where

-- Johl Brown / DASHI: exact all-degree composition coefficients after
-- the phase coordinate Z=iX. The original atan and factorial reciprocal
-- owners are reused. Formal finite Cauchy calculus only; no analytic
-- rearrangement or kernel execution claimed.
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using ([]; _∷_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_; fromℚᵘ)
import Data.Rational.Properties as QP
import Data.Rational.Unnormalised as U
import Data.Rational.Unnormalised.Properties as UP
import Data.Nat.Base as N
import Data.Nat.Properties as NP
open import Data.Rational.Tactic.RingSolver using (solve)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; sym; trans)
import DASHI.Analysis.RationalFiniteDegreeCauchyDerivativeExact as F
import DASHI.Foundations.BishopExponentialSeriesConvergenceExact as Exp
import DASHI.Foundations.BishopNatRealReciprocalSquareBaselExact as Rec
import DASHI.Mathematics.NumberTheory.FiniteNatRationalEmbeddingExact as NatEmb
open F using (Series; natQ; shift; sum; scale; zeroS; unitS; conv; pow; D)

normAdd : ∀ a b → fromℚᵘ (a U.+ b) ≡ fromℚᵘ a + fromℚᵘ b
normAdd a b = sym (QP.toℚᵘ-injective
  (UP.≃-trans (QP.toℚᵘ-homo-+ (fromℚᵘ a) (fromℚᵘ b))
    (UP.≃-trans (UP.+-cong (QP.toℚᵘ-fromℚᵘ a) (QP.toℚᵘ-fromℚᵘ b))
      (UP.≃-sym (QP.toℚᵘ-fromℚᵘ (a U.+ b))))))

normMul : ∀ a b → fromℚᵘ (a U.* b) ≡ fromℚᵘ a * fromℚᵘ b
normMul a b = sym (QP.toℚᵘ-injective
  (UP.≃-trans (QP.toℚᵘ-homo-* (fromℚᵘ a) (fromℚᵘ b))
    (UP.≃-trans (UP.*-cong (QP.toℚᵘ-fromℚᵘ a) (QP.toℚᵘ-fromℚᵘ b))
      (UP.≃-sym (QP.toℚᵘ-fromℚᵘ (a U.* b))))))

natRaw : ∀ n → natQ n ≡ fromℚᵘ (NatEmb.natAsRational n)
natRaw zero = refl
natRaw (suc n) =
  trans (cong (_+ 1ℚ) (natRaw n))
    (trans (sym (normAdd (NatEmb.natAsRational n) U.1ℚᵘ))
      (sym (QP.fromℚᵘ-cong (NatEmb.natAsRationalSuccessor n))))

recip : Nat → ℚ
recip n = fromℚᵘ (Rec.reciprocalNatRational n)

recipCancel : ∀ n → recip n * natQ (suc n) ≡ 1ℚ
recipCancel n = trans (cong (recip n *_) (natRaw (suc n)))
  (trans (sym (normMul (Rec.reciprocalNatRational n) (NatEmb.natAsRational (suc n))))
    (QP.fromℚᵘ-cong (Rec.reciprocalNatCancels n)))

cancelNat : ∀ n x y → natQ (suc n) * x ≡ natQ (suc n) * y → x ≡ y
cancelNat n x y p =
  trans (sym (read x)) (trans (cong (recip n *_) p) (read y))
  where
  read : ∀ a → recip n * (natQ (suc n) * a) ≡ a
  read a = trans
    (let r = recip n; k = natQ (suc n) in solve (r ∷ k ∷ a ∷ []))
    (trans (cong (_* a) (recipCancel n)) (solve (a ∷ [])))

fact : Nat → ℚ
fact n = fromℚᵘ (Exp.inverseFactorial n)

factorSucc : ∀ n → fact (suc n) ≡ recip n * fact n
factorSucc n = trans (QP.fromℚᵘ-cong (Exp.inverseFactorialSuccessor n))
  (normMul (Rec.reciprocalNatRational n) (Exp.inverseFactorial n))

factorCancel : ∀ n → natQ (suc n) * fact (suc n) ≡ fact n
factorCancel n =
  trans (cong (natQ (suc n) *_) (factorSucc n))
    (trans (let k = natQ (suc n); r = recip n; a = fact n in solve (k ∷ r ∷ a ∷ []))
      (trans (cong (_* fact n) (recipCancel n))
        (let a = fact n in solve (a ∷ []))))

expCut : Series → Nat → Series
expCut f zero = zeroS
expCut f (suc m) = sum (expCut f m) (scale (fact m) (pow f m))

Dzero : ∀ n → D zeroS n ≡ 0ℚ
Dzero n = let k = natQ (suc n) in solve (k ∷ [])

-- All finite outer cutoffs: derivative E_{m+1}=g' E_m.
expDerivative : ∀ f m n → D (expCut f (suc m)) n ≡ conv (D f) (expCut f m) n
expDerivative f zero n =
  trans (F.Dadd zeroS (scale (fact zero) unitS) n)
    (trans (cong₂ _+_ (Dzero n)
      (trans (F.Dscale (fact zero) unitS n) (cong (fact zero *_) (F.Dunit n))))
      (sym (F.convZeroR (D f) n)))
expDerivative f (suc m) n =
  trans (F.Dadd (expCut f (suc m)) (scale (fact (suc m)) (pow f (suc m))) n)
    (trans (cong₂ _+_ (expDerivative f m n)
      (trans (F.Dscale (fact (suc m)) (pow f (suc m)) n)
        (trans (cong (fact (suc m) *_) (F.powerDerivative f m n))
          (trans
            (let a = fact (suc m); b = natQ (suc m); c = conv (D f) (pow f m) n
             in solve (a ∷ b ∷ c ∷ []))
            (cong (_* conv (D f) (pow f m) n) (factorCancel m))))))
      (trans (cong (conv (D f) (expCut f m) n +_)
        (sym (F.convScaleR (fact m) (D f) (pow f m) n)))
        (sym (F.convAddR (D f) (expCut f m) (scale (fact m) (pow f m)) n))))

convCongBelow : ∀ f f' g g' n →
  (∀ k → k N.≤ n → f k ≡ f' k) →
  (∀ k → k N.≤ n → g k ≡ g' k) →
  conv f g n ≡ conv f' g' n
convCongBelow f f' g g' zero p q = cong₂ _*_ (p zero N.z≤n) (q zero N.z≤n)
convCongBelow f f' g g' (suc n) p q =
  cong₂ _+_ (cong₂ _*_ (p zero N.z≤n) (q (suc n) NP.≤-refl))
    (convCongBelow (shift f) (shift f') g g' n
      (λ k k≤n → p (suc k) (N.s≤s k≤n))
      (λ k k≤n → q k (NP.≤-trans k≤n (NP.n≤1+n n))))

convZeroBelowR : ∀ f g n → (∀ k → k N.≤ n → g k ≡ 0ℚ) → conv f g n ≡ 0ℚ
convZeroBelowR f g n p =
  trans (convCongBelow f f g zeroS n (λ _ _ → refl) p) (F.convZeroR f n)

-- The degree support of g^m starts at m when g(0)=0.
powBelow : ∀ f → f zero ≡ 0ℚ → ∀ m n → n N.< m → pow f m n ≡ 0ℚ
powBelow f f0 zero n ()
powBelow f f0 (suc m) zero p =
  trans (cong (_* pow f m zero) f0) (let a = pow f m zero in solve (a ∷ []))
powBelow f f0 (suc m) (suc n) (N.s≤s n<m) =
  trans (cong₂ _+_ (cong (_* pow f m (suc n)) f0)
    (convZeroBelowR (shift f) (pow f m) n
      (λ k k≤n → powBelow f f0 m k (NP.≤-trans (N.s≤s k≤n) n<m))))
    (let a = pow f m (suc n) in solve (a ∷ []))

cutStep : ∀ f → f zero ≡ 0ℚ → ∀ d m → d N.< m →
  expCut f (suc m) d ≡ expCut f m d
cutStep f f0 d m p =
  trans (cong (λ a → expCut f m d + fact m * a) (powBelow f f0 m d p))
    (let a = expCut f m d; b = fact m in solve (a ∷ b ∷ []))

cutStable : ∀ f → f zero ≡ 0ℚ → ∀ d {a b} → d N.< a → a N.≤′ b →
  expCut f b d ≡ expCut f a d
cutStable f f0 d p (N.≤′-reflexive refl) = refl
cutStable f f0 d p (N.≤′-step {n = n} q) =
  trans (cutStep f f0 d n (NP.≤-trans p (NP.≤′⇒≤ q)))
    (cutStable f f0 d p q)

coefficient : Series → Series
coefficient f n = expCut f (suc n) n

coefficientZero : ∀ f → coefficient f zero ≡ 1ℚ
coefficientZero f = refl

-- Finite stabilization removes the outer cutoff WITHOUT an infinite
-- summation. Only degrees <=n are read by the Cauchy coefficient.
coefficientRec : ∀ f → f zero ≡ 0ℚ → ∀ n →
  natQ (suc n) * coefficient f (suc n) ≡ conv (D f) (coefficient f) n
coefficientRec f f0 n =
  trans (expDerivative f (suc n) n)
    (convCongBelow (D f) (D f) (expCut f (suc n)) (coefficient f) n
      (λ _ _ → refl)
      (λ k k≤n → cutStable f f0 k NP.≤-refl (NP.≤⇒≤′ (N.s≤s k≤n))))

even : Nat → Bool
even zero = true
even (suc zero) = false
even (suc (suc n)) = even n

two : ℚ
two = 1ℚ + 1ℚ

-- The phase twist Z=iX turns 2i(-1)^k X^(2k+1)/(2k+1)
-- into 2 Z^(2k+1)/(2k+1). All nonzero coefficients are positive.
positiveAtan : Series
positiveAtan zero = 0ℚ
positiveAtan (suc n) with even n
... | true = two * recip n
... | false = 0ℚ

evenTwo : Series
evenTwo n with even n
... | true = two
... | false = 0ℚ

positiveDerivative : ∀ n → D positiveAtan n ≡ evenTwo n
positiveDerivative n with even n
... | true =
  trans (let a = natQ (suc n); b = recip n in solve (a ∷ b ∷ []))
    (trans (cong (two *_) (recipCancel n)) (solve []))
... | false = let a = natQ (suc n) in solve (a ∷ [])

canonical : Series
canonical zero = 1ℚ
canonical (suc n) = two

canonicalConv : ∀ n → conv evenTwo canonical n ≡ natQ (suc n) * two
canonicalConv zero = refl
canonicalConv (suc zero) = refl
canonicalConv (suc (suc n)) =
  trans (cong (λ a → two * two + (0ℚ * two + a)) (canonicalConv n))
    (let r = natQ (suc n) in solve (r ∷ []))

-- Strong induction over the retained prefix pays the complete
-- coefficient comparison for the actual finite Cauchy composition.
prefixExact : ∀ bound k → k N.≤ bound → coefficient positiveAtan k ≡ canonical k
prefixExact zero zero p = coefficientZero positiveAtan
prefixExact zero (suc k) ()
prefixExact (suc bound) zero p = coefficientZero positiveAtan
prefixExact (suc bound) (suc k) (N.s≤s k≤bound) =
  cancelNat k (coefficient positiveAtan (suc k)) two
    (trans (coefficientRec positiveAtan refl k)
      (trans (convCongBelow (D positiveAtan) evenTwo (coefficient positiveAtan) canonical k
        (λ j _ → positiveDerivative j)
        (λ j j≤k → prefixExact bound j (NP.≤-trans j≤k k≤bound)))
        (canonicalConv k)))

allCoefficients : ∀ k → coefficient positiveAtan k ≡ canonical k
allCoefficients k = prefixExact k k NP.≤-refl

allCutoffCoefficients : ∀ k {count} → k N.< count → expCut positiveAtan count k ≡ canonical k
allCutoffCoefficients k p =
  trans (cutStable positiveAtan refl k NP.≤-refl (NP.≤⇒≤′ p)) (allCoefficients k)
