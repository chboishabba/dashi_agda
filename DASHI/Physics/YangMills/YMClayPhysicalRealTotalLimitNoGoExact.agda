module DASHI.Physics.YangMills.YMClayPhysicalRealTotalLimitNoGoExact where

-- A concrete obstruction to reusing the old total-limit carrier as
-- genuine epsilon-N convergence. This is a real scalar counterexample,
-- not a claim about failure of any physical Wilson sequence.
-- Uses only the already-declared RealAnalysisAxioms order/ring fragment.

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Empty using (⊥)
open import Data.Nat.Base using (_≤_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Relation.Binary.PropositionalEquality using
  (cong; cong₂; sym; trans; subst)
open import DASHI.Foundations.RealAnalysisAxioms using
  (ℝ; 0ℝ; 1ℝ; _+ℝ_; _-ℝ_; absℝ; _≤ℝ_; _<ℝ_;
   zeroLtOne; oneNonnegative; addNonnegative; positiveAddRight;
   notLeOfLt; ≤ℝ-trans; +-mono-≤; +-identityʳ; subAddCancel;
   absOfNonnegative; absAddSubadditive; subAddCancelMiddle;
   absNeg; negℝ-sub)
import DASHI.Physics.YangMills.BalabanClayT5PhysicalMeasureGramContinuityExact as Gram
open import DASHI.Foundations.RealAnalysisAxioms using (_*ℝ_)

two : ℝ
two = 1ℝ +ℝ 1ℝ

three : ℝ
three = two +ℝ 1ℝ

oscillating : Nat → ℝ
oscillating zero = 0ℝ
oscillating (suc zero) = three
oscillating (suc (suc n)) = oscillating n

evenIndex : Nat → Nat
evenIndex zero = zero
evenIndex (suc n) = suc (suc (evenIndex n))

indexBelowEven : ∀ n → n ≤ evenIndex n
indexBelowEven zero = z≤n
indexBelowEven (suc n) =
  NP.≤-trans (s≤s (indexBelowEven n)) (NP.n≤1+n (suc (evenIndex n)))

oscAtEven : ∀ n → oscillating (evenIndex n) ≡ 0ℝ
oscAtEven zero = refl
oscAtEven (suc n) = oscAtEven n

oscAtOdd : ∀ n → oscillating (suc (evenIndex n)) ≡ three
oscAtOdd zero = refl
oscAtOdd (suc n) = oscAtOdd n

absThreeMinusZero : absℝ (three -ℝ 0ℝ) ≡ three
absThreeMinusZero =
  trans
    (cong absℝ
      (trans (sym (+-identityʳ (three -ℝ 0ℝ)))
        (subAddCancel three 0ℝ)))
    (absOfNonnegative
      (addNonnegative (addNonnegative oneNonnegative oneNonnegative)
        oneNonnegative))

absDifferenceSymmetric : ∀ a b → absℝ (a -ℝ b) ≡ absℝ (b -ℝ a)
absDifferenceSymmetric a b =
  trans (sym (absNeg (a -ℝ b))) (cong absℝ (negℝ-sub a b))

-- Definitionally the same epsilon-N predicate used by the native E1
-- module. Kept here without any Wilson/group/measure parameters.
EpsilonConverges : (Nat → ℝ) → ℝ → Set
EpsilonConverges sequence target =
  ∀ epsilon → 0ℝ <ℝ epsilon →
    Σ Nat (λ threshold → ∀ n → threshold ≤ n →
      absℝ (sequence n -ℝ target) ≤ℝ epsilon)

oscillationHasNoEpsilonLimit :
  ∀ target → EpsilonConverges oscillating target → ⊥
oscillationHasNoEpsilonLimit target converges
  with converges 1ℝ zeroLtOne
... | threshold , tail =
  let
    lo = evenIndex threshold
    hi = suc lo
    loBeyond = indexBelowEven threshold
    hiBeyond = NP.≤-trans loBeyond (NP.n≤1+n lo)
    loError = tail lo loBeyond
    hiError = tail hi hiBeyond
    reversedLo = subst (λ value → value ≤ℝ 1ℝ)
      (absDifferenceSymmetric (oscillating lo) target) loError
    differenceBound =
      ≤ℝ-trans
        (subst (λ x → absℝ x ≤ℝ
          absℝ (oscillating hi -ℝ target)
            +ℝ absℝ (target -ℝ oscillating lo))
          (subAddCancelMiddle (oscillating hi) target (oscillating lo))
          (absAddSubadditive
            (oscillating hi -ℝ target) (target -ℝ oscillating lo)))
        (+-mono-≤ hiError reversedLo)
    differenceIsThree = trans
      (cong absℝ (cong₂ _-ℝ_ (oscAtOdd threshold) (oscAtEven threshold)))
      absThreeMinusZero
    impossible = subst (λ value → value ≤ℝ two)
      differenceIsThree differenceBound
  in notLeOfLt (positiveAddRight {a = two} zeroLtOne) impossible

-- In particular, the universal total limit field of the legacy Gram
-- algebra cannot be transported to genuine physical convergence.
-- A selected-sequence convergence predicate or direct OS proof must be
-- used instead; an opaque chosen limit is not epsilon convergence.
legacyGramCannotBeGenuineEpsilon :
  (algebra : Gram.ScalarConvergenceAlgebra ℝ 0ℝ _+ℝ_ _*ℝ_) →
  (∀ sequence target → Gram.Converges algebra sequence target →
    EpsilonConverges sequence target) →
  ⊥
legacyGramCannotBeGenuineEpsilon algebra sound =
  oscillationHasNoEpsilonLimit (Gram.limit algebra oscillating)
    (sound oscillating (Gram.limit algebra oscillating)
      (Gram.sequenceConvergesToLimit algebra oscillating))
