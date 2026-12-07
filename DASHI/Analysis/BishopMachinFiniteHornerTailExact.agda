module DASHI.Analysis.BishopMachinFiniteHornerTailExact where

-- Johl Brown / DASHI: actual weighted finite-degree comparison.
-- Horner evaluation at it rotates coordinate errors and multiplies
-- them by t. No infinite sum or external analytic error law.
-- Uses the native all-cutoff positive coefficient domination.

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Integer.Base using (+_)
open import Data.Rational.Unnormalised as Q using (0ℚᵘ; 1ℚᵘ; _/_)
import Data.Rational.Unnormalised.Properties as QP
open import Relation.Nullary.Decidable.Core using (toWitness)
import Real as R
import RealProperties as RP
import Sequence as Seq
import DASHI.Analysis.BishopOriginalFiniteCauchyWeightedExact as S
import DASHI.Analysis.BishopOriginalFiniteDividedPowerChainExact as D
import DASHI.Analysis.BishopMachinOriginalPositiveCoefficientExact as M
import DASHI.Analysis.BishopMachinOriginalPositiveCoefficientBoundExact as B
import DASHI.Analysis.BishopOriginalFinitePolynomialEvaluationExact as E
import DASHI.Analysis.BishopComplexSeriesConvergenceExact as C
import DASHI.Moonshine.AbelBishopFactorialComplexImaginaryAxisTwoStepExact as Axis

open S using (Series; _≤_; z≤; s≤; shift)
open RP using (≃-refl; ≃-symm; ≃-trans)
open R using (_*_; _≃_; 0ℝ; 1ℝ)

four eight half : R.ℝ
four = R._⋆ (+ 4 / 1)
eight = R._⋆ (+ 8 / 1)
half = R._⋆ (+ 1 / 2)

fourNN : R.NonNegative four
fourNN = RP.0≤x⇒nonNegx (RP.p≤q⇒p⋆≤q⋆ 0ℚᵘ (+ 4 / 1) (QP.nonNegative⁻¹ (+ 4 / 1)))

eightNN : R.NonNegative eight
eightNN = RP.0≤x⇒nonNegx (RP.p≤q⇒p⋆≤q⋆ 0ℚᵘ (+ 8 / 1) (QP.nonNegative⁻¹ (+ 8 / 1)))

oneBelowTwo : R._≤_ 1ℝ M.two
oneBelowTwo = RP.p≤q⇒p⋆≤q⋆ 1ℚᵘ (+ 2 / 1)
  (toWitness {a? = QP._≤?_ 1ℚᵘ (+ 2 / 1)} _)

twoBelowFour : R._≤_ M.two four
twoBelowFour = RP.p≤q⇒p⋆≤q⋆ (+ 2 / 1) (+ 4 / 1)
  (toWitness {a? = QP._≤?_ (+ 2 / 1) (+ 4 / 1)} _)

zeroBelowFour : R._≤_ 0ℝ four
zeroBelowFour = RP.nonNegx⇒0≤x fourNN

canonicalBound : ∀ j → R._≤_ (R.∣ M.canonical j ∣) M.two
canonicalBound zero = RP.≤-respˡ-≃ (≃-symm (RP.nonNegx⇒∣x∣≃x B.oneNN)) oneBelowTwo
canonicalBound (suc j) = RP.≤-respˡ-≃ (≃-symm (RP.nonNegx⇒∣x∣≃x B.twoNN)) RP.≤-refl

bounded : Series → Set
bounded a = ∀ j → R._≤_ (R.∣ a j ∣) M.two

outerBound : ∀ d m → bounded (D.outer (M.truncate M.input d) m)
outerBound d m zero = RP.≤-trans (B.coefficientAbsoluteBound d m zero) oneBelowTwo
outerBound d m (suc j) = B.coefficientAbsoluteBound d m (suc j)

absSub : ∀ x y → R._≤_ (R.∣ R._-_ x y ∣) (R._+_ (R.∣ x ∣) (R.∣ y ∣))
absSub x y = RP.≤-respʳ-≃
  (RP.+-cong ≃-refl (RP.∣-x∣≃∣x∣ {x = y}))
  (RP.∣x+y∣≤∣x∣+∣y∣ x (R.-_ y))

module AtRadius (t : R.ℝ) (tnn : R.NonNegative t) (small : R._≤_ t half) where

  z : C.BishopComplex
  z = Axis.imaginaryAxis t

  mulAbsBound : ∀ v b → R._≤_ (R.∣ v ∣) b → R._≤_ (R.∣ t * v ∣) (t * b)
  mulAbsBound v b vb = RP.≤-respˡ-≃
    (≃-symm (≃-trans (RP.∣x*y∣≃∣x∣*∣y∣ t v)
      (RP.*-cong (RP.nonNegx⇒∣x∣≃x tnn) ≃-refl)))
    (RP.*-monoˡ-≤-nonNeg vb tnn)

  tFour : R._≤_ (t * four) M.two
  tFour = RP.≤-respʳ-≃
    (let open RP.ℝ-Solver in solve 0
      (Κ (+ 1 / 2) ⊗ Κ (+ 4 / 1) ⊜ Κ (+ 2 / 1)) ≃-refl)
    (RP.*-monoʳ-≤-nonNeg small fourNN)

  realStep : ∀ a n → C.re (E.eval z a (suc n)) ≃
    R._-_ (a zero) (t * C.im (E.eval z (shift a) n))
  realStep a n = let open RP.ℝ-Solver in solve 4
    (λ a t x y → a ⊕ (Κ 0ℚᵘ ⊗ x ⊖ t ⊗ y) ⊜ a ⊖ t ⊗ y)
    ≃-refl (a zero) t (C.re (E.eval z (shift a) n)) (C.im (E.eval z (shift a) n))

  imagStep : ∀ a n → C.im (E.eval z a (suc n)) ≃ t * C.re (E.eval z (shift a) n)
  imagStep a n = let open RP.ℝ-Solver in solve 3
    (λ t x y → Κ 0ℚᵘ ⊕ (Κ 0ℚᵘ ⊗ y ⊕ t ⊗ x) ⊜ t ⊗ x)
    ≃-refl t (C.re (E.eval z (shift a) n)) (C.im (E.eval z (shift a) n))

  FourBound : C.BishopComplex → Set
  FourBound w = R._≤_ (R.∣ C.re w ∣) four × R._≤_ (R.∣ C.im w ∣) four

  -- Induction on the actual finite Horner depth, uniform in the
  -- truncation. Two plus t*four <= four; no cancellation needed.
  evalBound : ∀ a → bounded a → ∀ n → FourBound (E.eval z a n)
  evalBound a ab zero =
    RP.≤-respˡ-≃ (≃-symm (RP.nonNegx⇒∣x∣≃x B.zeroNN)) zeroBelowFour ,
    RP.≤-respˡ-≃ (≃-symm (RP.nonNegx⇒∣x∣≃x B.zeroNN)) zeroBelowFour
  evalBound a ab (suc n) =
    let
      old = E.eval z (shift a) n
      oldBound = evalBound (shift a) (λ j → ab (suc j)) n
      reBound = mulAbsBound (C.re old) four (proj₁ oldBound)
      imBound = mulAbsBound (C.im old) four (proj₂ oldBound)
      open RP.ℝ-Solver
    in
    RP.≤-respˡ-≃ (≃-symm (RP.∣-∣-cong (realStep a n)))
      (RP.≤-trans (absSub (a zero) (t * C.im old))
        (RP.≤-respʳ-≃ (solve 0 (Κ (+ 2 / 1) ⊕ Κ (+ 2 / 1) ⊜ Κ (+ 4 / 1)) ≃-refl)
          (RP.+-mono-≤ (ab zero) (RP.≤-trans imBound tFour))))
    ,
    RP.≤-respˡ-≃ (≃-symm (RP.∣-∣-cong (imagStep a n)))
      (RP.≤-trans reBound (RP.≤-trans tFour twoBelowFour))

  budget : Nat → R.ℝ
  budget n = eight * R.pow t n

  budgetStep : ∀ n → t * budget n ≃ budget (suc n)
  budgetStep n = let open RP.ℝ-Solver in solve 2
    (λ t p → t ⊗ (Κ (+ 8 / 1) ⊗ p) ⊜ Κ (+ 8 / 1) ⊗ (p ⊗ t))
    ≃-refl t (R.pow t n)

  realDiff : ∀ a b p q → a zero ≃ b zero →
    R._-_ (C.re (E.eval z a (suc p))) (C.re (E.eval z b (suc q))) ≃
      R.-_ (t * R._-_ (C.im (E.eval z (shift a) p)) (C.im (E.eval z (shift b) q)))
  realDiff a b p q headEq =
    let
      x = C.im (E.eval z (shift a) p)
      y = C.im (E.eval z (shift b) q)
      open RP.ℝ-Solver
    in
    ≃-trans (RP.+-cong (realStep a p) (RP.-‿cong (realStep b q)))
      (≃-trans (RP.+-cong (RP.+-cong headEq ≃-refl) ≃-refl)
        (solve 4 (λ h t x y → (h ⊖ t ⊗ x) ⊖ (h ⊖ t ⊗ y) ⊜ ⊝ (t ⊗ (x ⊖ y)))
          ≃-refl (b zero) t x y))

  imagDiff : ∀ a b p q →
    R._-_ (C.im (E.eval z a (suc p))) (C.im (E.eval z b (suc q))) ≃
      t * R._-_ (C.re (E.eval z (shift a) p)) (C.re (E.eval z (shift b) q))
  imagDiff a b p q =
    ≃-trans (RP.+-cong (imagStep a p) (RP.-‿cong (imagStep b q)))
      (let open RP.ℝ-Solver in solve 3
        (λ t x y → t ⊗ x ⊖ t ⊗ y ⊜ t ⊗ (x ⊖ y)) ≃-refl t
        (C.re (E.eval z (shift a) p)) (C.re (E.eval z (shift b) q)))

  ErrorBound : Nat → C.BishopComplex → C.BishopComplex → Set
  ErrorBound n x y =
    R._≤_ (R.∣ R._-_ (C.re x) (C.re y) ∣) (budget n) ×
    R._≤_ (R.∣ R._-_ (C.im x) (C.im y) ∣) (budget n)

  -- Each common leading coefficient gives one exact contraction
  -- step. This is the finite tail estimate, at arbitrary cutoffs.
  evalDifference : ∀ a b → bounded a → bounded b → ∀ n p q →
    n ≤ p → n ≤ q →
    (∀ j → suc j ≤ n → a j ≃ b j) →
    ErrorBound n (E.eval z a p) (E.eval z b q)
  evalDifference a b ab bb zero p q lp lq eq =
    let
      x = E.eval z a p
      y = E.eval z b q
      ax = evalBound a ab p
      by = evalBound b bb q
      open RP.ℝ-Solver
      sum4 : R._+_ four four ≃ budget zero
      sum4 = solve 0 (Κ (+ 4 / 1) ⊕ Κ (+ 4 / 1) ⊜ Κ (+ 8 / 1) ⊗ Κ 1ℚᵘ) ≃-refl
    in
    RP.≤-trans (absSub (C.re x) (C.re y))
      (RP.≤-respʳ-≃ sum4 (RP.+-mono-≤ (proj₁ ax) (proj₁ by))) ,
    RP.≤-trans (absSub (C.im x) (C.im y))
      (RP.≤-respʳ-≃ sum4 (RP.+-mono-≤ (proj₂ ax) (proj₂ by)))
  evalDifference a b ab bb (suc n) zero q () lq eq
  evalDifference a b ab bb (suc n) (suc p) zero lp () eq
  evalDifference a b ab bb (suc n) (suc p) (suc q) (s≤ lp) (s≤ lq) eq =
    let
      x = E.eval z (shift a) p
      y = E.eval z (shift b) q
      old = evalDifference (shift a) (shift b) (λ j → ab (suc j)) (λ j → bb (suc j))
        n p q lp lq (λ j le → eq (suc j) (s≤ le))
      re = R._-_ (C.re x) (C.re y)
      im = R._-_ (C.im x) (C.im y)
    in
    RP.≤-respˡ-≃ (≃-symm (≃-trans (RP.∣-∣-cong (realDiff a b p q (eq zero (s≤ z≤))))
      (RP.∣-x∣≃∣x∣ {x = t * im})))
      (RP.≤-respʳ-≃ (budgetStep n) (mulAbsBound im (budget n) (proj₂ old))) ,
    RP.≤-respˡ-≃ (≃-symm (RP.∣-∣-cong (imagDiff a b p q)))
      (RP.≤-respʳ-≃ (budgetStep n) (mulAbsBound re (budget n) (proj₁ old)))

  -- Concrete original inner/outer polynomial comparison through degree n.
  -- The conservative Horner support count is padded beyond n+1.
  finiteCompositionTail : ∀ d m n → n ≤ d → n ≤ m →
    ErrorBound (suc n)
      (E.eval z (D.outer (M.truncate M.input d) m) (suc n + E.outerCount (suc d) m))
      (E.eval z M.canonical (suc n))
  finiteCompositionTail d m n nd nm =
    evalDifference (D.outer (M.truncate M.input d) m) M.canonical (outerBound d m) canonicalBound
      (suc n) (suc n + E.outerCount (suc d) m) (suc n)
      (B.lePlusLeft (suc n) (E.outerCount (suc d) m)) (S.leRefl (suc n))
      (λ j → λ {(s≤ le) → M.actualTruncatedCoefficient d m j (E.leTrans le nd) (E.leTrans le nm)})
