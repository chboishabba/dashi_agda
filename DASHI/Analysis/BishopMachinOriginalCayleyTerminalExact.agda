module DASHI.Analysis.BishopMachinOriginalCayleyTerminalExact where

-- Johl Brown / DASHI: source-level discharge of the TWO original
-- Bishop Machin Cayley evaluations, via finite diagonal convergence,
-- literal rational coefficient comparison and geometric error decay.
-- Original Bishop/Bridges, Murray/Csimma, Machin and Cauchy retain credit.
-- No composition/continuity/limit identity passed as an extra premise.
-- Exact-head Agda acceptance is outstanding.
open import Agda.Builtin.Nat using (Nat; suc)
open import Agda.Builtin.List using ([]; _∷_)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; -_; _≤_; _<_; ∣_∣; toℚᵘ)
import Data.Rational.Properties as QP
import Data.Nat.Properties as NP
open import Data.Rational.Tactic.RingSolver using (solve)
open import Relation.Nullary.Decidable.Core using (toWitness)
open import Relation.Binary.PropositionalEquality using (cong; sym; trans)
import Real as R
import RealProperties as RP
import Sequence as Seq
import DASHI.Analysis.BishopSetoidComplexExact as B
import DASHI.Analysis.BishopMachinRationalCayleyToOriginalComplexExact as Emb
import DASHI.Analysis.BishopMachinOriginalCayleyFinitePrefixExact as Prefix
import DASHI.Analysis.BishopMachinOriginalCayleyPrefixLimitExact as Limit
import DASHI.Analysis.BishopMachinOriginalAtanFiniteStageLimitExact as Stage
import DASHI.Analysis.BishopOriginalImaginaryDiagonalLimitExact as Diag
import DASHI.Analysis.BishopMachinFiniteCompositionSourceReadbackExact as Read
import DASHI.Analysis.BishopMachinPositivePolynomialReadbackExact as L
import DASHI.Analysis.BishopMachinPositivePolynomialTailExact as Tail
import DASHI.Analysis.BishopMachinTwoPointCayleyCompositionExact as Two
import DASHI.Analysis.BishopMachinCayleyCoefficientReceiverExact as Endpoints
import DASHI.Foundations.BishopMachinOriginalCayleyRationalPointAlgebraExact as Points
import DASHI.Mathematics.Algebra.CayleyDicksonRationalComplexQuaternionExact as Z
import DASHI.Physics.YangMills.YangMillsSubmissionBishopCutsetExact as Round11

embedOrder : ∀ {a b : ℚ} → a ≤ b → R._≤_ (Emb.embedQ a) (Emb.embedQ b)
embedOrder {a} {b} p = RP.p≤q⇒p⋆≤q⋆ (toℚᵘ a) (toℚᵘ b) (QP.toℚᵘ-mono-≤ p)

embedStrict : ∀ {a b : ℚ} → a < b → R._<_ (Emb.embedQ a) (Emb.embedQ b)
embedStrict {a} {b} p = RP.p<q⇒p⋆<q⋆ (toℚᵘ a) (toℚᵘ b) (QP.toℚᵘ-mono-< p)

embedAbs : ∀ q → R._≃_ (R.∣ Emb.embedQ q ∣) (Emb.embedQ ∣ q ∣)
embedAbs q with QP.≤-total 0ℚ q
... | inj₁ nn =
  RP.≃-trans (RP.0≤x⇒∣x∣≃x (embedOrder nn))
    (RP.≃-refl₂ (cong Emb.embedQ (sym (QP.0≤p⇒∣p∣≡p nn))))
... | inj₂ np =
  let nn = QP.neg-antimono-≤ np
  in RP.≃-trans (RP.≃-symm (RP.∣-x∣≃∣x∣ {x = Emb.embedQ q}))
    (RP.≃-trans (RP.∣-∣-cong (RP.≃-symm (Emb.embedNegate q)))
      (RP.≃-trans (RP.0≤x⇒∣x∣≃x (embedOrder nn))
        (RP.≃-refl₂ (cong Emb.embedQ
          (trans (sym (QP.0≤p⇒∣p∣≡p nn)) (QP.∣-p∣≡∣p∣ q))))))

embeddedDifferenceBound : ∀ a b r → ∣ a - b ∣ ≤ r →
  R._≤_ (R.∣ R._-_ (Emb.embedQ a) (Emb.embedQ b) ∣) (R.∣ Emb.embedQ r ∣)
embeddedDifferenceBound a b r p =
  RP.≤-trans
    (RP.≤-respˡ-≃
      (RP.≃-trans (RP.≃-symm (embedAbs (a - b)))
        (RP.∣-∣-cong (Emb.embedSubtract a b)))
      (embedOrder p))
    (RP.x≤∣x∣ {x = Emb.embedQ r})

positiveRadius : ∀ t → 0ℚ ≤ t → t < 1ℚ →
  R._<_ (R.∣ Emb.embedQ t ∣) R.1ℝ
positiveRadius t nn below = RP.<-respˡ-≃
  (RP.≃-symm (RP.0≤x⇒∣x∣≃x (embedOrder nn))) (embedStrict below)

errorQ : ℚ → Nat → ℚ
errorQ t n = Prefix.power t (suc n) * Tail.four

errorConverges : ∀ t → R._<_ (R.∣ Emb.embedQ t ∣) R.1ℝ →
  Seq._ConvergesTo_ (λ n → Emb.embedQ (errorQ t n)) R.0ℝ
errorConverges t inside =
  Seq.xₙ≃yₙ∧xₙ→x₀⇒yₙ→x₀
    (λ {(suc n) → RP.≃-refl₂ (cong Emb.embedQ
      (let a = Prefix.power t (suc n); b = Tail.four in solve (t ∷ a ∷ b ∷ [])))})
    (R.0ℝ , Limit.scaledPowerConverges t (t * Tail.four) inside)

shiftConverges : ∀ {f : Nat → R.ℝ} {z} →
  Seq._ConvergesTo_ f z → Seq._ConvergesTo_ (λ n → f (suc n)) z
shiftConverges {f} {z} p =
  Seq.xₙ⊆yₙ∧yₙ→y⇒xₙ→y
    (Seq.subseq* (suc , (λ n → RP.≃-refl) , (λ n → NP.n<1+n (suc n)))) (z , p)

rationalStage : ℚ → Nat → B.BishopComplex
rationalStage t n = Emb.embedOriginalComplex (L.eval (L.diagonal (suc n)) (L.it t))

rationalRead : ∀ inputs t n → B._≈C_ (rationalStage t n)
  (Diag.diagonalPhase inputs (Emb.embedQ t) (suc n))
rationalRead inputs t n =
  B.≈C-trans (Emb.embedOriginalComplexCongruent (L.diagonalEval t (suc n)))
    (Read.diagonalRead inputs t (suc n))

rationalSourceConverges : ∀ inputs t z →
  Stage.ComplexConverges (Diag.diagonalPhase inputs (Emb.embedQ t)) z →
  Stage.ComplexConverges (rationalStage t) z
rationalSourceConverges inputs t z conv =
  Seq.xₙ≃yₙ∧xₙ→x₀⇒yₙ→x₀
    (λ {(suc n) → RP.≃-symm (B.reEquivalent (rationalRead inputs t (suc n)))})
    (B.re z , shiftConverges (proj₁ conv))
  ,
  Seq.xₙ≃yₙ∧xₙ→x₀⇒yₙ→x₀
    (λ {(suc n) → RP.≃-symm (B.imEquivalent (rationalRead inputs t (suc n)))})
    (B.im z , shiftConverges (proj₂ conv))

-- All assumptions here are already-owned ordinary convergence witnesses
-- of the source diagonal and rational prefix, not an equality between
-- their limits. The finite difference inequality is the theorem above.
compareLimits : ∀ inputs t z q →
  0ℚ ≤ t → t ≤ Tail.half → t < 1ℚ →
  Stage.ComplexConverges (Diag.diagonalPhase inputs (Emb.embedQ t)) z →
  Limit.PrefixConverges t q →
  B._≈C_ z (Emb.embedOriginalComplex q)
compareLimits inputs t z q nn small below sourceConv prefixConv =
  Stage.complexLimitUnique (rationalStage t) z (Emb.embedOriginalComplex q)
    (rationalSourceConverges inputs t z sourceConv)
    (Stage.transportComparison (rationalStage t)
      (λ n → Emb.embedOriginalComplex (Prefix.prefix t n))
      (Emb.embedOriginalComplex q)
      (λ n → Emb.embedQ (errorQ t n))
      prefixConv (errorConverges t (positiveRadius t nn below))
      (λ n → embeddedDifferenceBound
        (Z.re (L.eval (L.diagonal (suc n)) (L.it t))) (Z.re (Prefix.prefix t n))
        (errorQ t n) (proj₁ (Tail.diagonalError t n nn small)))
      (λ n → embeddedDifferenceBound
        (Z.im (L.eval (L.diagonal (suc n)) (L.it t))) (Z.im (Prefix.prefix t n))
        (errorQ t n) (proj₂ (Tail.diagonalError t n nn small))))

fiveNN : 0ℚ ≤ Points.oneFifth
fiveNN = toWitness {a? = QP._≤?_ 0ℚ Points.oneFifth} _
fiveSmall : Points.oneFifth ≤ Tail.half
fiveSmall = toWitness {a? = QP._≤?_ Points.oneFifth Tail.half} _
fiveBelow : Points.oneFifth < 1ℚ
fiveBelow = toWitness {a? = QP._<?_ Points.oneFifth 1ℚ} _

twoThreeNineNN : 0ℚ ≤ Points.oneTwoHundredThirtyNinth
twoThreeNineNN = toWitness {a? = QP._≤?_ 0ℚ Points.oneTwoHundredThirtyNinth} _
twoThreeNineSmall : Points.oneTwoHundredThirtyNinth ≤ Tail.half
twoThreeNineSmall = toWitness {a? = QP._≤?_ Points.oneTwoHundredThirtyNinth Tail.half} _
twoThreeNineBelow : Points.oneTwoHundredThirtyNinth < 1ℚ
twoThreeNineBelow = toWitness {a? = QP._<?_ Points.oneTwoHundredThirtyNinth 1ℚ} _

-- These are the exact original input types previously left open.
-- Neither theorem takes a series-composition or a Cayley-value premise.
originalFive : (inputs : Round11.BishopCutset) → Two.OriginalAtanFiveCayleyEvaluation inputs
originalFive inputs =
  B.≈C-trans
    (compareLimits inputs Points.oneFifth (Two.expImag inputs (Two.double Two.atanFive))
      Points.cayleyAtOneFifth fiveNN fiveSmall fiveBelow
      (Diag.fiveDiagonalConverges inputs) Limit.fivePrefixLimit)
    (Emb.embedOriginalComplexCongruent Stage.fiveTargetSame)

original239 : (inputs : Round11.BishopCutset) → Two.OriginalAtan239CayleyEvaluation inputs
original239 inputs =
  B.≈C-trans
    (compareLimits inputs Points.oneTwoHundredThirtyNinth (Two.expImag inputs (Two.double Two.atan239))
      Points.cayleyAtOneTwoHundredThirtyNinth twoThreeNineNN twoThreeNineSmall twoThreeNineBelow
      (Diag.twoThreeNineDiagonalConverges inputs) Limit.twoThreeNinePrefixLimit)
    (Emb.embedOriginalComplexCongruent Stage.twoThreeNineTargetSame)

-- Reuse the existing selected Machin pi, quarter equality, first zero,
-- global sine sign, and two-pi-period proof consumer without new inputs.
module NativePi (inputs : Round11.BishopCutset) where
  open Endpoints.OriginalEndpoints inputs (originalFive inputs) (original239 inputs) public
