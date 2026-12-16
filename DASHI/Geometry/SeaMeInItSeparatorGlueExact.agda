module DASHI.Geometry.SeaMeInItSeparatorGlueExact where

open import DASHI.Core.Prelude
import DASHI.Geometry.SeaMeInItBoundaryConditionedSearchExact as Search
import DASHI.Analysis.BlockSchurStructure as Schur

-- JMD / DASHI: a separator is the restriction of actual nodal state
-- to shared incidence. Classical domain decomposition / Schur elimination
-- is prior art; no nonlinear coercivity or contact law is inferred.
module Glue {Node State : Set}
  (left right : Node → Set)
  (boundary : Node → Set)
  (shared : ∀ n → left n → right n → boundary n) where

  Left : Set
  Left = (n : Node) → left n → State

  Right : Set
  Right = (n : Node) → right n → State

  Trace : Set
  Trace = (n : Node) → boundary n → State

  record Compatible (b : Trace) : Set where
    field
      l : Left
      r : Right
      l-trace : ∀ n (i : left n) (j : right n) →
        l n i ≡ b n (shared n i j)
      r-trace : ∀ n (i : left n) (j : right n) →
        r n j ≡ b n (shared n i j)

  open Compatible

  sharedAgreement : ∀ {b} (c : Compatible b)
    (n : Node) (i : left n) (j : right n) → l c n i ≡ r c n j
  sharedAgreement c n i j =
    trans (l-trace c n i j) (sym (r-trace c n i j))

  mismatchRefuses : ∀ {b} (c : Compatible b)
    (n : Node) (i : left n) (j : right n) →
    (l c n i ≡ r c n j → ⊥) → ⊥
  mismatchRefuses c n i j neq = neq (sharedAgreement c n i j)

  restrictGlobal : (g : Node → State) → Trace
  restrictGlobal g n _ = g n

  assembleGlobal : (g : Node → State) → Compatible (restrictGlobal g)
  assembleGlobal g = record
    { l = λ n _ → g n
    ; r = λ n _ → g n
    ; l-trace = λ n i j → refl
    ; r-trace = λ n i j → refl }



  -- The reverse construction is not just a compatibility certificate:
  -- given covered incidence and proof-independent local node values,
  -- actually reopen one global nodal assignment.
  module Reopen
    (covered : (n : Node) → left n ⊎ right n)
    {b : Trace} (c : Compatible b)
    (leftProofIndependent : ∀ n (i j : left n) → l c n i ≡ l c n j)
    (rightProofIndependent : ∀ n (i j : right n) → r c n i ≡ r c n j)
    where

    global : Node → State
    global n with covered n
    ... | inj₁ i = l c n i
    ... | inj₂ j = r c n j

    leftReadback : (n : Node) (i : left n) → global n ≡ l c n i
    leftReadback n i with covered n
    ... | inj₁ j = leftProofIndependent n j i
    ... | inj₂ j = sym (sharedAgreement c n i j)

    rightReadback : (n : Node) (j : right n) → global n ≡ r c n j
    rightReadback n j with covered n
    ... | inj₁ i = sharedAgreement c n i j
    ... | inj₂ i = rightProofIndependent n i j

    -- Two original regional factors read the SAME reopened carrier.
    -- Neither observation is replaced by a boundary-only proxy.
    regionalFactorReadback :
      (n m : Node) (i : left n) (j : right m) →
      (observeL observeR : State → Nat) →
      observeL (global n) + observeR (global m) ≡
      observeL (l c n i) + observeR (r c m j)
    regionalFactorReadback n m i j observeL observeR =
      cong₂ _+_
        (cong observeL (leftReadback n i))
        (cong observeR (rightReadback m j))

    sharedFactorReadback :
      (n : Node) (i : left n) (j : right n) →
      (observeL observeR : State → Nat) →
      observeL (l c n i) + observeR (r c n j) ≡
      observeL (global n) + observeR (global n)
    sharedFactorReadback n i j observeL observeR =
      sym (regionalFactorReadback n n i j observeL observeR)

-- Indexed table elimination: replacing an interior realization by a
-- no-more-expensive realization with the SAME retained separator state
-- preserves all boundary-conditioned feasible continuations.  This is
-- the local pruning law used before the original finite minimum owner.
module Dominance {State Design Continuation : Set}
  (trace : Design → State)
  (allowed : State → Continuation → Set)
  (localCost : Design → Nat)
  (outsideCost : State → Continuation → Nat) where

  replaceFeasible : ∀ {old new : Design} {k : Continuation} →
    trace old ≡ trace new →
    allowed (trace old) k → allowed (trace new) k
  replaceFeasible {k = k} eq ok = subst (λ s → allowed s k) eq ok

  replaceNoLarger : ∀ {old new : Design} (k : Continuation) →
    trace old ≡ trace new → localCost new ≤ localCost old →
    localCost new + outsideCost (trace new) k ≤
    localCost old + outsideCost (trace old) k
  replaceNoLarger k refl lower = +-mono-≤ lower ≤-refl

-- Exact Schur socket from the existing domain-neutral owner, not a new
-- asserted inverse. Concrete thermal FEM supplies the blocks and solve.
thermalSchurDefinition : ∀ {V : Set} (B : Schur.BlockSchurStructure V) →
  Schur.schurComplement B ≡
  Schur.subtract B (Schur.dBlock B)
    (Schur.compose B (Schur.cBlock B)
      (Schur.compose B (Schur.aInverse B) (Schur.bBlock B)))
thermalSchurDefinition B = trans (Schur.schurDefinition B)
  (cong (Schur.subtract B (Schur.dBlock B)) (Schur.crossDefinition B))


-- Prior art: Nikolaus Demmel, Christiane Sommer, Daniel Cremers,
-- Vladyslav Usenko, Square Root Bundle Adjustment for Large-Scale
-- Reconstruction (CVPR 2021), DOI 10.1109/CVPR46437.2021.01155.
-- Square-root Schur seam: exact rational scalar identities underlying
-- local orthogonal elimination. RTX donor: RTXCoherentTransportExact.
-- PositiveSchurExact at f75d5ec184f33a0aff64a317cab5111f1b169745.
-- These identities do not assert a floating QR factorization, a
-- positive-definite pivot, or convergence of a constrained solver.
module SquareRootSchurExact where
  open import Data.Rational.Base using (ℚ; _-_)
    renaming (_+_ to _+q_; _*_ to _*q_)
  open import Data.Rational.Tactic.RingSolver using (solve-∀)

  -- Two-coordinate orthogonal transform preserves squared norm
  -- when the rotation coefficients have unit squared mass.
  orthogonalSquaredMass : ∀ (a b x y : ℚ) →
    (a *q x +q b *q y) *q (a *q x +q b *q y) +q
    (a *q y - b *q x) *q (a *q y - b *q x) ≡
    (a *q a +q b *q b) *q (x *q x +q y *q y)
  orthogonalSquaredMass a b x y = solve-∀

  -- Same physical equations after cleared-denominator elimination.
  -- Retain the original interior residual as well as the separator
  -- residual; a vanishing reduced residual alone is insufficient.
  clearedSeparatorResidual : ∀ (p b c d x y f g : ℚ) →
    p *q (c *q x +q d *q y - g) -
    c *q (p *q x +q b *q y - f) ≡
    (p *q d - c *q b) *q y - (p *q g - c *q f)
  clearedSeparatorResidual p b c d x y f g = solve-∀

  -- Fixed operator and separator: changed RHS induces a signed local
  -- correction. A changed operator is not covered by this identity.
  retainedInteriorRHS : ∀ (q b b′ a s : ℚ) →
    q *q (b′ - a *q s) - q *q (b - a *q s) ≡ q *q (b′ - b)
  retainedInteriorRHS q b b′ a s = solve-∀


  -- The correction pays the ORIGINAL residual as well as coefficient
  -- and RHS edits. Scalar ring seam; matrices and norm bounds remain
  -- separate analytic obligations.
  editedEquationResidual : ∀ (h h′ x dx b b′ : ℚ) →
    h′ *q (x +q dx) - b′ ≡
    (h *q x - b) +q (h′ - h) *q x - (b′ - b) +q h′ *q dx
  editedEquationResidual h h′ x dx b b′ = solve-∀

  -- Project the new equation at the retained separator, not just the
  -- RHS difference. The unchanged coefficient case is included.
  projectedCorrectionResidual : ∀ (p a s ds b : ℚ) →
    p *q (b - a *q (s +q ds)) ≡
    p *q (b - a *q s) - (p *q a) *q ds
  projectedCorrectionResidual p a s ds b = solve-∀

-- Reuse an interior factor only on equality of the actual operator
-- readback, independent of changes to other separator coefficients.
-- This is an equality transport law, not a numerical QR theorem.
module FixedInteriorReuse {Block Factor : Set}
  (valid : Block → Factor → Set) where
  reuseOnEqualBlock : ∀ {old new : Block} {factor : Factor} →
    old ≡ new → valid old factor → valid new factor
  reuseOnEqualBlock {factor = factor} eq proof =
    subst (λ block → valid block factor) eq proof


-- Recursive separator minimization: each reduction carries a lower
-- bound for every original state AND a realizing readback for every
-- reduced state. Compose those witnesses, not only the reduced cost.
-- Finite Nat cost abstraction; QR/real least squares must instantiate
-- the lower and readback premises separately.
module NestedMinimum {Fine Mid Coarse : Set}
  (fineCost : Fine → Nat) (midCost : Mid → Nat) (coarseCost : Coarse → Nat)
  (restrictFine : Fine → Mid) (restrictMid : Mid → Coarse)
  (reopenFine : Mid → Fine) (reopenMid : Coarse → Mid)
  (fineLower : ∀ x → midCost (restrictFine x) ≤ fineCost x)
  (midLower : ∀ x → coarseCost (restrictMid x) ≤ midCost x)
  (fineRealizes : ∀ x → fineCost (reopenFine x) ≡ midCost x)
  (midRealizes : ∀ x → midCost (reopenMid x) ≡ coarseCost x) where

  nestedLower : ∀ x →
    coarseCost (restrictMid (restrictFine x)) ≤ fineCost x
  nestedLower x = ≤-trans (midLower (restrictFine x)) (fineLower x)

  nestedRealizes : ∀ x →
    fineCost (reopenFine (reopenMid x)) ≡ coarseCost x
  nestedRealizes x = trans (fineRealizes (reopenMid x)) (midRealizes x)

  nestedMinimum : (root : Coarse) →
    (∀ x → coarseCost root ≤ coarseCost x) →
    ∀ y → fineCost (reopenFine (reopenMid root)) ≤ fineCost y
  nestedMinimum root minimal y =
    subst (λ n → n ≤ fineCost y) (sym (nestedRealizes root))
      (≤-trans (minimal (restrictMid (restrictFine y))) (nestedLower y))

-- An omitted correction coordinate remains in the original residual.
-- A strict sub-budget cannot imply a full budget without accounting
-- for the omitted component. Finite nonnegative majorant seam.
module FullResidualBudget where
  combinedBudget : ∀ {local outside localCap outsideCap : Nat} →
    local ≤ localCap → outside ≤ outsideCap →
    local + outside ≤ localCap + outsideCap
  combinedBudget = +-mono-≤

  omittedResidualRefuses : (0 + 1) ≤ 0 → ⊥
  omittedResidualRefuses ()


-- A two-row cleared-denominator orthogonal split. The cross residual
-- is independent of the retained variable s and is not zero in general.
-- This is the scalar rational seam for panel compression, not a proof
-- of the numerical LAPACK transform or of a complete matrix QR.
module PanelResidualExact where
  open import Data.Rational.Base using (ℚ; _-_)
    renaming (_+_ to _+q_; _*_ to _*q_)
  open import Data.Rational.Tactic.RingSolver using (solve-∀)

  splitTwoRows : ∀ (a b u v s : ℚ) →
    (a *q a +q b *q b) *q
      ((a *q s - u) *q (a *q s - u) +q
       (b *q s - v) *q (b *q s - v)) ≡
    ((a *q a +q b *q b) *q s - (a *q u +q b *q v)) *q
      ((a *q a +q b *q b) *q s - (a *q u +q b *q v)) +q
    (a *q v - b *q u) *q (a *q v - b *q u)
  splitTwoRows a b u v s = solve-∀

-- A constant residual leaves minimizers unchanged, but must remain in
-- any absolute objective or evidence-mismatch budget. Nat abstraction.
module ConstantResidualMinimum {State : Set} (cost : State → Nat) where
  cancelConstant : ∀ (c : Nat) {x y : Nat} → c + x ≤ c + y → x ≤ y
  cancelConstant zero p = p
  cancelConstant (suc c) (s≤s p) = cancelConstant c p

  liftMinimum : ∀ (c : Nat) (x : State) →
    (∀ y → cost x ≤ cost y) →
    ∀ y → c + cost x ≤ c + cost y
  liftMinimum c x minimum y = +-mono-≤ ≤-refl (minimum y)

  reopenMinimum : ∀ (c : Nat) (x : State) →
    (∀ y → c + cost x ≤ c + cost y) →
    ∀ y → cost x ≤ cost y
  reopenMinimum c x minimum y = cancelConstant c (minimum y)

  omittedConstantRefuses : (1 + 0) ≤ 0 → ⊥
  omittedConstantRefuses ()
