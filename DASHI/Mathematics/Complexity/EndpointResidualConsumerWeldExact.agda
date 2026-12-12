module DASHI.Mathematics.Complexity.EndpointResidualConsumerWeldExact where

-- Consumer laws for the Paper9-style executable optimizer. These are
-- original-object welds, not a formal proof of the JavaScript program.
-- #1548 RecursiveHyperfabricQuotientExact / PaidStep remains the owner
-- of actual physical cost. No unmerged branch dependency introduced.
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Relation.Nullary.Decidable.Core using (yes; no)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; trans; sym; subst)
import Data.Nat.Properties as N
import DASHI.Mathematics.Complexity.CookLevinCircuitGCTBoundary as C
import DASHI.Mathematics.Complexity.DistinctVariableSATExact as D

-- Exact residual substitution on the original Cook formula. A cached
-- residual can be lifted only with the source branch observation.
override : Nat → Bool → C.Assignment → C.Assignment
override i b a j with N._≟_ i j
... | yes p = b
... | no p = a j

open import Data.Empty using (⊥-elim)

overrideOwn : ∀ i b a → override i b a i ≡ b
overrideOwn i b a with N._≟_ i i
... | yes p = refl
... | no p = ⊥-elim (p refl)

residual : Nat → Bool → C.BooleanFormula → C.BooleanFormula
residual i b (C.formulaVar j) with N._≟_ i j
... | yes p = C.constant b
... | no p = C.formulaVar j
residual i b (C.constant x) = C.constant x
residual i b (C.negate f) = C.negate (residual i b f)
residual i b (C.conjunction f g) = C.conjunction (residual i b f) (residual i b g)
residual i b (C.disjunction f g) = C.disjunction (residual i b f) (residual i b g)

residualExact : ∀ i b f a →
  C.evaluate (residual i b f) a ≡ C.evaluate f (override i b a)
residualExact i b (C.formulaVar j) a with N._≟_ i j
... | yes p = refl
... | no p = refl
residualExact i b (C.constant x) a = refl
residualExact i b (C.negate f) a = cong C.notBool (residualExact i b f a)
residualExact i b (C.conjunction f g) a =
  cong₂ C.andBool (residualExact i b f a) (residualExact i b g a)
residualExact i b (C.disjunction f g) a =
  cong₂ C.orBool (residualExact i b f a) (residualExact i b g a)

liftResidual : ∀ i b f → C.Satisfiable (residual i b f) → C.Satisfiable f
liftResidual i b f (C.satisfyingAssignment a p) =
  C.satisfyingAssignment (override i b a) (trans (sym (residualExact i b f a)) p)

overrideAgrees : ∀ i b a → a i ≡ b → ∀ j → override i b a j ≡ a j
overrideAgrees i b a p j with N._≟_ i j
... | yes refl = sym p
... | no q = refl

evalExt : ∀ f a b → (∀ i → a i ≡ b i) → C.evaluate f a ≡ C.evaluate f b
evalExt (C.formulaVar i) a b p = p i
evalExt (C.constant x) a b p = refl
evalExt (C.negate f) a b p = cong C.notBool (evalExt f a b p)
evalExt (C.conjunction f g) a b p = cong₂ C.andBool (evalExt f a b p) (evalExt g a b p)
evalExt (C.disjunction f g) a b p = cong₂ C.orBool (evalExt f a b p) (evalExt g a b p)

projectResidual : ∀ i b f a → a i ≡ b → C.evaluate f a ≡ true →
  C.Satisfiable (residual i b f)
projectResidual i b f a p ok =
  C.satisfyingAssignment a (trans (residualExact i b f a)
    (trans (evalExt f (override i b a) a (overrideAgrees i b a p)) ok))

open import Data.Sum using (_⊎_; inj₁; inj₂)

splitResidual : ∀ i f → C.Satisfiable f →
  C.Satisfiable (residual i false f) ⊎ C.Satisfiable (residual i true f)
splitResidual i f (C.satisfyingAssignment a p) with a i in branch
... | false = inj₁ (projectResidual i false f a branch p)
... | true = inj₂ (projectResidual i true f a branch p)

-- Residual cache equality is sufficient for decision reuse, not for
-- reconstruction of the original assignment without branch context.
cacheDecision : ∀ {f g : C.BooleanFormula} → f ≡ g → D.decide f ≡ D.decide g
cacheDecision = cong D.decide

-- Weighted games: fold upper bounds on the exact incidence list.
-- Per-edge bound witnesses can be supplied by a partial labeling;
-- no assumption that signed weights are nonnegative.
open import Data.Integer using (ℤ; +_; _+_; _≤_)
import Data.Integer.Properties as ZP
import DASHI.Mathematics.Complexity.WeightedUniqueGameEndpointExact as G
open import Relation.Nullary.Decidable.Core using (Dec)

module Game {A : Set} (_≟_ : (a b : A) → Dec (a ≡ b)) where
  module E = G.Endpoint _≟_

  total : ∀ {n} → (G.Constraint A n → ℤ) → List (G.Constraint A n) → ℤ
  total u [] = + 0
  total u (e ∷ es) = u e + total u es

  boundScore : ∀ {n} (es : List (G.Constraint A n)) a u →
    (∀ e → E.value e a ≤ u e) → E.score es a ≤ total u es
  boundScore [] a u p = ZP.≤-refl
  boundScore (e ∷ es) a u p = ZP.+-mono-≤ (p e) (boundScore es a u p)

  scoreAppend : ∀ {n} (xs ys : List (G.Constraint A n)) a →
    E.score (xs ++ ys) a ≡ E.score xs a + E.score ys a
  scoreAppend [] ys a = sym (ZP.+-identityˡ (E.score ys a))
  scoreAppend (e ∷ es) ys a =
    trans (cong (E.value e a +_) (scoreAppend es ys a))
      (sym (ZP.+-assoc (E.value e a) (E.score es a) (E.score ys a)))

  -- Componentwise optimum: if the assembled source labeling realizes
  -- the maxima of each part, no competing source labeling can beat it.
  mergeMaximum : ∀ {n} (xs ys : List (G.Constraint A n)) a →
    E.IsMaximum xs a → E.IsMaximum ys a → E.IsMaximum (xs ++ ys) a
  mergeMaximum xs ys a px py b =
    subst (_≤ E.score (xs ++ ys) a) (sym (scoreAppend xs ys b))
      (subst (E.score xs b + E.score ys b ≤_) (sym (scoreAppend xs ys a))
        (ZP.+-mono-≤ (px b) (py b)))

-- LP: exact incremental slack and objective transport, over the same
-- coordinate fold as the existing original weak-duality endpoint.
import Data.Rational as R
import Data.Rational.Tactic.RingSolver as Ring
import DASHI.Physics.YangMills.BalabanClayGate4PeriodicTreeGaugeCanonicalFreeBasisExact as F
import DASHI.Physics.YangMills.BalabanClayGate4FiniteCoordinateMatrixEquivalenceExact as M
import DASHI.Mathematics.Complexity.FiniteCoordinateLPDualGapExact as Q
import DASHI.Mathematics.Complexity.StrassenEndpointBlockExact as B

module LP where
  open R using (ℚ; _+_; _-_; _*_; _≤_)
  slackDelta : ∀ b p d → b - (p + d) ≡ (b - p) - d
  slackDelta = Ring.solve-∀
  dualSlackDelta : ∀ c p d → (p + d) - c ≡ (p - c) + d
  dualSlackDelta = Ring.solve-∀

  primalRowUpdate : ∀ {n} (r x dx : F.Vec ℚ n) b →
    b - Q.dot r (M.addVec Q.algebra x dx) ≡
    (b - Q.dot r x) - Q.dot r dx
  primalRowUpdate r x dx b rewrite B.dotAddRight r x dx =
    slackDelta b (Q.dot r x) (Q.dot r dx)

  dualColumnUpdate : ∀ {n} (y dy column : F.Vec ℚ n) c →
    Q.dot (M.addVec Q.algebra y dy) column - c ≡
    (Q.dot y column - c) + Q.dot dy column
  dualColumnUpdate y dy column c rewrite M.dotAddLeft Q.algebra y dy column =
    dualSlackDelta c (Q.dot y column) (Q.dot dy column)

  objectiveUpdate : ∀ {n} (c x dx : F.Vec ℚ n) →
    Q.dot c (M.addVec Q.algebra x dx) ≡ Q.dot c x + Q.dot c dx
  objectiveUpdate = B.dotAddRight
