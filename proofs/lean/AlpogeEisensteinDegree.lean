-- DASHI corollary of Alpöge–Anonymous–Claude, readable edition by A. Sutherland.
-- In project 11 at https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14
-- run lake env lean <absolute path to this file> after building the proved module.
import Statements.AbcInequalityRationalsProved

namespace DashiEisenstein
open AbcInequalityRationals.AbcStatement

def degree (a b c : ℕ) : ℝ :=
  Real.log (naturalRadical (a*b*c) : ℝ) -
    Real.log (Real.sqrt ((a : ℝ)^2 + (a : ℝ)*b + (b : ℝ)^2))

theorem degree_bound (n a b c : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) (hs : a + b = c) :
    degree a b c ≥ -Real.log (c : ℝ) / ((n : ℝ)+2) -
      ((n : ℝ)+1) / ((n : ℝ)+2) * Real.log (tower 3 (12*n+90) : ℝ) := by
  have abc : AbcInequality := AbcInequalityRationalsProof.theoremProved
  have h := abc n a b c ha hb hab hs
  let R : ℝ := naturalRadical (a*b*c)
  let K : ℝ := tower 3 (12*n+90)
  change (c : ℝ) ≤ K * R ^ (1 + 1 / ((n : ℝ)+1)) at h
  have hc : (0 : ℝ) < c := by rw [← hs]; positivity
  have hp := lt_of_lt_of_le hc h
  have hr : 0 ≤ R := by unfold R; positivity
  have hl := Real.log_le_log hc h
  rw [Real.log_mul (left_ne_zero_of_mul hp.ne') (right_ne_zero_of_mul hp.ne'),
      Real.log_rpow hr] at hl
  have he : (a : ℝ) + b = c := by exact_mod_cast hs
  have hu : Real.sqrt ((a : ℝ)^2 + (a : ℝ)*b + (b : ℝ)^2) ≤ (c : ℝ) := by
    rw [Real.sqrt_le_iff]
    refine ⟨hc.le, ?_⟩
    rw [← he]
    nlinarith [show (0 : ℝ) ≤ (a : ℝ)*b by positivity]
  have hm := Real.log_le_log (by positivity) hu
  unfold degree
  change Real.log R - _ ≥ _ - _ * Real.log K
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hn' : 0 < (n : ℝ) + 2 := by positivity
  apply le_trans _ (sub_le_sub_left hm (Real.log R))
  field_simp at hl ⊢
  linarith

open Arithmetic in
theorem uniform_budget :
    RationalAbc.UniformCriterionBudget IntegerPrimeVanishingCriterion
      (AbcPolynomialMethod.towerConstantsSize AbcPolynomialMethod.arithmeticInProof_7) :=
  AbcPolynomialMethod.cardConditionArithmetic_2

theorem grade_shift (p D d s : ℕ) (hp : 0 < p) :
    (d + p^D * s) / p^D = d / p^D + s :=
  Nat.add_mul_div_left d s (pow_pos hp D)

theorem reopen_grade (p D d : ℕ) :
    d % p^D + p^D * (d / p^D) = d := Nat.mod_add_div _ _

#print axioms uniform_budget
#print axioms degree_bound
end DashiEisenstein
