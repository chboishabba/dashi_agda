import Mathlib

/-! Scalar part of the exact twisted-wire expansion in P.98.
The analytic SU2 Haar expansion and its physical interpretation remain
in the existing P.98 source. No mass-gap premise or conclusion here. -/
namespace DASHI.YM.P98

theorem wireAbsProd_le_one (xs : List ℝ)
    (h : ∀ x ∈ xs, |x| ≤ 1) : |xs.prod| ≤ 1 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha : |a| ≤ 1 := h a (by simp)
    have hb : |xs.prod| ≤ 1 := ih (fun x hx => h x (by simp [hx]))
    simp only [List.prod_cons, abs_mul]
    calc
      |a| * |xs.prod| ≤ 1 * 1 :=
        mul_le_mul ha hb (abs_nonneg _) (by norm_num)
      _ = 1 := by norm_num

theorem wireDefect_le_sum (xs : List ℝ)
    (h : ∀ x ∈ xs, |x| ≤ 1) :
    1 - xs.prod ≤ (xs.map (fun x => 1 - x)).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ht : ∀ x ∈ xs, |x| ≤ 1 := fun x hx => h x (by simp [hx])
    have ha : a ≤ 1 := (le_abs_self a).trans (h a (by simp))
    have hb : xs.prod ≤ 1 :=
      (le_abs_self xs.prod).trans (wireAbsProd_le_one xs ht)
    have hp := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
    have hc := ih ht
    simp only [List.prod_cons, List.map_cons, List.sum_cons]
    linarith [show 1 - a * xs.prod ≤ (1 - a) + (1 - xs.prod) by nlinarith]

-- Exact sign conclusion when the normalized relative entropy identity
-- and the untwisted bond coefficient are supplied by the actual measure.
theorem quantumDeficit (β M c D F : ℝ)
    (hβ : 0 ≤ β) (hM : 0 ≤ M) (hc : c ≤ 1) (hD : 0 ≤ D)
    (hF : F = β * c * M - D) :
    F - β * M ≤ -(β * (1 - c) * M) := by
  rw [hF]
  nlinarith

end DASHI.YM.P98
