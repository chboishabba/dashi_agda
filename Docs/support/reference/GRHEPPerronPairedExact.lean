import GRHEPBoundedHeightExact
import Mathlib.Tactic

/-! Same-carrier paired Hadamard norm receiver for the EP contour.
The finite carrier is supplied by the existing closed/half-open windows;
no new zero list, logarithmic derivative representation or count axiom.
See Docs/proofs/GRHEPPerronContour20261207.md. Classical Hadamard and EP
attribution retained. Source-written, not elaborated in this environment. -/
noncomputable section
namespace Dashi.GRHEPPerronPairedExact

theorem paired_difference {s w r : ℂ}
    (hs : s ≠ r) (hw : w ≠ r) :
    (s-r)⁻¹-(w-r)⁻¹ = (w-s)/((s-r)*(w-r)) := by
  have hs' : s-r ≠ 0 := sub_ne_zero.mpr hs
  have hw' : w-r ≠ 0 := sub_ne_zero.mpr hw
  field_simp [hs', hw'] <;> ring

theorem paired_norm_bound {s w r : ℂ} {d e C : ℝ}
    (hd : 0 < d) (he : 0 < e)
    (hs : d ≤ ‖s-r‖) (hw : e ≤ ‖w-r‖)
    (hc : ‖w-s‖ ≤ C) :
    ‖(s-r)⁻¹-(w-r)⁻¹‖ ≤ C/(d*e) := by
  have hs' : s ≠ r := by
    intro h
    subst s
    simp at hs
    linarith
  have hw' : w ≠ r := by
    intro h
    subst w
    simp at hw
    linarith
  rw [paired_difference hs' hw', norm_div, norm_mul]
  have hde : 0 < d*e := mul_pos hd he
  have hden : 0 < ‖s-r‖ * ‖w-r‖ :=
    mul_pos (hd.trans_le hs) (he.trans_le hw)
  have hprod : d*e ≤ ‖s-r‖ * ‖w-r‖ :=
    mul_le_mul hs hw he.le (norm_nonneg _)
  calc
    _ ≤ C / (‖s-r‖ * ‖w-r‖) :=
      div_le_div_of_nonneg_right hc hden.le
    _ ≤ _ := by
      apply (div_le_div_iff₀ hden hde).2
      exact mul_le_mul_of_nonneg_left hprod ((norm_nonneg _).trans hc)

-- Positive integral multiplicities, not unweighted counts of distinct zeros.
theorem finite_paired_norm_bound {Z : Finset ℂ} (m : ℂ → ℕ)
    {s w : ℂ} {d e C M : ℝ}
    (hd : 0 < d) (he : 0 < e)
    (hs : ∀ r ∈ Z, d ≤ ‖s-r‖)
    (hw : ∀ r ∈ Z, e ≤ ‖w-r‖)
    (hc : ‖w-s‖ ≤ C)
    (hM : (∑ r ∈ Z, (m r : ℝ)) ≤ M) :
    ‖∑ r ∈ Z, (m r : ℂ)*((s-r)⁻¹-(w-r)⁻¹)‖ ≤ M*C/(d*e) := by
  classical
  have hC : 0 ≤ C := (norm_nonneg _).trans hc
  calc
    _ ≤ ∑ r ∈ Z, ‖(m r : ℂ)*((s-r)⁻¹-(w-r)⁻¹)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ r ∈ Z, (m r : ℝ)*(C/(d*e)) := by
      apply Finset.sum_le_sum
      intro r hr
      rw [norm_mul, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left
        (paired_norm_bound hd he (hs r hr) (hw r hr) hc) (by positivity)
    _ = (∑ r ∈ Z, (m r : ℝ))*(C/(d*e)) := by
      rw [Finset.sum_mul]
    _ ≤ M*(C/(d*e)) :=
      mul_le_mul_of_nonneg_right hM (div_nonneg hC (mul_nonneg hd.le he.le))
    _ = _ := by ring

-- Reusable literal critical-line near receiver at the selected height.
theorem near_paired_budget {Z : Finset ℂ} (m : ℂ → ℕ)
    {s w : ℂ} {M : ℝ}
    (hM0 : 0 ≤ M)
    (hs : ∀ r ∈ Z, 1/(M+1) ≤ ‖s-r‖)
    (hw : ∀ r ∈ Z, (3/2:ℝ) ≤ ‖w-r‖)
    (hc : ‖w-s‖ ≤ 3)
    (hM : (∑ r ∈ Z, (m r : ℝ)) ≤ M) :
    ‖∑ r ∈ Z, (m r : ℂ)*((s-r)⁻¹-(w-r)⁻¹)‖ ≤ 2*M*(M+1) := by
  have hp : 0 < M+1 := by linarith
  apply (finite_paired_norm_bound m (one_div_pos.mpr hp)
    (by norm_num) hs hw hc hM).trans
  field_simp [ne_of_gt hp] <;> ring

-- A shifted outer shell: both denominators are bounded by its
-- vertical distance, so only its actual multiplicity mass is charged.
theorem outer_paired_budget {Z : Finset ℂ} (m : ℂ → ℕ)
    {s w : ℂ} {j M : ℝ} (hj : 0 < j)
    (hs : ∀ r ∈ Z, j ≤ ‖s-r‖)
    (hw : ∀ r ∈ Z, j ≤ ‖w-r‖)
    (hc : ‖w-s‖ ≤ 3)
    (hM : (∑ r ∈ Z, (m r : ℝ)) ≤ M) :
    ‖∑ r ∈ Z, (m r : ℂ)*((s-r)⁻¹-(w-r)⁻¹)‖ ≤ 3*M/j^2 := by
  calc
    _ ≤ M*3/(j*j) := finite_paired_norm_bound m hj hj hs hw hc hM
    _ = _ := by ring

end Dashi.GRHEPPerronPairedExact
