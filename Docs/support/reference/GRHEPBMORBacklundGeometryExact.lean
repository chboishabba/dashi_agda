import Mathlib
import Zeta23.ThmE.SeamL

/-! BMOR Proposition 5.4 geometric scalar layer, retaining the actual
auxiliary function and the distinct near-paired, near-unpaired, far
classes. Bennett–Martin–O'Bryant–Rechnitzer (2021), pp.1464ff.;
PNT+ and zeta23/Mathlib attribution retained.
DASHI source-written proof candidates; not kernel receipts. -/
noncomputable section
namespace Dashi.GRHEPBMORBacklundGeometryExact
open Complex DirichletCharacter

def aux {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ)
    (m : ℕ) (z : ℂ) : ℂ :=
  (χ.LFunction (z+(T:ℂ)*I)^m + (χ⁻¹).LFunction (z-(T:ℂ)*I)^m)/2

theorem aux_entire {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (T : ℝ) (m : ℕ) :
    Differentiable ℂ (aux χ T m) := by
  have h1 := differentiable_LFunction hχ
  have h2 := differentiable_LFunction (inv_ne_one hχ)
  unfold aux
  exact (((h1.comp (differentiable_id.add_const _)).pow m).add
    ((h2.comp (differentiable_id.sub_const _)).pow m)).div_const _

-- For every m, one of m or 2m has a nondegenerate real-part factor.
-- This elementary alternative suffices for Jensen's normalized limit;
-- no dense rotation or Diophantine approximation theorem is needed.
theorem cos_or_double (t : ℝ) :
    (1/2:ℝ) ≤ |Real.cos t| ∨ (1/2:ℝ) ≤ |Real.cos (2*t)| := by
  by_cases h : (1/2:ℝ) ≤ |Real.cos t|
  · exact Or.inl h
  · right
    have h' := abs_lt.mp (lt_of_not_ge h)
    rw [Real.cos_two_mul]
    have hsq : (Real.cos t)^2 ≤ 1/4 := by
      nlinarith [mul_nonneg (show 0 ≤ 1/2-Real.cos t by linarith)
        (show 0 ≤ 1/2+Real.cos t by linarith)]
    exact (show (1/2:ℝ) ≤ -(2*(Real.cos t)^2-1) by linarith).trans (neg_le_abs _)

-- A = c-1/2, q0=A^2/r, delta=A-q0.
-- A reflected partner within delta really lies inside the Jensen disk.
theorem reflected_disk_margin {A r : ℝ} (hA : 0 < A) (hr : A < r) :
    2*A-A^2/r < r := by
  have hr0 : 0 < r := hA.trans hr
  have H : 0 < (r-A)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hr.ne')
  have H' : 0 < (r-A)^2/r := div_pos H hr0
  have eq : r-(2*A-A^2/r) = (r-A)^2/r := by field_simp; ring
  linarith

theorem pair_product_le {A d e : ℝ}
    (hA : 0 ≤ A) (hd : 0 ≤ d) (hdA : d ≤ A)
    (he : 0 ≤ e) (hed : e ≤ d) :
    (A-d)*(A+e) ≤ A^2 := by
  nlinarith [mul_nonneg hA (sub_nonneg.mpr hed),mul_nonneg hd he]

theorem pair_log_weight {A d e r : ℝ}
    (hA : 0 < A) (hr : 0 < r)
    (hd : 0 ≤ d) (hdA : d < A) (he : 0 ≤ e) (hed : e ≤ d) :
    2*Real.log (r/A) ≤ Real.log (r/(A-d))+Real.log (r/(A+e)) := by
  have h1 : 0 < A-d := sub_pos.mpr hdA
  have h2 : 0 < A+e := by linarith
  have H := Real.log_le_log (mul_pos h1 h2)
    (pair_product_le hA.le hd hdA.le he hed)
  rw [Real.log_mul h1.ne' h2.ne',Real.log_pow] at H
  rw [Real.log_div hr.ne' hA.ne',Real.log_div hr.ne' h1.ne',
    Real.log_div hr.ne' h2.ne']
  linarith

theorem far_log_weight {A r d : ℝ} (hA : 0 < A) (hr : A < r)
    (hl : A-A^2/r ≤ d) (hu : d ≤ A+A^2/r) (hne : d ≠ A) :
    2*Real.log (r/A) ≤ Real.log (r/|A-d|) := by
  have hr0 := hA.trans hr
  have hx : 0 < |A-d| := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
  have hb : |A-d| ≤ A^2/r := abs_le.mpr ⟨by linarith,by linarith⟩
  have H := Real.log_le_log hx hb
  rw [Real.log_div (pow_ne_zero _ hA.ne') hr0.ne',Real.log_pow] at H
  rw [Real.log_div hr0.ne' hA.ne',Real.log_div hr0.ne' hx.ne']
  linarith

theorem near_single_log_weight {A r d : ℝ} (hA : 0 < A)
    (hr : 0 < r) (hd : 0 ≤ d) (hda : d < A) :
    Real.log (r/A) ≤ Real.log (r/(A-d)) := by
  have hp : 0 < A-d := sub_pos.mpr hda
  apply Real.log_le_log (div_pos hr hA)
  exact div_le_div_of_nonneg_left hr.le hp (by linarith)

-- Count loss from pairing is explicit. Any bounded rounding loss k/m
-- can be retained through the limit instead of a silent endpoint claim.
theorem weighted_count_receiver {S B m n u E k : ℝ}
    (hB : 0 < B) (hm : 0 < m)
    (hcount : (2*n-u)*B ≤ m*S)
    (hlose : u ≤ m*E+k) :
    n/m ≤ S/(2*B)+E/2+k/(2*m) := by
  have H : 2*n*B ≤ m*S+(m*E+k)*B := by
    nlinarith [mul_le_mul_of_nonneg_right hlose hB.le]
  have H' : 2*n*B/(2*B*m) ≤ (m*S+(m*E+k)*B)/(2*B*m) :=
    div_le_div_of_nonneg_right H (by positivity)
  convert H' using 1 <;> field_simp [ne_of_gt hB,ne_of_gt hm] <;> ring

end Dashi.GRHEPBMORBacklundGeometryExact
