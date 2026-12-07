import Mathlib

/-! DASHI integer-block domination of the original zeta Dirichlet series.
No Stieltjes constant or unproved global convexity hypothesis.
Classical Dirichlet series, summation and layer-cake attribution retained.
The scalar block and reflected-budget bodies are unelaborated. -/
noncomputable section
namespace Dashi.GRHEPReflectedBudgetExact
open scoped BigOperators

-- Positive block geometry: k consecutive integers, each >= j*k.
theorem zeta_block_point {σ : ℝ} (hσ : 0 ≤ σ)
    {j k r : ℕ} (hj : 0 < j) (hk : 0 < k) :
    (1:ℝ)/((j*k+r:ℕ):ℝ)^σ ≤ 1/((j*k:ℕ):ℝ)^σ := by
  have h0 : (0:ℝ) < ((j*k:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos hj hk
  have hle : (((j*k:ℕ):ℝ)) ≤ ((j*k+r:ℕ):ℝ) := by exact_mod_cast Nat.le_add_right _ _
  exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos h0 _)
    (Real.rpow_le_rpow h0.le hle hσ)

theorem zeta_block_le {σ : ℝ} (hσ : 0 ≤ σ)
    {j k : ℕ} (hj : 0 < j) (hk : 0 < k) :
    (∑ r ∈ Finset.range k, (1:ℝ)/((j*k+r:ℕ):ℝ)^σ) ≤
      (k:ℝ)^(1-σ) / (j:ℝ)^σ := by
  have hjR : (0:ℝ) < j := by exact_mod_cast hj
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  calc
    _ ≤ ∑ _r ∈ Finset.range k, (1:ℝ)/((j*k:ℕ):ℝ)^σ :=
      Finset.sum_le_sum (fun r _ => zeta_block_point hσ hj hk)
    _ = (k:ℝ) * (1/((j*k:ℕ):ℝ)^σ) := by simp [nsmul_eq_mul]
    _ = _ := by
      rw [Nat.cast_mul, Real.mul_rpow hjR.le hkR.le,
        Real.rpow_sub hkR, Real.rpow_one]
      field_simp [ne_of_gt (Real.rpow_pos_of_pos hjR σ),
        ne_of_gt (Real.rpow_pos_of_pos hkR σ)] <;> ring

-- All whole blocks, including arbitrary finite truncation.
theorem zeta_block_prefix {σ : ℝ} (hσ : 0 ≤ σ)
    {k : ℕ} (hk : 0 < k) (J : ℕ) :
    (∑ j ∈ Finset.range J, ∑ r ∈ Finset.range k,
      (1:ℝ)/(((j+1)*k+r:ℕ):ℝ)^σ) ≤
      (k:ℝ)^(1-σ) * ∑ j ∈ Finset.range J, 1/((j+1:ℕ):ℝ)^σ := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  simpa only [div_eq_mul_inv, one_mul] using
    (zeta_block_le hσ (Nat.succ_pos j) hk)

-- Reflected positive mass: compare EP's outer paired majorant to the
-- *same* positive Lorentzian, not a new shell count.
def reflectedMass (t : ℝ) : ℝ := 3/(9/4+t^2)

theorem reflectedMass_nonneg (t : ℝ) : 0 ≤ reflectedMass t := by
  unfold reflectedMass
  positivity

theorem reflected_outer (t : ℝ) (ht : 1 ≤ |t|) :
    3/t^2 ≤ (13/4:ℝ)*reflectedMass t := by
  have hs : 1 ≤ t^2 := by
    nlinarith [sq_abs t, mul_nonneg (sub_nonneg.mpr ht)
      (show 0 ≤ |t|+1 by positivity)]
  unfold reflectedMass
  have ht0 : 0 < t^2 := by linarith
  have hd : 0 < 9/4+t^2 := by positivity
  rw [show (13/4:ℝ)*(3/(9/4+t^2)) = (39/4)/(9/4+t^2) by ring]
  exact (div_le_div_iff₀ ht0 hd).2 (by linarith)

theorem reflected_near (t : ℝ) (ht : |t| ≤ 1) :
    (12/13:ℝ) ≤ reflectedMass t := by
  have hs : t^2 ≤ 1 := by
    nlinarith [sq_abs t, mul_nonneg (sub_nonneg.mpr ht)
      (show 0 ≤ 1+|t| by positivity)]
  unfold reflectedMass
  exact (le_div_iff₀ (by positivity : 0 < 9/4+t^2)).2 (by linarith)

-- Squared Laurent bound; avoids sqrt/division sign coercion.
theorem reflected_laurent_sq (t : ℝ) :
    4/((1/4+t^2)*(9/4+t^2)) ≤ (2*reflectedMass t)^2 := by
  have h1 : 0 < (1/4:ℝ)+t^2 := by positivity
  have h2 : 0 < (9/4:ℝ)+t^2 := by positivity
  unfold reflectedMass
  field_simp [ne_of_gt h1,ne_of_gt h2]
  nlinarith [sq_nonneg t]

end Dashi.GRHEPReflectedBudgetExact
