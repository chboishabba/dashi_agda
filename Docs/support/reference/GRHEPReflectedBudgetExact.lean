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


-- Exact consecutive blocks; the last partial block is bounded by a full block.
private theorem consecutive_blocks (f : ℕ → ℝ) (k J : ℕ) :
    (∑ n ∈ Finset.range (J*k), f (k+n)) =
      ∑ j ∈ Finset.range J, ∑ r ∈ Finset.range k, f ((j+1)*k+r) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    simp [Nat.succ_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

def zetaWeight (σ : ℝ) (n : ℕ) : ℝ :=
  1/((n+1:ℕ):ℝ)^σ

theorem zetaWeight_nonneg (σ : ℝ) (n : ℕ) :
    0 ≤ zetaWeight σ n := by
  unfold zetaWeight
  positivity

theorem zeta_tail_finite {σ : ℝ} (hσ : 0 ≤ σ)
    (hs : Summable (zetaWeight σ)) (k M : ℕ) :
    (∑ n ∈ Finset.range M, zetaWeight σ (n+k)) ≤
      ((k+1:ℕ):ℝ)^(1-σ) * ∑' n, zetaWeight σ n := by
  let K := k+1
  have hK : 0<K := by dsimp [K]; omega
  have hMK : M ≤ M*K := by
    calc M = M*1 := by simp
         _ ≤ M*K := Nat.mul_le_mul_left _ hK
  have hsub : Finset.range M ⊆ Finset.range (M*K) :=
    Finset.range_mono hMK
  have hscale : 0 ≤ ((K:ℕ):ℝ)^(1-σ) := by positivity
  calc
    _ ≤ ∑ n ∈ Finset.range (M*K), zetaWeight σ (n+k) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun n _ _ => zetaWeight_nonneg σ (n+k))
    _ = ∑ n ∈ Finset.range (M*K), 1/((K+n:ℕ):ℝ)^σ := by
      apply Finset.sum_congr rfl
      intro n hn
      unfold zetaWeight K
      rw [show n+k+1=k+1+n by omega]
    _ = ∑ j ∈ Finset.range M, ∑ r ∈ Finset.range K,
          1/(((j+1)*K+r:ℕ):ℝ)^σ :=
      consecutive_blocks (fun n => 1/(n:ℝ)^σ) K M
    _ ≤ (K:ℝ)^(1-σ) * ∑ j ∈ Finset.range M, zetaWeight σ j :=
      zeta_block_prefix hσ hK M
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (hs.sum_le_tsum _ (fun n _ => zetaWeight_nonneg σ n)) hscale

theorem zeta_tail_tsum {σ : ℝ} (hσ : 0 ≤ σ)
    (hs : Summable (zetaWeight σ)) (k : ℕ) :
    (∑' n, zetaWeight σ (n+k)) ≤
      ((k+1:ℕ):ℝ)^(1-σ) * ∑' n, zetaWeight σ n := by
  have ht : Summable (fun n => zetaWeight σ (n+k)) :=
    (summable_nat_add_iff k).2 hs
  exact le_of_tendsto ht.hasSum.tendsto_sum_nat
    (Filter.Eventually.of_forall (zeta_tail_finite hσ hs k))

-- The elementary integral comparison in the ordinary proof is equivalent
-- to exp(u) >= 1+u.  This avoids a second integral/measure owner.
theorem log_step_rpow {p a b : ℝ} (hp : 0<p) (ha : 0<a)
    (hb : 0<b) :
    (Real.log b-Real.log a)*b^(-p) ≤
      (a^(-p)-b^(-p))/p := by
  have h := Real.add_one_le_exp (p*(Real.log b-Real.log a))
  have hpos : 0 < b^(-p) := Real.rpow_pos_of_pos hb _
  have hm := mul_le_mul_of_nonneg_right h hpos.le
  have he : Real.exp (p*(Real.log b-Real.log a))*b^(-p)=a^(-p) := by
    rw [Real.rpow_def_of_pos hb, Real.rpow_def_of_pos ha, ← Real.exp_add]
    congr 1
    ring
  rw [he] at hm
  apply (le_div_iff₀ hp).2
  nlinarith

private theorem weighted_tail_identity (f : ℕ → ℝ) (hf : Summable f)
    (w : ℕ → ℝ) (hw : w 0=0) (N : ℕ) :
    (∑ j ∈ Finset.range N, w j*f j) +
      w N*(∑' n, f (n+N)) =
    ∑ j ∈ Finset.range N, (w (j+1)-w j)*(∑' n, f (n+(j+1))) := by
  induction N with
  | zero => simp [hw]
  | succ N ih =>
    have ht : Summable (fun n => f (n+N)) :=
      (summable_nat_add_iff N).2 hf
    have he := ht.sum_add_tsum_nat_add 1
    have hstep : (∑' n, f (n+N))=f N+∑' n, f (n+(N+1)) := by
      rw [← he]
      simp only [Finset.sum_range_one, zero_add]
      congr 1
      apply tsum_congr
      intro n
      congr 1
      omega
    rw [hstep] at ih
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    nlinarith [ih]

theorem zeta_log_prefix {σ : ℝ} (hσ : 1<σ)
    (hs : Summable (zetaWeight σ)) (N : ℕ) :
    (∑ j ∈ Finset.range N, Real.log ((j+1:ℕ):ℝ)*zetaWeight σ j) ≤
      (∑' n, zetaWeight σ n)/(σ-1) *
        (1-((N+1:ℕ):ℝ)^(1-σ)) := by
  let Z := ∑' n, zetaWeight σ n
  let w := fun j : ℕ => Real.log ((j+1:ℕ):ℝ)
  let v := fun j : ℕ => ((j+1:ℕ):ℝ)^(1-σ)
  have hZ : 0 ≤ Z := tsum_nonneg (zetaWeight_nonneg σ)
  have hw0 : w 0=0 := by simp [w]
  have hv0 : v 0=1 := by simp [v]
  have hwN : 0 ≤ w N := by
    apply Real.log_nonneg
    dsimp [w]
    exact_mod_cast (show 1 ≤ N+1 by omega)
  have htN : 0 ≤ ∑' n, zetaWeight σ (n+N) :=
    tsum_nonneg (fun n => zetaWeight_nonneg σ (n+N))
  have he := weighted_tail_identity (zetaWeight σ) hs w hw0 N
  have htel : (∑ j ∈ Finset.range N, (v j-v (j+1)))=1-v N := by
    induction N with
    | zero => simp [hv0]
    | succ N ih => rw [Finset.sum_range_succ, ih]; ring
  calc
    _ ≤ ∑ j ∈ Finset.range N, (w (j+1)-w j)*
            (∑' n, zetaWeight σ (n+(j+1))) := by
      change (∑ j ∈ Finset.range N, w j*zetaWeight σ j) ≤ _
      linarith [mul_nonneg hwN htN]
    _ ≤ ∑ j ∈ Finset.range N, (w (j+1)-w j)* (v (j+1)*Z) := by
      apply Finset.sum_le_sum
      intro j hj
      have hmon : 0 ≤ w (j+1)-w j := by
        apply sub_nonneg.mpr
        apply Real.log_le_log (by dsimp [w]; positivity)
        exact_mod_cast (show j+1 ≤ j+1+1 by omega)
      exact mul_le_mul_of_nonneg_left
        (zeta_tail_tsum (by linarith : 0 ≤ σ) hs (j+1)) hmon
    _ ≤ ∑ j ∈ Finset.range N, (Z/(σ-1))*(v j-v (j+1)) := by
      apply Finset.sum_le_sum
      intro j hj
      have hh := log_step_rpow (p:=σ-1)
        (a:=((j+1:ℕ):ℝ)) (b:=((j+1+1:ℕ):ℝ))
        (by linarith) (by positivity) (by positivity)
      rw [show -(σ-1)=1-σ by ring] at hh
      have hh' := mul_le_mul_of_nonneg_right hh hZ
      dsimp [w,v]
      convert hh' using 1 <;> ring
    _ = _ := by rw [← Finset.mul_sum, htel]

theorem zeta_log_tsum {σ : ℝ} (hσ : 1<σ)
    (hs : Summable (zetaWeight σ))
    (hl : Summable (fun j : ℕ => Real.log ((j+1:ℕ):ℝ)*zetaWeight σ j)) :
    (∑' j, Real.log ((j+1:ℕ):ℝ)*zetaWeight σ j) ≤
      (∑' n, zetaWeight σ n)/(σ-1) := by
  have hz : 0 ≤ (∑' n, zetaWeight σ n)/(σ-1) :=
    div_nonneg (tsum_nonneg (zetaWeight_nonneg σ)) (by linarith)
  apply le_of_tendsto hl.hasSum.tendsto_sum_nat
  filter_upwards with N
  exact (zeta_log_prefix hσ hs N).trans
    (by have hp : 0 ≤ ((N+1:ℕ):ℝ)^(1-σ) := by positivity
        nlinarith [mul_nonneg hz hp])

-- Exact reciprocal cell difference: no derivative integral required.
theorem reciprocal_cell_norm {z : ℂ} (ha : 0<z.re)
    {j t : ℝ} (hj : 0≤j) (hjt : j≤t) (ht : t≤j+1) :
    ‖1/((j:ℂ)+z)-1/((t:ℂ)+z)‖ ≤
      1/(j+z.re)-1/(j+1+z.re) := by
  have hja : 0<j+z.re := by linarith
  have hta : 0<t+z.re := by linarith
  have hjn : j+z.re ≤ ‖(j:ℂ)+z‖ := by
    simpa using Complex.re_le_norm ((j:ℂ)+z)
  have htn : t+z.re ≤ ‖(t:ℂ)+z‖ := by
    simpa using Complex.re_le_norm ((t:ℂ)+z)
  have hj0 : (j:ℂ)+z ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp at hr
    linarith
  have ht0 : (t:ℂ)+z ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp at hr
    linarith
  rw [show 1/((j:ℂ)+z)-1/((t:ℂ)+z) =
      ((t-j:ℝ):ℂ)/(((j:ℂ)+z)*((t:ℂ)+z)) by
    push_cast
    field_simp [hj0,ht0] <;> ring,
    norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hjt)]
  calc
    _ ≤ (t-j)/((j+z.re)*(t+z.re)) :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hjt) (mul_pos hja hta)
        (mul_le_mul hjn htn hta.le (norm_nonneg _))
    _ = 1/(j+z.re)-1/(t+z.re) := by
      field_simp [ne_of_gt hja,ne_of_gt hta] <;> ring
    _ ≤ _ := by
      have h := one_div_le_one_div_of_le hta (show t+z.re≤j+1+z.re by linarith)
      linarith

theorem reciprocal_cell_sum {z : ℂ} (ha : 0<z.re)
    (E : ℕ → ℂ) (N : ℕ)
    (hE : ∀ j, ‖E j‖ ≤ 1/((j:ℝ)+z.re)-1/((j:ℝ)+1+z.re)) :
    ‖∑ j ∈ Finset.range N, E j‖ ≤ 1/z.re-1/((N:ℝ)+z.re) := by
  have htel : (∑ j ∈ Finset.range N,
      (1/((j:ℝ)+z.re)-1/((j:ℝ)+1+z.re))) =
      1/z.re-1/((N:ℝ)+z.re) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_succ]
      ring
  calc
    _ ≤ ∑ j ∈ Finset.range N, ‖E j‖ := norm_sum_le _ _
    _ ≤ _ := (Finset.sum_le_sum (fun j _ => hE j)).trans_eq htel

end Dashi.GRHEPReflectedBudgetExact
