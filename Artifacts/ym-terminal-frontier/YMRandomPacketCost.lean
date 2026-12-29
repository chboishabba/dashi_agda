import Mathlib

/-!
Johl Brown / DASHI, ChatGPT-assisted. TG159 finite spectral calculation.
See Docs/physics/YMClayP408JointPhasePinching20261214.md JP1, JP4
at 7a902b23. Transfer conventions from K. G. Wilson, Confinement of
quarks, DOI 10.1103/PhysRevD.10.2445, and M. Lüscher, Construction of a
selfadjoint, strictly positive transfer matrix for Euclidean lattice
gauge theories, DOI 10.1007/BF01614090. Packet estimates are DASHI
extensions using classical calculus and Cauchy–Schwarz.

Use ordered pairs with weights |Vᵢⱼ|². Within Q orient the amplitudes
so s ≥ t, retaining the original pair weight. m = √(st), x = τ gap / 2
and d = τ Δ. A sharp Q boundary must be added separately. No physical
size estimate for that boundary or the uncut commutator is assumed here.
-/

namespace DASHI.YM.P408.RandomPacketCost
noncomputable section

private theorem exp_difference {x : ℝ} (hx : 0 ≤ x) :
    2 * x ≤ Real.exp x - Real.exp (-x) := by
  let f : ℝ → ℝ := fun y => Real.exp y - Real.exp (-y) - 2 * y
  have hd (y : ℝ) : HasDerivAt f
      (Real.exp y - Real.exp (-y) * (-1) - 2 * 1) y := by
    simpa [f] using (((Real.hasDerivAt_exp y).sub
      ((hasDerivAt_id' y).neg.exp)).sub ((hasDerivAt_id' y).const_mul 2))
  have hm : Monotone f := by
    apply monotone_of_deriv_nonneg (fun y => (hd y).differentiableAt)
    intro y
    rw [(hd y).deriv]
    have he : Real.exp (y / 2) * Real.exp (-(y / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h (z : ℝ) : Real.exp z = Real.exp (z / 2) ^ 2 := by
      rw [sq, ← Real.exp_add, add_halves]
    rw [h y, h (-y), show -y / 2 = -(y / 2) by ring]
    nlinarith only [he, sq_nonneg (Real.exp (y / 2) - Real.exp (-(y / 2)))]
  have hh := hm hx
  simp [f] at hh
  linarith

theorem thermal_separation {m x : ℝ} (hm : 0 ≤ m) (hx : 0 ≤ x) :
    2 * x * m ≤ |m * Real.exp x - m * Real.exp (-x)| := by
  apply le_trans _ (le_abs_self _)
  rw [mul_comm (2 * x), ← mul_sub]
  exact mul_le_mul_of_nonneg_left (exp_difference hx) hm

theorem geometric_mass (m x : ℝ) :
    (m * Real.exp x) * (m * Real.exp (-x)) = m ^ 2 := by
  calc
    _ = m ^ 2 * (Real.exp x * Real.exp (-x)) := by ring
    _ = _ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

theorem hard_crossing {m x d : ℝ} (hm : 0 ≤ m) (hx : 0 ≤ x) (hd : 0 < d) :
    2 * m ^ 2 * min 1 (2 * x / d) ≤
      (2 / d) * (|m * Real.exp x - m * Real.exp (-x)| * m) := by
  calc
    _ ≤ 2 * m ^ 2 * (2 * x / d) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
    _ = (2 / d) * (2 * x * m * m) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (thermal_separation hm hx) hm) (by positivity)

-- An overlap bounded below by cos θ with θ ≤ π gap / Δ has quadratic loss.
theorem smooth_crossing {m x d θ overlap : ℝ} (hm : 0 ≤ m) (hx : 0 ≤ x)
    (hd : 0 < d) (hθ : |θ| ≤ Real.pi / d * (2 * x))
    (ho : Real.cos θ ≤ overlap) :
    2 * m ^ 2 * (1 - overlap) ≤
      (Real.pi / d) ^ 2 * (m * Real.exp x - m * Real.exp (-x)) ^ 2 := by
  have hh : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have ht := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at ht
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have hs := Real.abs_sin_le_abs (θ / 2)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hs
  have hbound : 2 * |Real.sin (θ / 2)| * m ≤
      Real.pi / d * |m * Real.exp x - m * Real.exp (-x)| := by
    calc
      _ ≤ (Real.pi / d * (2 * x)) * m :=
        mul_le_mul_of_nonneg_right (by linarith) hm
      _ = Real.pi / d * (2 * x * m) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (thermal_separation hm hx) (by positivity)
  calc
    _ ≤ 2 * m ^ 2 * (1 - Real.cos θ) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (2 * |Real.sin (θ / 2)| * m) ^ 2 := by
      rw [hh, mul_pow, mul_pow, sq_abs]
      ring
    _ ≤ _ := by
      have h := pow_le_pow_left₀ (by positivity) hbound 2
      rw [mul_pow (Real.pi / d), sq_abs] at h
      exact h

variable {ι : Type*} (I : Finset ι) (w s t p : ι → ℝ)

def uncut : ℝ := ∑ i ∈ I, w i * (s i - t i) ^ 2
def packet : ℝ := ∑ i ∈ I, w i *
  ((1 - p i) * (s i - t i) ^ 2 + p i * (s i ^ 2 + t i ^ 2))

theorem exact_split : packet I w s t p = uncut I w s t +
    ∑ i ∈ I, w i * (2 * (s i * t i) * p i) := by
  unfold packet uncut
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intros
  ring

-- Applies also to soft windows with p = 1 − overlap.
theorem smooth_sum {b : ℝ} (hw : ∀ i ∈ I, 0 ≤ w i)
    (hp : ∀ i ∈ I, 2 * (s i * t i) * p i ≤ b * (s i - t i) ^ 2) :
    packet I w s t p ≤ (1 + b) * uncut I w s t := by
  rw [exact_split, add_mul, one_mul]
  refine add_le_add le_rfl ?_
  unfold uncut
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [mul_left_comm b]
  exact mul_le_mul_of_nonneg_left (hp i hi) (hw i hi)

theorem hard_sum {c : ℝ} (hc : 0 ≤ c) (hw : ∀ i ∈ I, 0 ≤ w i)
    (hst : ∀ i ∈ I, 0 ≤ s i * t i)
    (hp : ∀ i ∈ I, 2 * (s i * t i) * p i ≤
      c * (|s i - t i| * Real.sqrt (s i * t i))) :
    packet I w s t p ≤ uncut I w s t +
      c * Real.sqrt (uncut I w s t * ∑ i ∈ I, w i * (s i * t i)) := by
  let f := fun i => Real.sqrt (w i) * |s i - t i|
  let g := fun i => Real.sqrt (w i) * Real.sqrt (s i * t i)
  have hf : (∑ i ∈ I, f i ^ 2) = uncut I w s t := by
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [f]
    rw [mul_pow, Real.sq_sqrt (hw i hi), sq_abs]
  have hg : (∑ i ∈ I, g i ^ 2) = ∑ i ∈ I, w i * (s i * t i) := by
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [g]
    rw [mul_pow, Real.sq_sqrt (hw i hi), Real.sq_sqrt (hst i hi)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq I f g
  rw [hf, hg] at hcs
  rw [exact_split]
  refine add_le_add le_rfl ?_
  calc
    _ ≤ c * ∑ i ∈ I, f i * g i := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      apply (mul_le_mul_of_nonneg_left (hp i hi) (hw i hi)).trans
      dsimp [f, g]
      rw [mul_mul_mul_comm (Real.sqrt (w i)) |s i - t i| (Real.sqrt (w i))
        (Real.sqrt (s i * t i)), ← sq, Real.sq_sqrt (hw i hi)]
      exact le_of_eq (by ring)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hcs)) hc

-- For a pair with left endpoint inside Q and right outside, only the
-- left amplitude survives, independent of packet offset. Swap for the reverse.
theorem boundary (s p : ℝ) :
    (1 - p) * (s - 0) ^ 2 + p * (s ^ 2 + (0 : ℝ) ^ 2) = s ^ 2 := by ring

-- The overlap of an interval and its forward neighbour translated by d.
-- Independent offsets use the product of the two fractions.
def adjacentFraction (d ν : ℝ) : ℝ := max 0 (ν - |ν - d|) / ν

theorem adjacent_near {d ν : ℝ} (hd : 0 ≤ d) (hle : d ≤ ν) :
    adjacentFraction d ν = d / ν := by
  unfold adjacentFraction
  rw [abs_of_nonneg (sub_nonneg.mpr hle), sub_sub_cancel, max_eq_right hd]

theorem adjacent_far {d ν : ℝ} (hle : ν ≤ d) :
    adjacentFraction d ν = max 0 (2 * ν - d) / ν := by
  unfold adjacentFraction
  rw [abs_of_nonpos (sub_nonpos.mpr hle), show ν - -(ν - d) = 2 * ν - d by ring]

private theorem sinh_nonneg_at {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.sinh x := by
  rw [Real.sinh_eq]
  exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) (by norm_num)

private theorem cosh_increasing {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.cosh x ≤ Real.cosh y := by
  have h := mul_nonneg
    (sub_nonneg.mpr (Real.exp_le_exp.mpr hxy))
    (sub_nonneg.mpr (show Real.exp (-x - y) ≤ 1 by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith)))
  rw [sub_mul, mul_sub, mul_sub, ← Real.exp_add, ← Real.exp_add,
    show y + (-x - y) = -x by ring, show x + (-x - y) = -y by ring] at h
  rw [Real.cosh_eq, Real.cosh_eq]
  linarith

private theorem sinh_scale {r z : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (hz : 0 ≤ z) :
    Real.sinh (r * z) ≤ r * Real.sinh z := by
  let f : ℝ → ℝ := fun y => r * Real.sinh y - Real.sinh (r * y)
  have hd (y : ℝ) : HasDerivAt f
      (r * Real.cosh y - Real.cosh (r * y) * r) y := by
    simpa [f] using (((Real.hasDerivAt_sinh y).const_mul r).sub
      ((Real.hasDerivAt_sinh (r * y)).comp y ((hasDerivAt_id' y).const_mul r)))
  have hm : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
      (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
    intro y hy
    have hy0 : 0 ≤ y := interior_subset hy
    rw [(hd y).deriv]
    have hc := cosh_increasing (mul_nonneg hr hy0) (mul_le_of_le_one_left hy0 hr1)
    exact sub_nonneg.mpr (by rw [mul_comm _ r]; exact mul_le_mul_of_nonneg_left hc hr)
  have h := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hz) hz
  simpa [f, sub_nonneg] using h

theorem contrast {d ν b : ℝ} (hd : 0 ≤ d) (hle : d ≤ ν) (hν : 0 < ν)
    (hb : 0 ≤ b) :
    Real.sinh (b * d) ^ 2 ≤ (d / ν) ^ 2 * Real.sinh (b * ν) ^ 2 := by
  have h := sinh_scale (div_nonneg hd hν.le) ((div_le_one hν).mpr hle) (mul_nonneg hb hν.le)
  rw [show d / ν * (b * ν) = b * d by field_simp <;> ring] at h
  rw [← mul_pow]
  exact pow_le_pow_left₀ (sinh_nonneg_at (mul_nonneg hb hd)) h 2

theorem weighted_double_crossing {ν b : ℝ} (d : ι → ℝ) (hν : 0 < ν)
    (hb : 0 ≤ b) (hw : ∀ i ∈ I, 0 ≤ w i) (hd : ∀ i ∈ I, 0 ≤ d i ∧ d i ≤ ν) :
    (∑ i ∈ I, w i * Real.sinh (b * d i) ^ 2) ≤
      (∑ i ∈ I, w i * (adjacentFraction (d i) ν * adjacentFraction (d i) ν)) *
        Real.sinh (b * ν) ^ 2 := by
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨h0, h1⟩ := hd i hi
  rw [adjacent_near h0 h1, ← sq, mul_assoc]
  exact mul_le_mul_of_nonneg_left (contrast h0 h1 hν hb) (hw i hi)

-- Uncut occupation. Only the lower end of the calibration interval is
-- needed: a tail bounded by L/2 removes at most half of M.
theorem surviving_character {L M T q z : ℝ} (hLM : L ≤ M)
    (hT : T ≤ L / 2) (hq : 0 < q) (hz : q * (M - T) / 3 ≤ z) :
    q * M / 6 ≤ z := by
  have h := mul_le_mul_of_nonneg_left (show M / 2 ≤ M - T by linarith) hq.le
  linarith only [h, hz]

theorem uniform_uncut_deficit {L M U T q z A G : ℝ} (hL : 0 < L)
    (hLM : L ≤ M) (_hMU : M ≤ U) (hT : T ≤ L / 2) (hq : 0 < q)
    (hz : q * (M - T) / 3 ≤ z) (hA : 0 < A) (hAM : A ≤ M)
    (hG : G + z ^ 2 / (2 * A) ≤ M) :
    G ≤ (1 - q ^ 2 / 72) * M := by
  have hM := lt_of_lt_of_le hL hLM
  have hsq := pow_le_pow_left₀ (by positivity) (surviving_character hLM hT hq hz) 2
  have hd : q ^ 2 / 72 * M ≤ z ^ 2 / (2 * A) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * A)).mpr
    calc
      _ ≤ q ^ 2 / 72 * M * (2 * M) :=
        mul_le_mul_of_nonneg_left (by linarith only [hAM]) (by positivity)
      _ = (q * M / 6) ^ 2 := by ring
      _ ≤ _ := hsq
  linarith only [hd, hG]

-- The discarded low mass is measured in the original normalization.
theorem high_character {L M T q z low zHi : ℝ} (hL : 0 < L)
    (hLM : L ≤ M) (hT : T ≤ L / 2) (hq : 0 < q)
    (hz : q * (M - T) / 3 ≤ z) (hlow : low ≤ (q / 24) ^ 2 * M)
    (hHi : z - 2 * Real.sqrt (M * low) ≤ zHi) :
    q * M / 12 ≤ zHi := by
  have hM := lt_of_lt_of_le hL hLM
  have hs : Real.sqrt (M * low) ≤ q * M / 24 := by
    calc
      _ ≤ Real.sqrt (M * ((q / 24) ^ 2 * M)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlow hM.le)
      _ = Real.sqrt ((q * M / 24) ^ 2) := by congr 1 <;> ring
      _ = _ := Real.sqrt_sq (by positivity)
  linarith only [surviving_character hLM hT hq hz, hs, hHi]

-- A one-sided aggregate overestimate preserves the normalized contrast
-- as E/D tends to zero when the three coefficients stay bounded.
theorem aggregate_sandwich {D DQ E B X A C F : ℝ} (hD : 0 < D)
    (_hDQ : 0 ≤ DQ) (hE : 0 ≤ E) (hC : 0 ≤ C)
    (hlo : X ≤ B) (hhi : B ≤ X + C * E)
    (hx : |X - DQ| ≤ A * Real.sqrt (D * E) + F * E) :
    |B / D - DQ / D| ≤ A * Real.sqrt (E / D) + (C + F) * (E / D) := by
  have hroot : Real.sqrt (D * E) = D * Real.sqrt (E / D) := by
    rw [show D * E = D ^ 2 * (E / D) by field_simp <;> ring,
        Real.sqrt_mul (sq_nonneg D), Real.sqrt_sq hD.le]
  obtain ⟨hminus, hplus⟩ := abs_le.mp hx
  rw [← sub_div, abs_div, abs_of_pos hD, div_le_iff₀ hD]
  rw [hroot] at hminus hplus
  rw [add_mul, mul_assoc (C + F), div_mul_cancel₀ _ hD.ne']
  exact abs_le.mpr ⟨by linarith only [hminus, hlo, mul_nonneg hC hE],
                    by linarith only [hplus, hhi]⟩

end
end DASHI.YM.P408.RandomPacketCost
