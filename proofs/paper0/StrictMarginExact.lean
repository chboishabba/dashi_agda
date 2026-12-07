import Mathlib

/-! Paper 0: actual ordered-real comparison and finite cumulative margin.
Classical scalar algebra, not a physical estimate. Source-written; kernel pending.
No supplied comparison theorem, custom axioms or placeholders. -/

namespace Paper0

theorem absorption {r p a θ : ℝ}
    (h : r ≤ p - a) (hp : p ≤ θ * a) :
    r ≤ -(1 - θ) * a := by
  nlinarith [h, hp]

theorem strict_absorption {r p a θ : ℝ}
    (h : r ≤ p - a) (hp : p ≤ θ * a)
    (ha : 0 < a) (ht : θ < 1) : r < 0 := by
  have hm : 0 < (1 - θ) * a := mul_pos (sub_pos.mpr ht) ha
  have hb := absorption h hp
  linarith

theorem ratio_signed_iff {p a : ℝ} (ha : 0 < a) :
    p / a < 1 ↔ 0 < a - p := by
  rw [div_lt_iff₀ ha, one_mul, sub_pos]

theorem budget_step {x y a : ℝ}
    (h : y + a ≤ x) : y ≤ x - a := by
  linarith

theorem cumulative_additive (r a : ℕ → ℝ)
    (h : ∀ n, r (n + 1) + a n ≤ r n) (n : ℕ) :
    r n + ∑ i ∈ Finset.range n, a i ≤ r 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    linarith [h n]

theorem one_sub_margin_le_exp (d : ℝ) : 1 - d ≤ Real.exp (-d) := by
  linarith [Real.add_one_le_exp (-d)]

theorem cumulative_exponential (r d : ℕ → ℝ)
    (hn : ∀ n, 0 ≤ r n)
    (hd : ∀ n, d n ≤ 1)
    (h : ∀ n, r (n + 1) ≤ (1 - d n) * r n) (n : ℕ) :
    r n ≤ r 0 * Real.exp (-(∑ i ∈ Finset.range n, d i)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep := h n
    have hscale := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hd n))
    have hpos : 0 ≤ r 0 * Real.exp (-(∑ i ∈ Finset.range n, d i)) :=
      mul_nonneg (hn 0) (Real.exp_pos _).le
    have hcomp := mul_le_mul_of_nonneg_right (one_sub_margin_le_exp (d n)) hpos
    calc
      r (n + 1) ≤ (1 - d n) * r n := hstep
      _ ≤ (1 - d n) * (r 0 * Real.exp (-(∑ i ∈ Finset.range n, d i))) := hscale
      _ ≤ Real.exp (-d n) * (r 0 * Real.exp (-(∑ i ∈ Finset.range n, d i))) := hcomp
      _ = r 0 * Real.exp (-(∑ i ∈ Finset.range (n + 1), d i)) := by
        rw [Finset.sum_range_succ, neg_add, Real.exp_add]
        ring

/-! Relative observation/window scalar receiver. The actual real Hilbert frame
and physical window producers are not premises supplied by this file. -/

theorem weighted_window {ι : Type*} (s : Finset ι)
    (a p m : ι → ℝ) (w n : ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i)
    (hrow : ∀ i ∈ s, w * p i ≤ m i * n) :
    w * (∑ i ∈ s, a i * p i) ≤ (∑ i ∈ s, a i * m i) * n := by
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  calc
    w * (a i * p i) = a i * (w * p i) := by ring
    _ ≤ a i * (m i * n) := mul_le_mul_of_nonneg_left (hrow i hi) (ha i hi)
    _ = (a i * m i) * n := by ring

theorem relative_window_exclusion {ε K w M p n : ℝ}
    (hw : 0 ≤ w) (hn : 0 < n)
    (hframe : (1 - ε)^2 * n ≤ K^2 * p)
    (hwindow : w * p ≤ M * n)
    (hmargin : K^2 * M < w * (1 - ε)^2) : False := by
  have hb : (w * (1 - ε)^2) * n ≤ (K^2 * M) * n := by
    calc
      (w * (1 - ε)^2) * n = w * ((1 - ε)^2 * n) := by ring
      _ ≤ w * (K^2 * p) := mul_le_mul_of_nonneg_left hframe hw
      _ = K^2 * (w * p) := by ring
      _ ≤ K^2 * (M * n) :=
        mul_le_mul_of_nonneg_left hwindow (sq_nonneg K)
      _ = (K^2 * M) * n := by ring
  exact (not_lt_of_ge hb) (mul_lt_mul_of_pos_right hmargin hn)

theorem finite_relative_window_exclusion {ι : Type*}
    (s : Finset ι) (a p m : ι → ℝ) (ε K w n : ℝ)
    (hw : 0 ≤ w) (hn : 0 < n)
    (ha : ∀ i ∈ s, 0 ≤ a i)
    (hframe : (1 - ε)^2 * n ≤ K^2 * (∑ i ∈ s, a i * p i))
    (hrow : ∀ i ∈ s, w * p i ≤ m i * n)
    (hmargin : K^2 * (∑ i ∈ s, a i * m i) < w * (1 - ε)^2) : False :=
  relative_window_exclusion hw hn hframe (weighted_window s a p m w n ha hrow) hmargin

end Paper0

#print axioms Paper0.strict_absorption
#print axioms Paper0.ratio_signed_iff
#print axioms Paper0.cumulative_additive
#print axioms Paper0.cumulative_exponential

#print axioms Paper0.weighted_window
#print axioms Paper0.relative_window_exclusion
#print axioms Paper0.finite_relative_window_exclusion
