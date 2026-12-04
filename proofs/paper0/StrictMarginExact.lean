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

end Paper0

#print axioms Paper0.strict_absorption
#print axioms Paper0.ratio_signed_iff
#print axioms Paper0.cumulative_additive
#print axioms Paper0.cumulative_exponential
