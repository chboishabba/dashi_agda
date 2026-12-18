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

/-! Band-relative Schur row: denominator-free norm comparison.
The actual operator row and physical gap are not supplied here. -/

theorem relative_row_norm {g d b h p q n : ℝ}
    (hg : 0 ≤ g) (hd : 0 ≤ d) (hb : 0 ≤ b)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hn : 0 ≤ n)
    (hh : b ≤ h) (hh2 : g^2 + b^2 ≤ h^2)
    (horth : p^2 + q^2 = n^2)
    (hrow : g*q ≤ b*p + d*n) :
    (g-d)*n ≤ h*p := by
  have hh0 : 0 ≤ h := le_trans hb hh
  have hl : 0 ≤ g*q := mul_nonneg hg hq
  have hr : 0 ≤ b*p + d*n := add_nonneg (mul_nonneg hb hp) (mul_nonneg hd hn)
  have hsq : (g*q)^2 ≤ (b*p+d*n)^2 := by
    have z := mul_nonneg (sub_nonneg.mpr hrow) (add_nonneg hl hr)
    nlinarith only [z]
  have hscale := mul_nonneg (sub_nonneg.mpr hh2) (sq_nonneg p)
  have hcross := mul_nonneg (sub_nonneg.mpr hh) (mul_nonneg hp (mul_nonneg hd hn))
  have heq : g^2*(p^2+q^2) = (g*n)^2 := by rw [horth]; ring
  have hnorm : (g*n)^2 ≤ (h*p+d*n)^2 := by
    nlinarith only [hsq, hscale, hcross, heq]
  have hgn := mul_nonneg hg hn
  have hpn := add_nonneg (mul_nonneg hh0 hp) (mul_nonneg hd hn)
  have hlinear : g*n ≤ h*p+d*n := by
    by_contra! ht
    have hz := mul_pos (sub_pos.mpr ht) (add_pos_of_pos_of_nonneg
      (lt_of_le_of_lt hpn ht) hpn)
    nlinarith only [hz, hnorm]
  nlinarith only [hlinear]

theorem relative_row_window {g d b h p q n w M : ℝ}
    (hg : 0 ≤ g) (hd : 0 ≤ d) (hb : 0 ≤ b)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hn : 0 < n)
    (hh : b ≤ h) (hh2 : g^2 + b^2 ≤ h^2)
    (hgd : d ≤ g) (hw : 0 ≤ w)
    (horth : p^2 + q^2 = n^2)
    (hrow : g*q ≤ b*p+d*n)
    (hwindow : w*p^2 ≤ M*n^2)
    (hmargin : h^2*M < w*(g-d)^2) : False := by
  have hlin := relative_row_norm hg hd hb hp hq hn.le hh hh2 horth hrow
  have hnn := mul_nonneg (sub_nonneg.mpr hgd) hn.le
  have hpp := mul_nonneg (le_trans hb hh) hp
  have hsq : (g-d)^2*n^2 ≤ h^2*p^2 := by
    have z := mul_nonneg (sub_nonneg.mpr hlin) (add_nonneg hnn hpp)
    nlinarith only [z]
  have ha := mul_le_mul_of_nonneg_left hsq hw
  have hc := mul_le_mul_of_nonneg_left hwindow (sq_nonneg h)
  have hbad := mul_lt_mul_of_pos_right hmargin (sq_pos_of_pos hn)
  nlinarith only [ha, hc, hbad]

/-! P23 denominator-free positive pair-cost / tail receiver.
Actual probability/overlap and spectral window hypotheses remain external. -/
theorem pair_cost_residual {r V B L t : ℝ}
    (hL : 0 < L) (ht : 0 < t)
    (h : t * (L*r-B) ≤ L*V) :
    r ≤ V/t+B/L := by
  have h' : L*r-B ≤ (L*V)/t := (le_div_iff₀ ht).2 (by
    calc
      (L*r-B)*t = t*(L*r-B) := by ring
      _ ≤ L*V := h)
  have hB : (B/L)*L = B := div_mul_cancel₀ B (ne_of_gt hL)
  have hV : (L*V)/t = (V/t)*L := by ring
  apply (mul_le_mul_right hL).mp
  rw [add_mul, hB]
  rw [hV] at h'
  linarith

end Paper0

#print axioms Paper0.strict_absorption
#print axioms Paper0.ratio_signed_iff
#print axioms Paper0.cumulative_additive
#print axioms Paper0.cumulative_exponential

#print axioms Paper0.weighted_window
#print axioms Paper0.relative_window_exclusion
#print axioms Paper0.finite_relative_window_exclusion

#print axioms Paper0.relative_row_norm
#print axioms Paper0.relative_row_window

#print axioms Paper0.pair_cost_residual
