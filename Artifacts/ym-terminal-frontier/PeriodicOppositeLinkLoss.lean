import Mathlib

/-! Finite real-arithmetic consumption of the mixed opposite-link Wilson
score bound. The analytic Haar integration and actual periodic incidence
are in the retained bridge analytical owner. No mass gap is asserted. -/

set_option autoImplicit false

namespace DASHI.YM.PeriodicOppositeLinkLoss

theorem mixedCoefficientCost (beta c V : ℝ) (hb : 0 < beta)
    (hv : 0 ≤ V)
    (h : 2 * beta * |c| ≤ 180 * beta * Real.sqrt V) :
    c^2 ≤ 8100 * V := by
  have h₁ : |c| ≤ 90 * Real.sqrt V := by
    apply (mul_le_mul_left hb).mp
    linarith
  have h₂ : 0 ≤ (90 * Real.sqrt V - |c|) *
      (90 * Real.sqrt V + |c|) :=
    mul_nonneg (sub_nonneg.mpr h₁)
      (add_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg V))
        (abs_nonneg c))
  nlinarith [Real.sq_sqrt hv, sq_abs c]

theorem periodicFloor (C V D : ℝ) (hCV : C ≤ 8100 * V)
    (hVD : V ≤ 12 * D) : C / 97200 ≤ D := by
  linarith

end DASHI.YM.PeriodicOppositeLinkLoss

namespace DASHI.YM.PeriodicOppositeLinkLoss

/-- Removing a contact score orthogonal to the exterior mark preserves
    its complete signed pairing. No normalization change. -/
theorem contactRemoval {ι : Type*} [Fintype ι] (w f g q : ι → ℝ)
    (h : ∑ i, w i * q i * g i = 0) :
    (∑ i, w i * (f i - q i) * g i) = ∑ i, w i * f i * g i := by
  calc
    _ = ∑ i, (w i * f i * g i - w i * q i * g i) := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = _ := by rw [Finset.sum_sub_distrib, h, sub_zero]

/-- Exact squared-norm decrease under orthogonal contact removal. -/
theorem contactRemovalNorm {ι : Type*} [Fintype ι] (w f q : ι → ℝ)
    (h : ∑ i, w i * (f i - q i) * q i = 0) :
    (∑ i, w i * (f i)^2) =
      (∑ i, w i * (f i - q i)^2) + ∑ i, w i * (q i)^2 := by
  calc
    _ = ∑ i, (w i * (f i - q i)^2 + w i * (q i)^2 +
        2 * (w i * (f i - q i) * q i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, h, mul_zero, add_zero]

/-- Polynomial heat estimate used for all dual readouts at once. -/
theorem heatScalarMul (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) :
    ((n : ℝ) + 1) * (1-x) * x^n ≤ 1 := by
  have hp : ∀ k : ℕ, x^k ≤ 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      calc
        x^k * x ≤ 1 * x := mul_le_mul_of_nonneg_right ih hx
        _ ≤ 1 := by simpa using hx1
  induction n with
  | zero => simp; linarith
  | succ n ih =>
    calc
      ((↑(n+1) : ℝ) + 1) * (1-x) * x^(n+1) =
          x * (((n : ℝ) + 1) * (1-x) * x^n) + (1-x)*x^(n+1) := by
        push_cast
        rw [pow_succ]
        ring
      _ ≤ x * 1 + (1-x) * 1 := add_le_add
        (mul_le_mul_of_nonneg_left ih hx)
        (mul_le_mul_of_nonneg_left (hp (n+1)) (sub_nonneg.mpr hx1))
      _ = 1 := by ring

/-- Relative soft-band consequence, not a lower bound on the spectrum. -/
theorem softReadout (R C E ε N : ℝ) (hC : 0 ≤ C)
    (hR : R ≤ C * E) (hE : E ≤ ε * N) : R ≤ C * ε * N := by
  calc
    R ≤ C * E := hR
    _ ≤ C * (ε * N) := mul_le_mul_of_nonneg_left hE hC
    _ = C * ε * N := by ring

end DASHI.YM.PeriodicOppositeLinkLoss
