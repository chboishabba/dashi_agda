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
