import Mathlib

/-! Finite arithmetic and orthogonal tensor obstruction for the
original Wilson paired-shift calculation. The continuous conditional
measure and mesh estimate are proved in the analytical owner, not
assumed as a neutral spectral gap. Johl Brown / DASHI. -/
set_option autoImplicit false
namespace DASHI.YM.RegularHolonomy

/-- Bounded midpoint log cost gives a bound on the sum of both shifted weights. -/
theorem pairedWeight (u p m C : ℝ) (h : 2*u - 2*C ≤ p+m) :
    2 * Real.exp (u-C) ≤ Real.exp p + Real.exp m := by
  have h₁ : Real.exp (u-C) ≤ Real.exp ((p+m)/2) :=
    Real.exp_le_exp.mpr (by linarith)
  have h₂ : Real.exp ((p+m)/2)^2 = Real.exp p * Real.exp m := by
    rw [pow_two, ← Real.exp_add]
    rw [show (p+m)/2 + (p+m)/2 = p+m by ring, Real.exp_add]
  have h₃ : 2*Real.exp ((p+m)/2) ≤ Real.exp p + Real.exp m := by
    by_contra! hn
    have ha : 0 < Real.exp p + Real.exp m :=
      add_pos (Real.exp_pos _) (Real.exp_pos _)
    have hb := mul_pos (sub_pos.mpr hn)
      (add_pos (show 0 < 2*Real.exp ((p+m)/2) by positivity) ha)
    nlinarith [sq_nonneg (Real.exp p - Real.exp m), h₂]
  linarith

/-- The good set receives the combined push-forward of the bad set. -/
theorem successFloor (b g c : ℝ) (hc : 0 < c)
    (hbg : b+g = 1) (h : c*b ≤ g) : c/(1+c) ≤ g := by
  apply (div_le_iff₀ (by linarith : 0 < 1+c)).2
  have heq : c*(1-g) = c*b := by rw [show 1-g=b by linarith]
  nlinarith

/-- A finite adjoint Gram lower bound on a net extends to the sphere
    if its stacked response is Lipschitz; this is the norm budget step. -/
theorem netFloor (a b L eta : ℝ) (h₁ : a ≤ b+L*eta)
    (h₂ : L*eta ≤ a/2) : a/2 ≤ b := by linarith

/-- The invariant metric survives simultaneous rotations. This is the
    coefficient identity for the neutral tensor sum of e_i ⊗ e_i. -/
theorem neutralContraction {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (hR : R * R.transpose = 1) (i j : Fin n) :
    ∑ k, R i k * R j k = (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
  have h := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A i j) hR
  simpa [Matrix.mul_apply, Matrix.transpose_apply] using h

end DASHI.YM.RegularHolonomy
