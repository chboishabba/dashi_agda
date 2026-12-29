import Mathlib

/-! Scalar identities for the actual strong-path generated score.
The compact Haar integration, annealed estimates and actual-marginal
non-domination argument are proved separately in the analytical owner.
No physical-gap premise is discharged by this file. -/
set_option autoImplicit false
namespace DASHI.YM.CollectiveShapeAbsorption

theorem strengthBudget (s b ds dt d : ℝ)
    (hs : 0 < s) (hb : 0 < b) (hds : 0 ≤ ds) (hdt : 0 ≤ dt)
    (hd : d = s*ds+b*dt) :
    ds ≤ d/s ∧ dt ≤ d/b := by
  constructor
  · apply (le_div_iff₀ hs).2
    rw [hd]
    nlinarith [mul_nonneg hb.le hdt]
  · apply (le_div_iff₀ hb).2
    rw [hd]
    nlinarith [mul_nonneg hs.le hds]

theorem generatedScoreSplit (M m ds : ℝ) :
    4*M-(4-ds)*m = m*ds+4*(M-m) := by ring

theorem generatedScoreNonnegative (M m ds : ℝ)
    (hm : 0 ≤ m) (hM : m ≤ M) (hds : 0 ≤ ds) :
    0 ≤ 4*M-(4-ds)*m := by
  rw [generatedScoreSplit]
  nlinarith [mul_nonneg hm hds]

theorem shapeAbsorption (M m C : ℝ) :
    m*C = M*C+(m-M)*C := by ring

theorem completeScoreTaylor (U M Mp R d ds : ℝ) :
    U+4*M-(4-ds)*(M-Mp*d+R)
      = U+M*ds+4*Mp*d-Mp*d*ds-(4-ds)*R := by ring

theorem shapeJacobian (s b B : ℝ) (hB : B = 4*s+2*b)
    (hn : B ≠ 0) :
    (4*s)*(-8*b/B)-(2*b)*(8*b/B) = -8*b := by
  field_simp
  rw [hB]
  ring

theorem projectionResidualPairing (Y P res : ℝ)
    (hr : res = Y-P) : res*Y = res^2+res*P := by
  rw [hr]
  ring

theorem signedPairingNotDetermined :
    ∃ (w c g : ℝ), w*c = 0 ∧ w*g ≠ 0 := by
  exact ⟨1, 0, 1, by norm_num, by norm_num⟩

end DASHI.YM.CollectiveShapeAbsorption
