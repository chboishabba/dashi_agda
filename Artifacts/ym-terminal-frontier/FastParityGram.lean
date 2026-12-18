import Mathlib

/-! Relative fast-chart parity budget, TG185/TG184 FP2.
The analytic orbit law and variance inputs remain in the proof note.
Wilson DOI 10.1103/PhysRevD.10.2445. No uniform physical margin. -/
set_option autoImplicit false
namespace DASHI.YM.FastParityGram

theorem oddVarianceFloor (v a t : ℝ)
    (h : a^2 ≤ t^2 * v) :
    (1-t^2)*v ≤ v-a^2 := by
  linarith

theorem pairVariance (e o t : ℝ) :
    (1+t)/2*(e+o)^2 + (1-t)/2*(e-o)^2 -
      (e+t*o)^2 = (1-t^2)*o^2 := by
  ring

theorem restoreMixture (p x y v w : ℝ) :
    p*(v+x^2)+(1-p)*(w+y^2)-(p*x+(1-p)*y)^2 =
      p*v+(1-p)*w+p*(1-p)*(x-y)^2 := by
  ring

theorem parityCrossBudget (e o c m : ℝ)
    (he : 0 ≤ e) (ho : 0 ≤ o) (hm : 0 ≤ m)
    (hc : 2*|c| ≤ m*(e+o)) :
    (1-m)*(e+o) ≤ e+o+2*c ∧
      e+o+2*c ≤ (1+m)*(e+o) := by
  constructor
  · linarith [neg_abs_le c]
  · linarith [le_abs_self c]

end DASHI.YM.FastParityGram
