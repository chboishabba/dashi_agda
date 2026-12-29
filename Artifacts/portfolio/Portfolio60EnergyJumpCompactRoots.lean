import Mathlib
namespace DASHI.Portfolio60
theorem energyJump (a b l : ℝ) :
    a^2-b^2-2*l*(a-b)=(a-b)*(a+b-2*l) := by ring
theorem diskReciprocalNumerator (a x y : ℝ) (h : x^2+y^2 ≤ a^2) :
    (a+x)^2+y^2 ≤ 2*a*(a+x) := by nlinarith
theorem representativePhase (a b c : ℂ) (h : a*b=1) :
    (c*a)*b=c := by rw [mul_assoc,h,mul_one]
end DASHI.Portfolio60
