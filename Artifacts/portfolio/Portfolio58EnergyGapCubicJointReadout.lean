import Mathlib
namespace DASHI.Portfolio58
theorem cpScaled (b d e f x y : ℝ) :
    (e*f)*((b*d+x*e)*(-f*y)+(y*e)*(f*x)) = -b*d*e*f^2*y := by ring
theorem jointRank (d a : ℕ) :
    (d+1)*(d+1)*a + a = ((d+1)*a)+((d+1)*a)+d*d*a := by ring
theorem fibreResidual (a b c : ℝ) :
    3*(a^2+b^2+c^2)-(a+b+c)^2=(a-b)^2+(a-c)^2+(b-c)^2 := by ring
end DASHI.Portfolio58
