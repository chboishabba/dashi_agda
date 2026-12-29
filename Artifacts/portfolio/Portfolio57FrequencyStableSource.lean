import Mathlib
namespace DASHI.Portfolio57
theorem aliasTwo (x y : ℝ) :
    x^2+y^2-(x+y)^2/2 = (x-y)^2/2 := by ring
theorem sourceDensitySplit (x y : ℝ) : (x+y)^2+(x-y)^2=2*(x^2+y^2) := by ring
theorem mixedProducts (a b c d : ℝ) : (a*d)*(b*c)=(a*c)*(b*d) := by ring
end DASHI.Portfolio57
