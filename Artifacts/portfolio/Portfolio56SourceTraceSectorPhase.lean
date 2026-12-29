import Mathlib
namespace DASHI.Portfolio56
theorem splitProductBound (e d eps : ℝ) (hd : 0 ≤ d) (h : e ≤ eps) :
    e*d ≤ eps*d := mul_le_mul_of_nonneg_right h hd
theorem traceConstant :
    (2 : ℚ) * (1 / ((6/875 : ℚ)*(1/2)) + (1/2)/(3*(3/625 : ℚ)))
      = 5875/9 := by norm_num
theorem traceImprovement : (5875/9 : ℚ) < 3500/3 := by norm_num
theorem vectorStateSum (a b c d : ℝ) :
    ((a+b)^2+(c+d)^2)+((a-b)^2+(c-d)^2) =
      2*(a^2+b^2+c^2+d^2) := by ring
theorem cpTriple (b d e f cr ci : ℝ) :
    (e*f)*((b*d+cr*e)*(-f*ci)+(ci*e)*(f*cr)) =
      -b*d*e*f^2*ci := by ring
end DASHI.Portfolio56
