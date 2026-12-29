import Mathlib
namespace DASHI.Portfolio79
theorem trianglePotential (a b c : ℝ) :
    (a-b)+(b-c)+(c-a)=0 := by ring
theorem balancedPermutation (a b c d e f : ℝ)
    (h₁ : a+b+c=0) (h₂ : d+e+f=0) :
    (a-d)+(b-e)+(c-f)=0 := by linarith
theorem commonShift (a b t : ℝ) : (a+t)-(b+t)=a-b := by ring
end DASHI.Portfolio79
