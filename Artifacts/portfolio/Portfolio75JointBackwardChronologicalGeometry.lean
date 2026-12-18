import Mathlib

/- Portfolio75: scalar identity candidates, source-written only.
   Actual source guards, conditional independence and physical acceptance
   are distinct. No proof-kernel execution claimed. -/
namespace Portfolio75

theorem cleared_split_gain (x y a b : ℝ) :
    x^2*b*(a+b)+y^2*a*(a+b)-(x+y)^2*a*b =
      (b*x-a*y)^2 := by ring

theorem inverse_residual {R : Type*} [Ring R] (g gi X : R)
    (h : gi*g = 1) :
    gi-X = gi*(1-g*X) := by
  rw [mul_sub, mul_one, ← mul_assoc, h, one_mul]

theorem mixed_centering (a c e f h : ℝ) :
    (a+e)*h*(c+f)-a*h*c =
      e*h*c+a*h*f+e*h*f := by ring

theorem actual_clock_checkpoint (a b : ℕ) :
    a*b = b*a := Nat.mul_comm _ _

end Portfolio75
