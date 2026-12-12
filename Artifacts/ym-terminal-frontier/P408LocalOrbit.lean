import Mathlib

/-! DASHI / Johl Brown, P.408 finite local orbit elimination.
Classical Vandermonde interpolation. This is the algebraic face only;
physical locality, joint spectral calculus and the common rate are separate.
-/
namespace DASHI.YM.P408

variable {K : Type*} [Field K]

theorem localOrbit_eliminate (a b c x y z : K) :
    (a*a*x + b*b*y + c*c*z) - (b+c)*(a*x+b*y+c*z) +
      b*c*(x+y+z) = (a-b)*(a-c)*x := by
  ring

theorem localOrbit_detect (a b c x y z : K)
    (hab : a ≠ b) (hac : a ≠ c)
    (h0 : x+y+z = 0) (h1 : a*x+b*y+c*z = 0)
    (h2 : a*a*x+b*b*y+c*c*z = 0) : x = 0 := by
  have h := localOrbit_eliminate a b c x y z
  rw [h0, h1, h2] at h
  simp only [mul_zero, sub_zero, add_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left
    (mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hac))

theorem twoProbe_kernel (a b c : K) :
    (b-c)+(c-a)+(a-b) = 0 ∧
      a*(b-c)+b*(c-a)+c*(a-b) = 0 := by
  constructor <;> ring

theorem twoProbe_third (a b c : K) :
    a*a*(b-c)+b*b*(c-a)+c*c*(a-b) = (a-b)*(a-c)*(b-c) := by
  ring

end DASHI.YM.P408
