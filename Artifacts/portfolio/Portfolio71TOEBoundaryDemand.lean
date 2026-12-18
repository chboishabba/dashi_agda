import Mathlib

/- Source-written algebraic candidates for the original H15 seam.
   The row-span membership and restriction hypotheses are established
   analytically in the proof ledger; no kernel replay is claimed. -/
namespace Portfolio71

theorem glue_consistent {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f g : A →+ B) (a a' b b' : A)
    (agree : f (a-a') = g (b'-b)) :
    f a + g b = f a' + g b' := by
  rw [map_sub, map_sub] at agree
  calc
    f a + g b = f a' + g b + (f a - f a') := by abel
    _ = f a' + g b + (g b' - g b) := by rw [agree]
    _ = f a' + g b' := by abel

theorem split_gain_polynomial (a b x y : ℝ) :
    (a+b)*(a*x^2+b*y^2)-(a*x+b*y)^2 =
      a*b*(x-y)^2 := by ring

theorem cubic_shift_even (x h : ℚ) :
    ((x+h)^3-x^3) + ((-x+h)^3-(-x)^3) - 2*h^3 =
      6*x^2*h := by ring

end Portfolio71
