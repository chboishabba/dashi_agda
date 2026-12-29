import Mathlib

/- Portfolio 70 scalar candidates, not kernel accepted. -/
namespace Portfolio70

theorem quadratic_shift (q b x h : ZMod 3) :
    q*(x+h)^2+b*(x+h)-(q*x^2+b*x) =
      2*q*x*h+q*h^2+b*h := by ring

theorem cubic_return (a b c t : ℚ) :
    a^3+t*b^3+t^2*c^3+6*t*a*b*c =
    a^3+t*b^3+t^2*c^3+3*t*a*b*c+3*t*a*b*c := by ring

theorem weighted_deficit (w f y : ℝ) :
    w*(y*(1-y)-f*(1-f)) =
      w*(f-y)^2 + w*(y-f)*(1-2*y) := by ring

theorem cross_payment (a b e x y : ℝ)
    (ha : 0 < a) (hd : e^2 ≤ a*b) :
    0 ≤ a*x^2+b*y^2-2*e*x*y := by
  have hh : 0 ≤ (a*x-e*y)^2+(a*b-e^2)*y^2 :=
    add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hd) (sq_nonneg _))
  apply nonneg_of_mul_nonneg_left ?_ ha
  nlinarith only [hh]

end Portfolio70
