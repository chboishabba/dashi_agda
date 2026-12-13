import Mathlib

/- Portfolio 67 scalar algebra; source-written, kernel acceptance outstanding. -/
namespace DASHI.Portfolio67

theorem allocation_deficit (w f y q : ℝ)
    (h : w * (1 - 2*y) = q) :
    w*y*(1-y)-w*f*(1-f) = w*(f-y)^2+q*(y-f) := by
  calc
    w*y*(1-y)-w*f*(1-f) =
        w*(f-y)^2+(w*(1-2*y))*(y-f) := by ring
    _ = _ := by rw [h]

def pairNorm (a b : ℤ) : ℤ := a*a-a*b+b*b

theorem rotation_norm (a b : ℤ) :
    pairNorm (-b) (a-b) = pairNorm a b := by
  unfold pairNorm
  ring

theorem pair_norm_nonneg (a b : ℤ) : 0 ≤ pairNorm a b := by
  unfold pairNorm
  nlinarith [sq_nonneg (a-b), sq_nonneg a, sq_nonneg b]

end DASHI.Portfolio67
