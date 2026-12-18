import Mathlib

/- Portfolio 65 source-written scalar identities; kernel acceptance outstanding. -/
namespace DASHI.Portfolio65

theorem harmonicSplit (f t : ℝ) :
    t^2*f+(1-t)^2*(1-f)=f*(1-f)+(t-(1-f))^2 := by ring

theorem harmonicLower (f t : ℝ) :
    f*(1-f) ≤ t^2*f+(1-t)^2*(1-f) := by
  rw [harmonicSplit]
  linarith [sq_nonneg (t-(1-f))]

theorem traceRepair (a b c : ℤ) :
    (a-b)+(b-c)+(c-a)=0 := by ring

theorem sumRepair (a b c : ℤ) :
    b+(a-b)=a ∧ c+(a-c)=a := by constructor <;> ring

theorem radixPhase (y d t : ℚ) :
    (y+2*t/3)*d=y*d+2*t*d/3 := by ring

end DASHI.Portfolio65
