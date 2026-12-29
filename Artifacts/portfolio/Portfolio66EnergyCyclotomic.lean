import Mathlib

/- Portfolio 66 scalar identities; source-written, kernel acceptance outstanding. -/
namespace DASHI.Portfolio66

theorem signed_harmonic (h f : ℝ) :
    16*h*f*(1-f) = 4*(h-h*(2*f-1)^2) := by ring

theorem energy_square (l r : ℝ) :
    (l-r)*(l+r)/2 = (l^2-r^2)/2 := by ring

def rotate (p : ℤ × ℤ) : ℤ × ℤ := (-p.2, p.1-p.2)

theorem rotate_three (p : ℤ × ℤ) :
    rotate (rotate (rotate p)) = p := by
  rcases p with ⟨a,b⟩
  simp [rotate]

theorem rotate_add (p q : ℤ × ℤ) :
    rotate (p.1+q.1,p.2+q.2) =
      ((rotate p).1+(rotate q).1,(rotate p).2+(rotate q).2) := by
  simp [rotate]
  constructor <;> ring

end DASHI.Portfolio66
