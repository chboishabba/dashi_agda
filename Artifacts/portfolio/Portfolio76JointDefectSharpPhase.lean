import Mathlib

/- Portfolio76 — source-written scalar algebra candidates.
   The physical phase populations, optimal DAG source replay and
   norm admission remain separate. Kernel verification not performed. -/
namespace Portfolio76

theorem centered_cubic_discriminant (x y : ℝ) :
    (x^2+y^2+(-x-y)^2)^3/2 -
      3*(x^3+y^3+(-x-y)^3)^2 =
      (x-y)^2*(y-(-x-y))^2*((-x-y)-x)^2 := by ring

theorem sharp_phase_quartic (m x y : ℝ) :
    let a := m+x
    let b := m+y
    let c := m-x-y
    let s2 := x^2+y^2+(-x-y)^2
    let s3 := x^3+y^3+(-x-y)^3
    3*(a^2+b^2+c^2)*((a-b)^2+(b-c)^2+(c-a)^2) -
      2*((a^2-b^2)^2+(b^2-c^2)^2+(c^2-a^2)^2) =
      3*m^2*s2-24*m*s3+8*s2^2 := by
  dsimp
  ring

theorem newton_residual {R : Type*} [Ring R] (g X : R) :
    1-g*(X+X-X*g*X) = (1-g*X)*(1-g*X) := by noncomm_ring

theorem split_telescoping (p l r ll lr : ℝ) :
    p+(l+r-p)+(ll+lr-l)=ll+lr+r := by ring

end Portfolio76
