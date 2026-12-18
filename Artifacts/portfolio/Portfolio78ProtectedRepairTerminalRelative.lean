import Mathlib
namespace DASHI.Portfolio78
/-- Exact scalar determinant expansion of a symmetric rank-one chart revision. -/
theorem rankOneDet (a b c h u v : ℝ) :
    (a+h*u*u)*(c+h*v*v)-(b+h*u*v)^2 =
      a*c-b*b+h*(c*u*u-2*b*u*v+a*v*v) := by ring
/-- Scalar lower bound used in the conditional same-space reference mismatch. -/
theorem referenceDistanceScalar (p s t : ℝ)
    (hp : 1-(1:ℝ)/4097 ≤ p) (hs : s ≤ (553:ℝ)/1000)
    (ht : p-s ≤ t) : (4467:ℝ)/10000 < t := by linarith
/-- Protected three-coordinate source sum: the third displacement is forced. -/
theorem protectedTriple (a b c : ℝ) (h : a+b+c=0) : c = -a-b := by linarith
end DASHI.Portfolio78
