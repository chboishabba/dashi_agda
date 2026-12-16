import Mathlib

/-! STS3–5 scalar identities used in the original strong-path
conditional spatial-score calculation. Analytic compact Haar
transport, annealed moments and physical-scale estimates are
not proved by this scalar file. -/

set_option autoImplicit false
namespace DASHI.YM.StrongSpatialScoreTransport

theorem weightedDeficitBudget (B t a L : ℝ)
    (hL : L = B - a) (ha : a ≤ t) :
    B - t ≤ L := by linarith

theorem badStapleEnergy (beta s t a L : ℝ)
    (hs : beta / 2 ≤ s) (ht : t ≤ beta)
    (ha : a ≤ t) (hL : L = 4*s + 2*beta - a) :
    3*beta ≤ L := by linarith

theorem centeredVacuumCancellation
    (A A0 classical classical0 vacuum rem rem0 : ℝ)
    (hA : A = classical - vacuum + rem)
    (hA0 : A0 = classical0 - vacuum + rem0) :
    A - A0 = classical - classical0 + (rem - rem0) := by
  linarith

theorem angularAxialDecomposition
    (wq wp x m wperpq : ℝ)
    (h : wq = wp*x + wperpq) :
    wq - wp*m = wp*(x-m) + wperpq := by
  rw [h]
  ring

theorem localVarianceSplit
    (a b c d : ℝ) :
    (a+b)^2 - a^2 - b^2 + (c+d)^2 - c^2 - d^2 =
      2*(a*b+c*d) := by ring

end DASHI.YM.StrongSpatialScoreTransport
