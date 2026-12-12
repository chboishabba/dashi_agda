import Mathlib

/-! Algebraic steps in the complete Wilson scalar-score time budget.
The original compact integration, trace expansion and pressure estimate
are in the analytical P.408 owner. No physical gap is assumed or claimed.
Johl Brown / DASHI. -/
namespace DASHI.YM.ScalarScoreTime

theorem foldedMonotone (y a b : ℝ) (hy : y ≤ 1) (hab : b ≤ a) :
    a*y+b ≤ a+b*y := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hy)]

/-- The constant thermal plateau cancels in the two-sided difference. -/
theorem foldedSecondDifference (y a b c : ℝ) :
    (a+b*y^2+c)-2*(a*y+b*y+c)+(a*y^2+b+c) =
      (1-y)^2*(a+b) := by ring

theorem foldedFourthDifference (y a b c : ℝ) :
    (a+b*y^4+c)-4*(a*y+b*y^3+c)+6*(a*y^2+b*y^2+c)-
      4*(a*y^3+b*y+c)+(a*y^4+b+c) =
      (1-y)^4*(a+b) := by ring

/-- Both periodic arcs consume one susceptibility budget. -/
theorem distanceCount (d : ℕ) : d ≤ 2*(d/2)+1 := by omega

theorem foldCap (w z cap C : ℝ) (hw : 0 ≤ w) (hc : 0 ≤ cap)
    (hz : 0 ≤ z) (h₁ : w ≤ cap) (h₂ : z ≤ C) :
    2*w*z ≤ 2*cap*C := by
  have h₃ := mul_le_mul h₁ h₂ hz hc
  linarith

end DASHI.YM.ScalarScoreTime

namespace DASHI.YM.ScalarScoreTime

/-- Pair of powers y^j and y^(m-j), retaining both half-cylinder ends. -/
theorem halfPairPower (x y : ℝ) (hx : x ≤ 1) (hy : y ≤ 1) :
    x + y ≤ 1 + x*y := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]

/-- Scalar half-cylinder budget after the paired geometric sum bound. -/
theorem halfTangentBudget (m J z : ℝ) (hJ : 0 ≤ J)
    (h : 2*J ≤ m*z) : 4*J^2 ≤ 2*m*J*z := by
  nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 2*J by linarith)]

/-- Common-normalized doubled response retains both differentiated halves. -/
theorem halfProductRule (r t f : ℝ) :
    f*t*f*r + f*r*f*t = 2*t*f*r*f := by ring

end DASHI.YM.ScalarScoreTime

namespace DASHI.YM.ScalarScoreTime

/-- The radial response of the marked amplitude cancels in the ratio. -/
theorem lossCenteredMoment {ι : Type*} [Fintype ι]
    (w f : ι → ℝ) (D E R : ℝ)
    (hD : (∑ i, w i) = D) (hE : (∑ i, w i * f i) = E)
    (hR : E = R * D) : (∑ i, w i * (f i - R)) = 0 := by
  calc
    _ = ∑ i, (w i * f i - w i * R) := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hD, hE, hR]
      ring

/-- Variance suppression from a paid second-moment tail. -/
theorem lossVarianceCap (m R c tail : ℝ) (h : m ≤ c * R + tail) :
    m - R^2 ≤ R * (c - R) + tail := by
  nlinarith

/-- Bounded loss on the regularized witness, including its fixed atom. -/
theorem regularizedLossVariance (m R : ℝ) (h : m ≤ 4 * R) :
    m - R^2 ≤ R * (4 - R) := by nlinarith

/-- Exact regrouping of the five-placement derivative into ratio drift. -/
theorem lossRatioNumerator (D E R Dd Ed : ℝ) (h : E = R * D) :
    Ed * D - E * Dd = D * (Ed - R * Dd) := by rw [h]; ring

end DASHI.YM.ScalarScoreTime
