import Mathlib
namespace DASHI.Portfolio86
-- Scalar receiver for the graph rank proof (matrix rank steps are prose).
-- Calibration: Brox CP100-F/CP102-F, classical Fano rank inequalities.
theorem graphDefectBudget (d r r0 s t l h : ℤ)
    (h1 : r0 = 2*d+s) (h2 : s+t ≥ d)
    (h3 : t ≤ h) (h4 : r0 ≤ r+l) :
    r-2*d+l+h ≥ d := by omega
end DASHI.Portfolio86
