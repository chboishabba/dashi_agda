import Mathlib

/-! JMD/DASHI: scalar sign and separation seams of the original
centred chordal primitive. Theodosiadis retains the global image
theorem attribution. Complex differentiation, integration and
boundary transport remain separate kernel obligations. -/

open scoped BigOperators
namespace DASHI.LoewnerChordal

-- Im(a/(x+i*y-r)) in the actual transformed primitive.
def residueImag (a r x y : ℝ) : ℝ :=
  -a*y / ((x-r)^2+y^2)

theorem residueImag_nonneg (a r x y : ℝ)
    (ha : a ≤ 0) (hy : 0 < y) :
    0 ≤ residueImag a r x y := by
  unfold residueImag
  have hd : 0 < (x-r)^2+y^2 := by positivity
  exact div_nonneg (mul_nonneg (neg_nonneg.mpr ha) hy.le) hd.le

theorem transformed_im_pos {ι : Type*} (s : Finset ι)
    (a r : ι → ℝ) (x y A3 : ℝ)
    (ha : ∀ i ∈ s, a i ≤ 0) (hy : 0 < y) (hA3 : A3 ≤ 0) :
    0 < (∑ i ∈ s, residueImag (a i) (r i) x y) +
        y/(x^2+y^2) - A3*y := by
  have hs : 0 ≤ ∑ i ∈ s, residueImag (a i) (r i) x y :=
    Finset.sum_nonneg (fun i hi => residueImag_nonneg _ _ _ _ (ha i hi) hy)
  have hp : 0 < y/(x^2+y^2) := by positivity
  have hm : 0 ≤ -A3*y := mul_nonneg (neg_nonneg.mpr hA3) hy.le
  linarith

-- A full period is strictly greater than the entire boundary-level span.
theorem spiral_period_gap (A : ℝ) (hA : 1/2 ≤ A)
    (d k : ℝ) (hd : |d| ≤ Real.pi*(2*A-1)) (hk : 1 ≤ |k|) :
    d ≠ 2*Real.pi*A*k := by
  intro h
  have hpos : 0 ≤ 2*Real.pi*A := by positivity
  have hlarge : 2*Real.pi*A ≤ 2*Real.pi*A*|k| := by
    nlinarith [mul_nonneg hpos (sub_nonneg.mpr hk)]
  have habs : |d| = 2*Real.pi*A*|k| := by
    rw [h, abs_mul, abs_of_nonneg hpos]
  have hp : 0 < Real.pi := Real.pi_pos
  rw [habs] at hd
  linarith

end DASHI.LoewnerChordal
