import PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.Gamma.DigammaSeries
import Mathlib.Tactic

/-! Actual reflected Gamma phase derivative, using the already proved
PNT+ all-nonpole digamma series (pin 471f10c8). Classical digamma series
and BMOR Gamma phase attribution retained; PNT+ and Mathlib Apache-2.0.
DASHI comparison, source-written and unelaborated. -/
noncomputable section
namespace Dashi.GRHEPBMORGammaDefectExact
open Complex

def imagTerm (x y : ℝ) (n : ℕ) : ℝ :=
  y/(((n:ℝ)+x)^2+y^2)

theorem imagTerm_compare (x y d : ℝ) (hx : 0 ≤ x)
    (hy : 0 < y) (hd : 0 ≤ d) (n : ℕ) :
    imagTerm (x+d) y n ≤ imagTerm (x-d) y n := by
  unfold imagTerm
  have H : ((n:ℝ)+(x-d))^2+y^2 ≤ ((n:ℝ)+(x+d))^2+y^2 := by
    nlinarith [mul_nonneg (show 0 ≤ (n:ℝ)+x by positivity) hd]
  exact div_le_div_of_nonneg_left hy.le (by positivity) H

theorem imagTerm_difference (x y d : ℝ) (hy : 0 < y) (n : ℕ) :
    imagTerm (x-d) y n-imagTerm (x+d) y n =
      4*y*((n:ℝ)+x)*d /
        ((((n:ℝ)+x-d)^2+y^2)*(((n:ℝ)+x+d)^2+y^2)) := by
  unfold imagTerm
  have h1 : ((n:ℝ)+(x-d))^2+y^2 ≠ 0 := by positivity
  have h2 : ((n:ℝ)+(x+d))^2+y^2 ≠ 0 := by positivity
  have h3 : ((n:ℝ)+x-d)^2+y^2 ≠ 0 := by positivity
  have h4 : ((n:ℝ)+x+d)^2+y^2 ≠ 0 := by positivity
  field_simp [h1,h2,h3,h4] <;> ring

-- The original positive imaginary part is a convergent sum on *every*
-- horizontal line y>0, not only at positive real arguments.
theorem digamma_im_hasSum (x y : ℝ) (hy : 0 < y) :
    HasSum (imagTerm x y) (digamma ((x:ℂ)+(y:ℂ)*I)).im := by
  let z : ℂ := (x:ℂ)+(y:ℂ)*I
  have hZ : ∀ n : ℕ, z ≠ -(n:ℂ) := by
    intro n hn
    have H := congrArg Complex.im hn
    simp [z] at H
    linarith
  have H := Complex.hasSum_digamma hZ
  -- The constant Euler term is real. Use continuous additive projection
  -- on the actual donor series and the explicit inverse imaginary part.
  have hi := Complex.imCLM.hasSum H
  convert hi using 1
  · funext n
    simp [imagTerm,z,one_div,Complex.inv_im,Complex.normSq_apply,
      Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
    ring
  · simp [z]

theorem digamma_reflected_im_nonneg (x y d : ℝ) (hx : 0 ≤ x)
    (hy : 0 < y) (hd : 0 ≤ d) :
    0 ≤ (digamma (((x-d:ℝ):ℂ)+(y:ℂ)*I)).im -
      (digamma (((x+d:ℝ):ℂ)+(y:ℂ)*I)).im := by
  have h1 := digamma_im_hasSum (x-d) y hy
  have h2 := digamma_im_hasSum (x+d) y hy
  have H := (h2.summable.tsum_le_tsum
    (fun n => imagTerm_compare x y d hx hy hd n) h1.summable)
  rw [h1.tsum_eq,h2.tsum_eq] at H
  linarith

end Dashi.GRHEPBMORGammaDefectExact
