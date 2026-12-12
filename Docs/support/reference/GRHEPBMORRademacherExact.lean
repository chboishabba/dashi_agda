import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic
import GRHEPBMORGammaDefectExact

/-! BMOR Theorem 5.7: actual Gamma ratio recurrence with alternating
parity, and scalar maximum-principle and endpoint-convexity identities.
Classical Gamma recurrence, Rademacher (1959), BMOR (2021), Mathlib
and PNT+ attribution retained. DASHI proof candidates, unelaborated. -/
noncomputable section
namespace Dashi.GRHEPBMORRademacherExact
open Complex

def ratioEven (s : ℂ) : ℂ := Gamma ((1-s)/2)/Gamma (s/2)
def ratioOdd (s : ℂ) : ℂ := Gamma ((2-s)/2)/Gamma ((1+s)/2)

theorem gamma_nonzero_im {z : ℂ} (hz : z.im ≠ 0) : Gamma z ≠ 0 := by
  apply Complex.Gamma_ne_zero
  intro n H
  apply hz
  simpa using congrArg Complex.im H

-- The original reflection/duplication quotient can be transported by
-- the simpler alternating Gamma recurrence, before taking the norm.
theorem ratioEven_shift (s : ℂ) (hs : s.im ≠ 0) :
    ratioEven s = (s/2)*ratioOdd (s+1) := by
  have hz : s/2 ≠ 0 := by
    intro H
    apply hs
    have H' := congrArg Complex.im H
    simp [Complex.div_im] at H'
    linarith
  have hG : Gamma (s/2) ≠ 0 := by
    apply gamma_nonzero_im
    simp [Complex.div_im]
    exact hs
  unfold ratioEven ratioOdd
  rw [show (2-(s+1))/2=(1-s)/2 by ring,
    show (1+(s+1))/2=s/2+1 by ring,Gamma_add_one _ hz]
  field_simp [hz,hG] <;> ring

theorem ratioOdd_shift (s : ℂ) (hs : s.im ≠ 0) :
    ratioOdd s = -(s/2)*ratioEven (s+1) := by
  have hz : -(s/2) ≠ 0 := by
    intro H
    apply hs
    have H' := congrArg Complex.im H
    simp [Complex.div_im] at H'
    linarith
  unfold ratioOdd ratioEven
  rw [show (1-(s+1))/2= -(s/2) by ring,
    show (2-s)/2= -(s/2)+1 by ring,Gamma_add_one _ hz]
  ring

def parityRatio (a : Bool) (s : ℂ) : ℂ :=
  if a then ratioOdd s else ratioEven s

theorem parityRatio_norm_shift (a : Bool) (s : ℂ) (hs : s.im ≠ 0) :
    ‖parityRatio a s‖ = (‖s‖/2)*‖parityRatio (!a) (s+1)‖ := by
  cases a <;> simp [parityRatio,ratioEven_shift s hs,ratioOdd_shift s hs,
    norm_mul,norm_div]

def flipParity : Nat → Bool → Bool
  | 0,a => a
  | k+1,a => flipParity k (!a)

-- Literal finite shift product, including k=0. The residual strip
-- bound is separate, not replaced by an assumed global ratio bound.
theorem parityRatio_norm_shift_nat (k : ℕ) (a : Bool) (s : ℂ)
    (hs : s.im ≠ 0) :
    ‖parityRatio a s‖ =
      (∏ j ∈ Finset.range k, ‖s+(j:ℂ)‖/2) *
        ‖parityRatio (flipParity k a) (s+(k:ℂ))‖ := by
  induction k generalizing a s with
  | zero => simp [flipParity]
  | succ k ih =>
    have hs' : (s+1).im ≠ 0 := by simpa using hs
    rw [parityRatio_norm_shift a s hs,ih (!a) (s+1) hs',
      Finset.prod_range_succ',flipParity]
    push_cast
    have he : (∏ j ∈ Finset.range k, ‖s+1+(j:ℂ)‖/2) =
      ∏ j ∈ Finset.range k, ‖s+((j+1:ℕ):ℂ)‖/2 := by
      apply Finset.prod_congr rfl
      intro j _
      push_cast
      congr 2
      ring
    rw [he]
    simp only [Nat.cast_zero,add_zero]
    rw [show s+1+(k:ℂ)=s+((k:ℂ)+1) by ring]
    ring

-- The two partial second derivatives of
-- (b-sigma)*log((1+sigma)^2+t^2)/2 add to the strictly negative
-- expression below. Analytic differentiation and maximum principle
-- are recorded in the ordinary proof; this is their exact scalar weld.
theorem strip_weight_laplacian (u t e : ℝ) (hu : 0 < u) :
    (-2*u/(u^2+t^2)+e*(t^2-u^2)/(u^2+t^2)^2) +
      e*(u^2-t^2)/(u^2+t^2)^2 = -2*u/(u^2+t^2) := by ring

theorem strip_weight_laplacian_negative (u t : ℝ) (hu : 0 < u) :
    -2*u/(u^2+t^2) < 0 :=
  div_neg_of_neg_of_pos (by linarith) (by positivity)

-- Convexity numerator for the actual reflected phase upper envelope.
theorem endpoint_convexity_numerator (p y v : ℝ)
    (hp : 1/4 ≤ p) (hv : 0 ≤ v) (hv' : v ≤ 5/16) :
    0 < (p^2+y^2)^2-3*(y^2-p^2)*v^2 := by
  have hp2 : (1/16:ℝ) ≤ p^2 := by
    nlinarith [mul_nonneg (show 0 ≤ p-1/4 by linarith)
      (show 0 ≤ p+1/4 by linarith)]
  have hv2 : v^2 ≤ (5/16:ℝ)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ 5/16-v by linarith)
      (show 0 ≤ 5/16+v by linarith)]
  by_cases h : 0 < y^2-p^2
  · have hcoef : 0 < 8*p^2-3*v^2 := by linarith
    have H := mul_pos hcoef h
    have he : (p^2+y^2)^2-3*(y^2-p^2)*v^2 =
      (y^2-3*p^2)^2+(8*p^2-3*v^2)*(y^2-p^2) := by ring
    rw [he]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) H
  · have H : 0 < (p^2+y^2)^2 := by
      apply sq_pos_of_pos
      linarith [sq_nonneg y]
    have H' := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h)
      (show 0 ≤ 3*v^2 by positivity)
    linarith

end Dashi.GRHEPBMORRademacherExact
