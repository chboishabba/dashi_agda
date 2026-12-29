import GRHEPVariableWidthMassExact
import Zeta23.ThmE.FullLineChiProof
import PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.Gamma.DigammaSeries
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! DASHI / Johl Brown. Shifted width of the original completed Dirichlet
divisor. Reflection is at 1/2 ± w at the SAME height, not opposite
ordinates in a substitute zero carrier. PNT+, zeta23, Mathlib attribution
retained. Source-written, unelaborated. -/
noncomputable section
namespace Dashi.GRHEPShiftedWidthMassExact
open Complex Set Zeta23 Zeta23.ThmE Complex.Hadamard
open Dashi.GRHEPActualReflectionExact Dashi.GRHEPDivisorFiberExact
open Dashi.GRHEPCompletedOrderAssemblyExact Dashi.GRHEPCanonicalKernelExact
open Dashi.GRHEPRealMassExact Dashi.GRHEPVariableWidthMassExact

def right (w t : ℝ) : ℂ := ((1/2+w:ℝ):ℂ)+(t:ℂ)*I
def left (w t : ℝ) : ℂ := ((1/2-w:ℝ):ℂ)+(t:ℂ)*I

theorem shifted_kernel (r : ℂ) {w : ℝ} (hw : 0<w)
    (t : ℝ) (hr : r.re=1/2) :
    1/(right w t-r)-1/(left w t-r) =
      ((widthKernel w (r.im-t):ℝ):ℂ) := by
  let z : ℂ := r-(t:ℂ)*I
  have hz : z.re=1/2 := by simp [z,hr]
  have hi : z.im=r.im-t := by simp [z]
  have H := width_kernel_eq z hw hz
  rw [hi] at H
  convert H using 1 <;> unfold right left z <;> ring



-- Before GRH: retain the actual horizontal displacement on the
-- same completed divisor. Classical paired Poisson kernel.
def stripKernel (w a y : ℝ) : ℝ :=
  (w-a)/((w-a)^2+y^2)+(w+a)/((w+a)^2+y^2)

def stripDen (w a y : ℝ) : ℝ :=
  ((w-a)^2+y^2)*((w+a)^2+y^2)

theorem stripDen_pos {w a y : ℝ} (ha : |a|<w) :
    0<stripDen w a y := by
  have h := abs_lt.mp ha
  unfold stripDen
  have hm : 0<w-a := by linarith
  have hp : 0<w+a := by linarith
  exact mul_pos (by positivity : 0<(w-a)^2+y^2)
    (by positivity : 0<(w+a)^2+y^2)

theorem stripKernel_nonneg {w a y : ℝ} (ha : |a|<w) :
    0≤stripKernel w a y := by
  have h := abs_lt.mp ha
  unfold stripKernel
  exact add_nonneg (div_nonneg (by linarith) (by positivity))
    (div_nonneg (by linarith) (by positivity))

theorem stripKernel_critical (w y : ℝ) :
    stripKernel w 0 y=widthKernel w y := by
  unfold stripKernel widthKernel
  ring

theorem stripKernel_even (w a y : ℝ) :
    stripKernel w (-a) y=stripKernel w a y := by
  unfold stripKernel
  ring

theorem stripKernel_defect {w a y : ℝ} (ha : |a|<w) :
    stripKernel w a y-widthKernel w y =
      2*w*a^2*(w^2-a^2-3*y^2)/((w^2+y^2)*stripDen w a y) := by
  have h := abs_lt.mp ha
  have hw : 0<w := (abs_nonneg a).trans_lt ha
  have hm : 0<w-a := by linarith
  have hp : 0<w+a := by linarith
  have h1 : 0<(w-a)^2+y^2 := by positivity
  have h2 : 0<(w+a)^2+y^2 := by positivity
  have h3 : 0<w^2+y^2 := by positivity
  unfold stripKernel widthKernel stripDen
  field_simp [h1.ne',h2.ne',h3.ne'] <;> ring

-- Exact sign cone; a nonzero horizontal displacement creates both
-- local excess and far deficit. This prohibits dropping the signed tail.
theorem stripKernel_excess_iff {w a y : ℝ} (ha : |a|<w) (hne : a≠0) :
    widthKernel w y<stripKernel w a y ↔ 3*y^2<w^2-a^2 := by
  have hw : 0<w := (abs_nonneg a).trans_lt ha
  have hd : 0<(w^2+y^2)*stripDen w a y := mul_pos (by positivity) (stripDen_pos ha)
  have hfac : 0<2*w*a^2 := by positivity
  rw [← sub_pos,stripKernel_defect ha,lt_div_iff₀ hd,zero_mul]
  rw [mul_pos_iff_of_pos_left hfac]
  constructor <;> intro h <;> linarith

theorem stripKernel_deficit_iff {w a y : ℝ} (ha : |a|<w) (hne : a≠0) :
    stripKernel w a y<widthKernel w y ↔ w^2-a^2<3*y^2 := by
  have hw : 0<w := (abs_nonneg a).trans_lt ha
  have hd : 0<(w^2+y^2)*stripDen w a y := mul_pos (by positivity) (stripDen_pos ha)
  have hfac : 0<2*w*a^2 := by positivity
  rw [← sub_neg,stripKernel_defect ha,div_lt_iff₀ hd,zero_mul]
  rw [mul_neg_iff_of_pos_left hfac]
  constructor <;> intro h <;> linarith

-- Dimensionless exact numerator/denominator comparisons. b=a²/w²,
-- z=y²/w². No root distribution or actual off-line zero assumed.
theorem stripRatio_lower_poly (b z : ℝ) (hb : 0≤b) (hb1 : b≤1) (hz : 0≤z) :
    0≤(1+z)*(1+z-b)-(1-b)*((1+z+b)^2-4*b) := by
  have h : 0≤(1-b)*(2-b)+(2*b-1)*z+z^2 := by
    by_cases h : b≤1/2
    · nlinarith [sq_nonneg (z-1/2),sq_nonneg b,mul_nonneg hb hz]
    · exact add_nonneg (add_nonneg (mul_nonneg (by linarith) (by linarith))
        (mul_nonneg (by linarith) hz)) (sq_nonneg z)
  calc
    0≤b*((1-b)*(2-b)+(2*b-1)*z+z^2) := mul_nonneg hb h
    _=_ := by ring

theorem stripRatio_upper_poly (b z : ℝ) (hb : 0≤b) (hb1 : b≤1) (hz : 0≤z) :
    0≤((1+z+b)^2-4*b)-(1-b)*(1+z)*(1+z-b) := by
  calc
    0≤b*z*(5-b+z) := mul_nonneg (mul_nonneg hb hz) (by linarith)
    _=_ := by ring

-- Coarse lower kernel for each actual zero, sufficient for a
-- GRH-free local multiplicity count. Both half-widths stay positive.
theorem stripKernel_uniform_lower {w a y : ℝ} (hw : 1/2<w) (ha : |a|≤1/2) :
    2*(w-1/2)/((w+1/2)^2+y^2)≤stripKernel w a y := by
  have h := abs_le.mp ha
  have hm : 0<w-a := by linarith
  have hp : 0<w+a := by linarith
  have hM : 0<w+1/2 := by linarith
  have hD : 0<(w+1/2)^2+y^2 := by positivity
  have h1 : (w-a)^2+y^2≤(w+1/2)^2+y^2 := by
    nlinarith [mul_nonneg (show 0≤a+1/2 by linarith)
      (show 0≤2*w+1/2-a by linarith)]
  have h2 : (w+a)^2+y^2≤(w+1/2)^2+y^2 := by
    nlinarith [mul_nonneg (show 0≤1/2-a by linarith)
      (show 0≤2*w+1/2+a by linarith)]
  have H1 : (w-1/2)/((w+1/2)^2+y^2)≤(w-a)/((w-a)^2+y^2) :=
    (div_le_div_of_nonneg_right (by linarith : w-1/2≤w-a) hD.le).trans
      (div_le_div_of_nonneg_left hm.le (by positivity) h1)
  have H2 : (w-1/2)/((w+1/2)^2+y^2)≤(w+a)/((w+a)^2+y^2) :=
    (div_le_div_of_nonneg_right (by linarith : w-1/2≤w+a) hD.le).trans
      (div_le_div_of_nonneg_left hp.le (by positivity) h2)
  unfold stripKernel
  rw [show 2*(w-1/2)/((w+1/2)^2+y^2)=
    (w-1/2)/((w+1/2)^2+y^2)+(w-1/2)/((w+1/2)^2+y^2) by ring]
  exact add_le_add H1 H2

theorem stripKernel_reciprocal_pair (r : ℂ) (w t : ℝ) :
    (1/(right w t-r)-1/(left w t-r)).re =
      stripKernel w (r.re-1/2) (r.im-t) := by
  have hr : (right w t-r).re=w-(r.re-1/2) := by
    simp [right]
    ring
  have hl : (left w t-r).re= -(w+(r.re-1/2)) := by
    simp [left]
    ring
  have hri : (right w t-r).im=t-r.im := by simp [right]
  have hli : (left w t-r).im=t-r.im := by simp [left]
  have hnr : Complex.normSq (right w t-r)=(w-(r.re-1/2))^2+(r.im-t)^2 := by
    rw [Complex.normSq_apply,hr,hri]
    ring
  have hnl : Complex.normSq (left w t-r)=(w+(r.re-1/2))^2+(r.im-t)^2 := by
    rw [Complex.normSq_apply,hl,hli]
    ring
  rw [Complex.sub_re,one_div,one_div,Complex.inv_re,Complex.inv_re,hr,hl,hnr,hnl]
  simp [stripKernel]



-- Actual negative tail: decay is quartic, not the quadratic decay of
-- either original positive Poisson mass. Keep the horizontal a².
theorem stripDefect_far_bounds {w a y : ℝ} (hw : 0<w)
    (ha : |a|<w) (hy : w≤|y|) :
    0≤widthKernel w y-stripKernel w a y ∧
      widthKernel w y-stripKernel w a y≤6*w*a^2/y^4 := by
  have hy0 : 0<|y| := hw.trans_le hy
  have hy2 : 0<y^2 := by
    have hn : y≠0 := by intro h; simp [h] at hy0
    positivity
  have hwy : w^2≤y^2 := by
    have hh := mul_nonneg (sub_nonneg.mpr hy) (show 0≤|y|+w by positivity)
    rw [show (|y|-w)*(|y|+w)=y^2-w^2 by rw [← sq_abs y]; ring] at hh
    linarith
  have hd : 0<(w^2+y^2)*stripDen w a y :=
    mul_pos (by positivity) (stripDen_pos ha)
  have hnum : 0≤2*w*a^2*(3*y^2+a^2-w^2) := by
    exact mul_nonneg (by positivity) (by nlinarith)
  have hnum' : 2*w*a^2*(3*y^2+a^2-w^2)≤6*w*a^2*y^2 := by
    have ha2 : a^2≤w^2 := by
      have h := mul_nonneg (sub_nonneg.mpr ha.le) (show 0≤w+|a| by positivity)
      rw [show (w-|a|)*(w+|a|)=w^2-a^2 by rw [← sq_abs a]; ring] at h
      linarith
    calc
      _ ≤ 2*w*a^2*(3*y^2) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  have hdlo : y^6≤(w^2+y^2)*stripDen w a y := by
    unfold stripDen
    have h1 : y^2≤(w-a)^2+y^2 := by nlinarith
    have h2 : y^2≤(w+a)^2+y^2 := by nlinarith
    have h3 : y^2≤w^2+y^2 := by nlinarith
    have H := mul_le_mul h3 (mul_le_mul h1 h2 hy2.le (by positivity))
      (by positivity) (by positivity)
    nlinarith only [H,show y^6=y^2*(y^2*y^2) by ring]
  have he : widthKernel w y-stripKernel w a y =
      2*w*a^2*(3*y^2+a^2-w^2)/((w^2+y^2)*stripDen w a y) := by
    rw [← neg_sub,stripKernel_defect ha]
    ring
  rw [he]
  refine ⟨div_nonneg hnum hd.le,?_⟩
  calc
    _ ≤ (6*w*a^2*y^2)/((w^2+y^2)*stripDen w a y) :=
      div_le_div_of_nonneg_right hnum' hd.le
    _ ≤ (6*w*a^2*y^2)/y^6 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hdlo
    _ = _ := by field_simp [ne_of_gt hy2] <;> ring

-- Stronger than the old separate half-width minimum: retain the sum
-- of the two numerators, exactly 2R, before bounding denominators.
theorem stripKernel_far_majorant {R a y : ℝ} (hR : 1≤R)
    (ha : |a|≤1/2) (hy : R≤|y|) :
    R/(2*y^2)≤stripKernel R a y := by
  have h := abs_le.mp ha
  have hy0 : 0<|y| := by linarith
  have hy2 : 0<y^2 := by
    have hn : y≠0 := by intro h'; simp [h'] at hy0
    positivity
  have hm : 0<R-a := by linarith
  have hp : 0<R+a := by linarith
  have h1 : 0≤2*|y|-(R-a) := by linarith
  have h2 : 0≤2*|y|-(R+a) := by linarith
  have h3 : (R-a)^2+y^2≤4*y^2 := by
    have H := mul_nonneg (show 0≤(3/2:ℝ)*|y|-(R-a) by linarith)
      (show 0≤(3/2:ℝ)*|y|+(R-a) by positivity)
    rw [show ((3/2:ℝ)*|y|-(R-a))*((3/2:ℝ)*|y|+(R-a))=
      (9/4:ℝ)*y^2-(R-a)^2 by rw [← sq_abs y]; ring] at H
    linarith
  have h4 : (R+a)^2+y^2≤4*y^2 := by
    have H := mul_nonneg (show 0≤(3/2:ℝ)*|y|-(R+a) by linarith)
      (show 0≤(3/2:ℝ)*|y|+(R+a) by positivity)
    rw [show ((3/2:ℝ)*|y|-(R+a))*((3/2:ℝ)*|y|+(R+a))=
      (9/4:ℝ)*y^2-(R+a)^2 by rw [← sq_abs y]; ring] at H
    linarith
  unfold stripKernel
  calc
    _ = (R-a)/(4*y^2)+(R+a)/(4*y^2) := by ring
    _ ≤ _ := add_le_add
      (div_le_div_of_nonneg_left hm.le (by positivity) h3)
      (div_le_div_of_nonneg_left hp.le (by positivity) h4)

theorem stripDefect_far_absorb {w R a y : ℝ} (hw : 1≤w)
    (hR : w≤R) (ha : |a|≤1/2) (hy : R≤|y|) :
    0≤widthKernel w y-stripKernel w a y ∧
      widthKernel w y-stripKernel w a y≤
        (3*w/R^3)*stripKernel R a y := by
  have hw0 : 0<w := by linarith
  have hR0 : 0<R := by linarith
  have hy0 : 0<|y| := by linarith
  have hy2 : 0<y^2 := by
    have hn : y≠0 := by intro h; simp [h] at hy0
    positivity
  have ha2 : a^2≤1/4 := by
    have h := mul_nonneg (sub_nonneg.mpr ha) (show 0≤1/2+|a| by positivity)
    rw [show (1/2-|a|)*(1/2+|a|)=1/4-a^2 by rw [← sq_abs a]; ring] at h
    linarith
  have hRy : R^2≤y^2 := by
    have h := mul_nonneg (sub_nonneg.mpr hy) (show 0≤|y|+R by positivity)
    rw [show (|y|-R)*(|y|+R)=y^2-R^2 by rw [← sq_abs y]; ring] at h
    linarith
  have hb := stripDefect_far_bounds hw0 (show |a|<w by linarith) (hR.trans hy)
  refine ⟨hb.1,hb.2.trans ?_⟩
  calc
    _ ≤ (3*w/2)/y^4 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left ha2 hw0.le]
    _ ≤ (3*w/2)/(R^2*y^2) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      nlinarith [mul_le_mul_of_nonneg_right hRy hy2.le]
    _ = (3*w/R^3)*(R/(2*y^2)) := by field_simp [hR0.ne',ne_of_gt hy2] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (stripKernel_far_majorant (by linarith) ha hy) (by positivity)



-- Local quantitative coercivity. This is stronger than the earlier
-- 1/(4w³) reference constant; the exact shared product matters.
theorem stripDefect_near_lower {w a y : ℝ} (hw : 0<w)
    (ha : |a|≤w/2) (hy : |y|≤w/4) :
    a^2/(2*w^3)≤stripKernel w a y-widthKernel w y := by
  have ha2 : a^2≤w^2/4 := by
    have h := mul_nonneg (sub_nonneg.mpr ha) (show 0≤w/2+|a| by positivity)
    rw [show (w/2-|a|)*(w/2+|a|)=w^2/4-a^2 by rw [← sq_abs a]; ring] at h
    linarith
  have hy2 : y^2≤w^2/16 := by
    have h := mul_nonneg (sub_nonneg.mpr hy) (show 0≤w/4+|y| by positivity)
    rw [show (w/4-|y|)*(w/4+|y|)=w^2/16-y^2 by rw [← sq_abs y]; ring] at h
    linarith
  have ha' : |a|<w := by linarith
  have hD : 0<(w^2+y^2)*stripDen w a y :=
    mul_pos (by positivity) (stripDen_pos ha')
  have hd : stripDen w a y≤(w^2+y^2)^2 := by
    have h := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a)
      (show a^2+2*y^2-2*w^2≤0 by linarith)
    unfold stripDen
    nlinarith only [h]
  have hD' : (w^2+y^2)*stripDen w a y≤2*w^6 := by
    have h1 : w^2+y^2≤(17/16:ℝ)*w^2 := by linarith
    have h2 := mul_le_mul_of_nonneg_left hd (show 0≤w^2+y^2 by positivity)
    have h3 : (w^2+y^2)^3≤((17/16:ℝ)*w^2)^3 :=
      pow_le_pow_left₀ (by positivity) h1 3
    have h4 : ((17/16:ℝ)*w^2)^3≤2*w^6 := by
      nlinarith only [show 0≤w^6 by positivity]
    nlinarith only [h2,h3,h4]
  have hn : w^3*a^2≤2*w*a^2*(w^2-a^2-3*y^2) := by
    have h := mul_le_mul_of_nonneg_left
      (show w^2/2≤w^2-a^2-3*y^2 by linarith)
      (show 0≤2*w*a^2 by positivity)
    nlinarith only [h]
  rw [stripKernel_defect ha']
  calc
    _ = (w^3*a^2)/(2*w^6) := by field_simp [hw.ne'] <;> ring
    _ ≤ (w^3*a^2)/((w^2+y^2)*stripDen w a y) :=
      div_le_div_of_nonneg_left (by positivity) hD hD'
    _ ≤ _ := div_le_div_of_nonneg_right hn hD.le

-- The projected-ordinate kernel is summable without GRH too.
-- Preserve both numerator widths, then use their common denominator cap.
theorem stripKernel_projected_le_three {w a y : ℝ} (hw : 1≤w)
    (ha : |a|≤1/2) :
    widthKernel w y≤3*stripKernel w a y := by
  have h := abs_le.mp ha
  have hm : 0<w-a := by linarith
  have hp : 0<w+a := by linarith
  have hB : 0<3*(w^2+y^2) := by positivity
  have hd₁ : (w-a)^2+y^2≤3*(w^2+y^2) := by
    have H := mul_nonneg (show 0≤(3/2:ℝ)*w-(w-a) by linarith)
      (show 0≤(3/2:ℝ)*w+(w-a) by linarith)
    nlinarith [sq_nonneg y]
  have hd₂ : (w+a)^2+y^2≤3*(w^2+y^2) := by
    have H := mul_nonneg (show 0≤(3/2:ℝ)*w-(w+a) by linarith)
      (show 0≤(3/2:ℝ)*w+(w+a) by linarith)
    nlinarith [sq_nonneg y]
  have h₁ : (w-a)/(3*(w^2+y^2))≤(w-a)/((w-a)^2+y^2) :=
    div_le_div_of_nonneg_left hm.le (by positivity) hd₁
  have h₂ : (w+a)/(3*(w^2+y^2))≤(w+a)/((w+a)^2+y^2) :=
    div_le_div_of_nonneg_left hp.le (by positivity) hd₂
  unfold stripKernel widthKernel
  have he : 2*w/(w^2+y^2)=
    3*((w-a)/(3*(w^2+y^2))+(w+a)/(3*(w^2+y^2))) := by ring
  rw [he]
  linarith

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : 1<q) (hp : χ.IsPrimitive)

def shiftedTerm (w t : ℝ) (r : Carrier χ hq hp) : ℝ :=
  (zeroMultL χ r:ℝ)*widthKernel w ((r:ℂ).im-t)

def shiftedMass (w t : ℝ) : ℝ :=
  ∑' r : Carrier χ hq hp, shiftedTerm χ hq hp w t r

theorem shiftedTerm_nonneg {w : ℝ} (hw : 0≤w) (t : ℝ)
    (r : Carrier χ hq hp) : 0≤shiftedTerm χ hq hp w t r :=
  mul_nonneg (Nat.cast_nonneg _) (widthKernel_nonneg hw)

theorem shiftedTerm_summable
    (hGRH : ∀ r, IsNontrivialZeroL χ r → r.re=1/2)
    {w : ℝ} (hw : 0<w) (t : ℝ) :
    Summable (shiftedTerm χ hq hp w t) := by
  have hs := (primitive_canonical_summable χ hq hp (right w t)).sub
    (primitive_canonical_summable χ hq hp (left w t))
  apply Complex.summable_ofReal.mp
  apply hs.congr
  intro r
  rw [← mul_sub,canonical_difference]
  change (zeroMultL χ r:ℂ)*((right w t-(r:ℂ))⁻¹-
    (left w t-(r:ℂ))⁻¹) = ((shiftedTerm χ hq hp w t r:ℝ):ℂ)
  rw [← one_div,← one_div,shifted_kernel r hw t (hGRH r r.2)]
  simp [shiftedTerm]

-- Wider domain than the old unshifted lemma: any w>1/2 keeps both
-- completed-function endpoints outside the critical strip.
theorem shiftedMass_eq_completed
    (hGRH : ∀ r, IsNontrivialZeroL χ r → r.re=1/2)
    {w : ℝ} (hw : 1/2<w) (t : ℝ) :
    shiftedMass χ hq hp w t =
      (logDeriv (completedLSym χ) (right w t)).re+
      (logDeriv (completedLSym χ⁻¹) (right w (-t))).re := by
  have hs : completedLSym χ (right w t) ≠ 0 :=
    completed_ne_of_re_outside χ hq hp (Or.inr (by simp [right]; linarith))
  have hv : completedLSym χ (left w t) ≠ 0 :=
    completed_ne_of_re_outside χ hq hp (Or.inl (by simp [left]; linarith))
  have ev : left w t=1-right w (-t) := by unfold left right; push_cast; ring
  have hf := completed_logDeriv_reflect_inv χ hq hp (right w (-t))
  rw [← ev] at hf
  have H := completed_paired_actual χ hq hp
    (completed_order_actual χ hq hp) hs hv
  rw [hf,sub_neg_eq_add] at H
  have he : (∑' r : Carrier χ hq hp,
    (zeroMultL χ r:ℂ)*(1/(right w t-(r:ℂ))-1/(left w t-(r:ℂ)))) =
      ((shiftedMass χ hq hp w t:ℝ):ℂ) := by
    unfold shiftedMass
    rw [Complex.ofReal_tsum]
    apply tsum_congr
    intro r
    rw [shifted_kernel r (by linarith) t (hGRH r r.2)]
    simp [shiftedTerm]
  rw [he] at H
  simpa using (congrArg Complex.re H).symm

theorem shiftedMass_zero (w : ℝ) :
    shiftedMass χ hq hp w 0=widthMass χ hq hp w := by
  unfold shiftedMass widthMass
  apply tsum_congr
  intro r
  simp [shiftedTerm,widthTerm]

theorem finite_shifted_le
    (hGRH : ∀ r, IsNontrivialZeroL χ r → r.re=1/2)
    {w : ℝ} (hw : 0<w) (t : ℝ) (S : Finset (Carrier χ hq hp)) :
    (∑ r ∈ S, shiftedTerm χ hq hp w t r) ≤ shiftedMass χ hq hp w t :=
  (shiftedTerm_summable χ hq hp hGRH hw t).sum_le_tsum S
    (fun r _ => shiftedTerm_nonneg χ hq hp hw.le t r)

-- Recover the original right-line series majorant with its ACTUAL value,
-- rather than the existential M in the existing FullLineChiProof theorem.
theorem logDeriv_le_mangoldt_norm (hχ1 : χ≠1) {c : ℝ} (hc : 1<c)
    (t : ℝ) :
    ‖logDeriv χ.LFunction ((c:ℂ)+(t:ℂ)*I)‖ ≤
      ∑' n : ℕ, ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n:ℂ)) (c:ℂ) n‖ := by
  have hre : ((c:ℂ)+(t:ℂ)*I).re=c := by simp
  have hs : LSeriesSummable (fun n => (ArithmeticFunction.vonMangoldt n:ℂ)) (c:ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using hc)
  have hns := summable_norm_iff.mpr hs
  have h1 : logDeriv χ.LFunction ((c:ℂ)+(t:ℂ)*I) =
      -LSeries (fun n => (χ n:ℂ)*(ArithmeticFunction.vonMangoldt n:ℂ))
        ((c:ℂ)+(t:ℂ)*I) := by
    rw [← neg_logDeriv_LFunction_eq hχ1 (hre ▸ hc)]
    ring
  have hle : ∀ n : ℕ,
      ‖LSeries.term (fun n => (χ n:ℂ)*(ArithmeticFunction.vonMangoldt n:ℂ))
        ((c:ℂ)+(t:ℂ)*I) n‖ ≤
      ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n:ℂ)) (c:ℂ) n‖ := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term_zero]
    · rw [LSeries.term_of_ne_zero hn,LSeries.term_of_ne_zero hn,norm_div,norm_div,
        norm_mul,Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),hre,Complex.ofReal_re]
      have hχb := DirichletCharacter.norm_le_one χ (n:ZMod q)
      apply div_le_div_of_nonneg_right _ (by positivity)
      calc
        _ ≤ 1*‖((ArithmeticFunction.vonMangoldt n:ℝ):ℂ)‖ :=
          mul_le_mul_of_nonneg_right hχb (norm_nonneg _)
        _ = _ := one_mul _
  have hsum := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hns
  rw [h1,norm_neg,LSeries]
  exact (norm_tsum_le_tsum_norm hsum).trans (Summable.tsum_le_tsum hle hsum hns)


open Dashi.GRHEPReflectedBudgetExact

-- Literal Mathlib term, shifted by one to omit the convention at n=0.
private theorem term_real_succ (f : ℕ → ℝ) (c : ℝ) (n : ℕ) :
    LSeries.term (fun k => (f k:ℂ)) (c:ℂ) (n+1) =
      ((f (n+1)*zetaWeight c n:ℝ):ℂ) := by
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n)]
  unfold zetaWeight
  push_cast
  rw [← Complex.ofReal_cpow (by positivity : (0:ℝ)≤((n+1:ℕ):ℝ))]
  push_cast
  ring

private theorem real_term_summable (f : ℕ → ℝ) (c : ℝ)
    (hf : LSeriesSummable (fun k => (f k:ℂ)) (c:ℂ)) :
    Summable (fun n => f (n+1)*zetaWeight c n) := by
  apply Complex.summable_ofReal.mp
  have hs : Summable (fun n => LSeries.term (fun k => (f k:ℂ)) (c:ℂ) (n+1)) :=
    (summable_nat_add_iff 1).2 hf
  exact hs.congr (term_real_succ f c)

private theorem real_series_eq (f : ℕ → ℝ) (c : ℝ)
    (hf : LSeriesSummable (fun k => (f k:ℂ)) (c:ℂ)) :
    LSeries (fun k => (f k:ℂ)) (c:ℂ) =
      ((∑' n, f (n+1)*zetaWeight c n : ℝ):ℂ) := by
  unfold LSeries
  have hs : Summable (LSeries.term (fun k => (f k:ℂ)) (c:ℂ)) := hf
  rw [hs.tsum_eq_zero_add,LSeries.term_zero,zero_add,Complex.ofReal_tsum]
  exact tsum_congr (term_real_succ f c)

private theorem log_sequence_cast :
    (fun n : ℕ => (Real.log (n:ℝ):ℂ)) = fun n => Complex.log (n:ℂ) := by
  funext n
  rw [Complex.ofReal_log (by positivity : (0:ℝ)≤(n:ℝ))]
  norm_cast

-- Actual Euler product identity already exists as Dirichlet convolution
-- in Mathlib. Do not differentiate a replacement zeta or construct a
-- second Mangoldt function.
theorem mangoldt_norm_sharp {c : ℝ} (hc : 1<c) :
    (∑' n : ℕ, ‖LSeries.term
      (fun n => (ArithmeticFunction.vonMangoldt n:ℂ)) (c:ℂ) n‖) ≤ 1/(c-1) := by
  let f : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n
  let g : ℕ → ℝ := fun _ => 1
  let l : ℕ → ℝ := fun n => Real.log (n:ℝ)
  have hm : LSeriesSummable (fun n => (f n:ℂ)) (c:ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using hc)
  have hz : LSeriesSummable (fun n => (g n:ℂ)) (c:ℂ) := by
    simpa [g] using (LSeriesSummable_one_iff (s:=(c:ℂ))).2 (by simpa using hc)
  have hconv : LSeries.convolution (fun n => (f n:ℂ)) (fun n => (g n:ℂ)) =
      fun n => (l n:ℂ) := by
    rw [show (fun n => (g n:ℂ)) = 1 by funext n; simp [g]]
    rw [show (fun n => (l n:ℂ)) = fun n => Complex.log (n:ℂ) from log_sequence_cast]
    exact ArithmeticFunction.convolution_vonMangoldt_const_one
  have hl := hm.convolution hz
  rw [hconv] at hl
  have hs : Summable (zetaWeight c) := by
    simpa [g] using real_term_summable g c hz
  have hls : Summable (fun j : ℕ => Real.log ((j+1:ℕ):ℝ)*zetaWeight c j) :=
    real_term_summable l c hl
  have hZ : 0 < ∑' n, zetaWeight c n := by
    have H := hs.sum_le_tsum ({0}:Finset ℕ) (fun n _ => zetaWeight_nonneg c n)
    have h0 : zetaWeight c 0 = 1 := by simp [zetaWeight]
    simp only [Finset.sum_singleton,h0] at H
    linarith
  have he := LSeries_convolution' hm hz
  rw [hconv,real_series_eq l c hl,real_series_eq f c hm,real_series_eq g c hz] at he
  have heR := congrArg Complex.re he
  simp only [← Complex.ofReal_mul,Complex.ofReal_re] at heR
  simp only [g,one_mul] at heR
  have hbound := zeta_log_tsum hc hs hls
  have hM : (∑' n : ℕ, ‖LSeries.term (fun k => (f k:ℂ)) (c:ℂ) n‖) =
      ∑' n, f (n+1)*zetaWeight c n := by
    have hsM := (summable_norm_iff.mpr hm)
    rw [hsM.tsum_eq_zero_add]
    simp only [LSeries.term_zero,norm_zero,zero_add]
    apply tsum_congr
    intro n
    rw [term_real_succ,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
    exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (zetaWeight_nonneg c n)
  change (∑' n : ℕ, ‖LSeries.term (fun k => (f k:ℂ)) (c:ℂ) n‖) ≤ _
  rw [hM]
  apply (le_div_iff₀ (by linarith : 0<c-1)).2
  have h1 := (le_div_iff₀ (by linarith : 0<c-1)).1 hbound
  have h2 : ((∑' n, f (n+1)*zetaWeight c n)*(c-1))*
      (∑' n, zetaWeight c n) ≤ 1*(∑' n, zetaWeight c n) := by
    change ((∑' n, f (n+1)*zetaWeight c n)*(c-1))*_ ≤ _
    rw [mul_assoc,mul_comm (c-1),← mul_assoc,← heR]
    simpa [l] using h1
  exact le_of_mul_le_mul_right h2 hZ

theorem logDeriv_sharp_right (hχ1 : χ≠1) {c : ℝ} (hc : 1<c) (t : ℝ) :
    ‖logDeriv χ.LFunction ((c:ℂ)+(t:ℂ)*I)‖ ≤ 1/(c-1) :=
  (logDeriv_le_mangoldt_norm χ hχ1 hc t).trans (mangoldt_norm_sharp hc)


open Filter Topology MeasureTheory
open scoped Interval

private theorem ofReal_deriv (t : ℝ) : HasDerivAt (fun u : ℝ => (u:ℂ)) (1:ℂ) t := by
  simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one] using
    (Complex.ofRealCLM.hasDerivAt (x:=t))

private theorem real_shift_ne {z : ℂ} (hz : 0<z.re) {t : ℝ} (ht : 0≤t) :
    (t:ℂ)+z ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  simp at hr
  linarith

-- The complex logarithm remains on its original right-half-plane
-- branch. The finite cell has length one and the actual derivative 1/z.
theorem digamma_cell_log {z : ℂ} (hz : 0<z.re) (j : ℕ) :
    ‖1/((j:ℂ)+z) -
      (Complex.log ((j:ℂ)+1+z)-Complex.log ((j:ℂ)+z))‖ ≤
      1/((j:ℝ)+z.re)-1/((j:ℝ)+1+z.re) := by
  let a : ℝ := j
  let f : ℝ → ℂ := fun t => 1/((t:ℂ)+z)
  let L : ℝ → ℂ := fun t => Complex.log ((t:ℂ)+z)
  have ha : 0≤a := by dsimp [a]; positivity
  have hab : a≤a+1 := by linarith
  have hi : IntervalIntegrable f volume a (a+1) := by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_const.div
      (Complex.continuous_ofReal.continuousOn.add continuousOn_const)
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    exact real_shift_ne hz (ha.trans ht.1)
  have hder : ∀ t ∈ Set.uIcc a (a+1), HasDerivAt L (f t) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have hsl : (t:ℂ)+z ∈ Complex.slitPlane := by
      apply Complex.mem_slitPlane_iff.mpr
      left
      simp
      linarith [ht.1]
    have h := (ofReal_deriv t).add_const z
    simpa [L,f] using h.clog_real hsl
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hi
  have hconst : IntervalIntegrable (fun _ : ℝ => f a) volume a (a+1) :=
    intervalIntegrable_const
  have hB : ‖∫ t in a..a+1, f a-f t‖ ≤
      (1/(a+z.re)-1/(a+1+z.re))*|a+1-a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [Set.uIoc_of_le hab] at ht
    exact reciprocal_cell_norm hz ha ht.1.le ht.2
  rw [intervalIntegral.integral_sub hconst hi,he,
    intervalIntegral.integral_const] at hB
  have hunit : a+1-a=1 := by ring
  rw [hunit,one_smul,abs_one,mul_one] at hB
  simpa [a,f,L,Nat.cast_succ,add_assoc] using hB

private theorem log_cells_telescope (z : ℂ) (N : ℕ) :
    (∑ j ∈ Finset.range N,
      (Complex.log ((j:ℂ)+1+z)-Complex.log ((j:ℂ)+z))) =
      Complex.log ((N:ℂ)+z)-Complex.log z := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ,ih,Nat.cast_succ]; ring

theorem digamma_prefix_discrepancy {z : ℂ} (hz : 0<z.re) (N : ℕ) :
    ‖(∑ j ∈ Finset.range N, 1/((j:ℂ)+z)) -
      (Complex.log ((N:ℂ)+z)-Complex.log z)‖ ≤
      1/z.re-1/((N:ℝ)+z.re) := by
  have H := reciprocal_cell_sum hz
    (fun j => 1/((j:ℂ)+z) -
      (Complex.log ((j:ℂ)+1+z)-Complex.log ((j:ℂ)+z)))
    N (digamma_cell_log hz)
  rw [Finset.sum_sub_distrib,log_cells_telescope] at H
  exact H

-- The actual PNT+ harmonic/Dirichlet series, not an assumed limit
-- supplied by a downstream receiver.
theorem digamma_actual_prefix_limit {z : ℂ} (hz : 0<z.re) :
    Tendsto (fun N : ℕ => (Real.log (N:ℝ):ℂ) -
      ∑ j ∈ Finset.range N, 1/((j:ℂ)+z))
      atTop (𝓝 (Complex.digamma z)) := by
  have hp : ∀ n : ℕ, z ≠ -(n:ℂ) := by
    intro n h
    have hr := congrArg Complex.re h
    simp at hr
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hs := (Complex.hasSum_digamma hp).tendsto_sum_nat
  have hhR := Real.tendsto_harmonic_sub_log.neg
  have hh := (Complex.continuous_ofReal.tendsto _).comp hhR
  have H := hs.add hh
  convert H using 1
  · funext N
    rw [Finset.sum_sub_distrib]
    simp only [one_div,Complex.sum_inv_natCast_add_one,Complex.ofReal_neg,
      Complex.ofReal_sub]
    push_cast
    ring
  · push_cast
    ring

private theorem log_shift_limit {z : ℂ} (hz : 0<z.re) :
    Tendsto (fun N : ℕ => Complex.log ((N:ℂ)+z)-(Real.log (N:ℝ):ℂ))
      atTop (𝓝 0) := by
  have hiR : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hi := (Complex.continuous_ofReal.tendsto 0).comp hiR
  have h1 : Tendsto (fun n : ℕ => (1:ℂ)+z*((n:ℝ)⁻¹:ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hi)
  have h2 := h1.clog (by simp : (1:ℂ) ∈ Complex.slitPlane)
  rw [Complex.log_one] at h2
  apply h2.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hnC : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have he : ((n:ℂ)+z) =
      (n:ℂ)*((1:ℂ)+z*((n:ℝ)⁻¹:ℝ)) := by
    push_cast
    field_simp [hnC] <;> ring
  have hne : (1:ℂ)+z*((n:ℝ)⁻¹:ℝ) ≠ 0 := by
    intro h
    rw [h,mul_zero] at he
    exact real_shift_ne hz hnR.le (by simpa using he)
  rw [he,← Complex.ofReal_natCast,Complex.log_ofReal_mul _ hnR _ hne]
  ring

theorem digamma_log_norm_sharp {z : ℂ} (hz : 0<z.re) :
    ‖Complex.digamma z-Complex.log z‖ ≤ 1/z.re := by
  have hlim := (digamma_actual_prefix_limit hz).add (log_shift_limit hz)
  have hlim' := (hlim.sub tendsto_const_nhds :
    Tendsto (fun N : ℕ => ((Real.log (N:ℝ):ℂ)-
      ∑ j ∈ Finset.range N, 1/((j:ℂ)+z))+
      (Complex.log ((N:ℂ)+z)-(Real.log (N:ℝ):ℂ))-Complex.log z)
      atTop (𝓝 ((Complex.digamma z+0)-Complex.log z)))
  simp only [add_zero] at hlim'
  apply le_of_tendsto hlim'.norm
  filter_upwards with N
  have H := digamma_prefix_discrepancy hz N
  rw [show ((Real.log (N:ℝ):ℂ)-∑ j ∈ Finset.range N, 1/((j:ℂ)+z))+
      (Complex.log ((N:ℂ)+z)-(Real.log (N:ℝ):ℂ))-Complex.log z =
      -((∑ j ∈ Finset.range N, 1/((j:ℂ)+z))-
      (Complex.log ((N:ℂ)+z)-Complex.log z)) by ring,norm_neg]
  exact H.trans (by have Hpos : 0≤1/((N:ℝ)+z.re) := by positivity
                    linarith)

-- The signed real specialization must NOT pay the complex error;
-- the low-height conductor slope depends on this sharper bound.
theorem digamma_real_re_sharp {a : ℝ} (ha : 0<a) :
    (Complex.digamma (a:ℂ)).re ≤ Real.log a := by
  have hlim := (digamma_actual_prefix_limit (z:=(a:ℂ)) (by simpa using ha)).add
    (log_shift_limit (z:=(a:ℂ)) (by simpa using ha))
  have hreal := (Complex.continuous_re.tendsto _).comp hlim
  simp only [add_zero] at hreal
  apply le_of_tendsto hreal
  filter_upwards with N
  have hstep : ∀ j : ℕ,
      Real.log ((j:ℝ)+1+a)-Real.log ((j:ℝ)+a) ≤ 1/((j:ℝ)+a) := by
    intro j
    have hj : 0<(j:ℝ)+a := by positivity
    have hk : 0<(j:ℝ)+1+a := by positivity
    have H := Real.log_le_sub_one_of_pos (div_pos hk hj)
    rw [Real.log_div hk.ne' hj.ne'] at H
    have he : ((j:ℝ)+1+a)/((j:ℝ)+a)-1=1/((j:ℝ)+a) := by
      field_simp [hj.ne'] <;> ring
    rwa [he] at H
  have htel : (∑ j ∈ Finset.range N,
      (Real.log ((j:ℝ)+1+a)-Real.log ((j:ℝ)+a))) =
      Real.log ((N:ℝ)+a)-Real.log a := by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ,ih,Nat.cast_succ]; ring
  have H := Finset.sum_le_sum (fun j (_ : j ∈ Finset.range N) => hstep j)
  rw [htel] at H
  have hlog : Complex.log ((N:ℂ)+(a:ℂ)) = (Real.log ((N:ℝ)+a):ℂ) := by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_add,← Complex.ofReal_log (by positivity)]
  have hsum : (∑ j ∈ Finset.range N, 1/((j:ℂ)+(a:ℂ))) =
      ((∑ j ∈ Finset.range N, 1/((j:ℝ)+a)):ℂ) := by push_cast; rfl
  rw [hlog,hsum]
  simp only [Complex.add_re,Complex.sub_re,Complex.ofReal_re]
  linarith


-- Actual finite derivative discrepancy, retaining the imaginary coordinate.
-- For x<=y the reciprocal chord costs at most the integrated reciprocal
-- derivative norm; no improper integral and no added first-cell charge.
private theorem reciprocal_arc_chord {z : ℂ} (hz : 0<z.re)
    (hb : 0<|z.im|) {x y : ℝ} (hx : 0≤x) (hxy : x≤y) :
    ‖1/((x:ℂ)+z)-1/((y:ℂ)+z)‖ ≤
      (Real.arctan ((y+z.re)/|z.im|)-
        Real.arctan ((x+z.re)/|z.im|))/|z.im| := by
  let f : ℝ → ℂ := fun t => ((t:ℂ)+z)⁻¹
  let g : ℝ → ℂ := fun t => -(((t:ℂ)+z)^2)⁻¹
  let A : ℝ → ℝ := fun t => Real.arctan ((t+z.re)/|z.im|)/|z.im|
  have hder : ∀ t ∈ Set.uIcc x y, HasDerivAt f (g t) t := by
    intro t ht
    rw [Set.uIcc_of_le hxy] at ht
    have hn := real_shift_ne hz (hx.trans ht.1)
    have hd := (hasDerivAt_id ((t:ℂ)+z)).inv hn
    have hshift : HasDerivAt (fun u : ℂ => u+z) (1:ℂ) (t:ℂ) :=
      (hasDerivAt_id (t:ℂ)).add_const z
    have h := (hd.comp (t:ℂ) hshift).comp_ofReal
    simpa [f,g,div_eq_mul_inv] using h
  have hg : IntervalIntegrable g volume x y := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.neg
    apply ContinuousOn.inv₀
      ((Complex.continuous_ofReal.continuousOn.add continuousOn_const).pow 2)
    intro t ht
    rw [Set.uIcc_of_le hxy] at ht
    exact pow_ne_zero _ (real_shift_ne hz (hx.trans ht.1))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hg
  have hnorm := intervalIntegral.norm_integral_le_integral_norm
    (f:=g) (μ:=volume) hxy
  have hgNorm : ∀ t : ℝ, ‖g t‖=1/((t+z.re)^2+|z.im|^2) := by
    intro t
    rw [show g t = -(((t:ℂ)+z)^2)⁻¹ by rfl,norm_neg,norm_inv,norm_pow,
      Complex.sq_norm,Complex.normSq_apply,sq_abs]
    simp [pow_two,one_div]
  have hA : ∀ t ∈ Set.uIcc x y,
      HasDerivAt A (1/((t+z.re)^2+|z.im|^2)) t := by
    intro t ht
    have hd := (((hasDerivAt_id t).add_const z.re).div_const |z.im|).arctan
    convert hd.div_const |z.im| using 1
    field_simp [hb.ne'] <;> ring
  have hi : IntervalIntegrable (fun t => 1/((t+z.re)^2+|z.im|^2)) volume x y := by
    simpa only [← hgNorm] using hg.norm
  have haFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hA hi
  rw [hFTC] at hnorm
  simp_rw [hgNorm] at hnorm
  rw [haFTC] at hnorm
  rw [norm_sub_rev] at hnorm
  simpa [f,A,one_div,sub_div] using hnorm

theorem digamma_cell_height {z : ℂ} (hz : 0<z.re)
    (hb : 0<|z.im|) (j : ℕ) :
    ‖1/((j:ℂ)+z) -
      (Complex.log ((j:ℂ)+1+z)-Complex.log ((j:ℂ)+z))‖ ≤
      (Real.arctan (((j:ℝ)+1+z.re)/|z.im|)-
        Real.arctan (((j:ℝ)+z.re)/|z.im|))/|z.im| := by
  let a : ℝ := j
  let f : ℝ → ℂ := fun t => 1/((t:ℂ)+z)
  let L : ℝ → ℂ := fun t => Complex.log ((t:ℂ)+z)
  have ha : 0≤a := by dsimp [a]; positivity
  have hab : a≤a+1 := by linarith
  have hi : IntervalIntegrable f volume a (a+1) := by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_const.div
      (Complex.continuous_ofReal.continuousOn.add continuousOn_const)
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    exact real_shift_ne hz (ha.trans ht.1)
  have hder : ∀ t ∈ Set.uIcc a (a+1), HasDerivAt L (f t) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have hsl : (t:ℂ)+z ∈ Complex.slitPlane := by
      apply Complex.mem_slitPlane_iff.mpr
      left
      simp
      linarith [ht.1]
    simpa [L,f] using ((ofReal_deriv t).add_const z).clog_real hsl
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hi
  have hconst : IntervalIntegrable (fun _ : ℝ => f a) volume a (a+1) :=
    intervalIntegrable_const
  let B := (Real.arctan ((a+1+z.re)/|z.im|)-
    Real.arctan ((a+z.re)/|z.im|))/|z.im|
  have hB : ‖∫ t in a..a+1, f a-f t‖ ≤ B*|a+1-a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [Set.uIoc_of_le hab] at ht
    refine (reciprocal_arc_chord hz hb ha ht.1.le).trans ?_
    unfold B
    apply div_le_div_of_nonneg_right _ hb.le
    apply sub_le_sub_right
    exact Real.strictMono_arctan.monotone
      (div_le_div_of_nonneg_right (by linarith [ht.2]) hb.le)
  rw [intervalIntegral.integral_sub hconst hi,he,
    intervalIntegral.integral_const] at hB
  have hunit : a+1-a=1 := by ring
  rw [hunit,one_smul,abs_one,mul_one] at hB
  simpa [a,f,L,B,Nat.cast_succ,add_assoc] using hB

theorem digamma_prefix_height {z : ℂ} (hz : 0<z.re)
    (hb : 0<|z.im|) (N : ℕ) :
    ‖(∑ j ∈ Finset.range N, 1/((j:ℂ)+z)) -
      (Complex.log ((N:ℂ)+z)-Complex.log z)‖ ≤
      (Real.arctan (((N:ℝ)+z.re)/|z.im|)-
        Real.arctan (z.re/|z.im|))/|z.im| := by
  let E := fun j : ℕ => 1/((j:ℂ)+z) -
      (Complex.log ((j:ℂ)+1+z)-Complex.log ((j:ℂ)+z))
  let A := fun j : ℕ => Real.arctan (((j:ℝ)+z.re)/|z.im|)/|z.im|
  have htel : (∑ j ∈ Finset.range N, (A (j+1)-A j))=A N-A 0 := by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ,ih]; ring
  have H : ‖∑ j ∈ Finset.range N,E j‖ ≤ A N-A 0 := by
    calc
      _ ≤ ∑ j ∈ Finset.range N, ‖E j‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range N, (A (j+1)-A j) := by
        apply Finset.sum_le_sum
        intro j hj
        simpa [E,A,Nat.cast_succ,sub_div] using digamma_cell_height hz hb j
      _ = _ := htel
  unfold E at H
  rw [Finset.sum_sub_distrib,log_cells_telescope] at H
  simpa [A,← sub_div] using H

theorem digamma_log_height_sharp {z : ℂ} (hz : 0<z.re)
    (hb : 0<|z.im|) :
    ‖Complex.digamma z-Complex.log z‖ ≤ Real.pi/(2*|z.im|) := by
  have hlim := (digamma_actual_prefix_limit hz).add (log_shift_limit hz)
  have hlim' := (hlim.sub tendsto_const_nhds :
    Tendsto (fun N : ℕ => ((Real.log (N:ℝ):ℂ)-
      ∑ j ∈ Finset.range N, 1/((j:ℂ)+z))+
      (Complex.log ((N:ℂ)+z)-(Real.log (N:ℝ):ℂ))-Complex.log z)
      atTop (𝓝 ((Complex.digamma z+0)-Complex.log z)))
  simp only [add_zero] at hlim'
  apply le_of_tendsto hlim'.norm
  filter_upwards with N
  have H := digamma_prefix_height hz hb N
  rw [show ((Real.log (N:ℝ):ℂ)-∑ j ∈ Finset.range N, 1/((j:ℂ)+z))+
      (Complex.log ((N:ℂ)+z)-(Real.log (N:ℝ):ℂ))-Complex.log z =
      -((∑ j ∈ Finset.range N, 1/((j:ℂ)+z))-
      (Complex.log ((N:ℂ)+z)-Complex.log z)) by ring,norm_neg]
  refine H.trans ?_
  rw [show Real.pi/(2*|z.im|)=(Real.pi/2)/|z.im| by ring]
  apply div_le_div_of_nonneg_right _ hb.le
  have h1 := Real.arctan_lt_pi_div_two (((N:ℝ)+z.re)/|z.im|)
  have h2 : 0≤Real.arctan (z.re/|z.im|) := by
    exact Real.arctan_nonneg.mpr (div_nonneg hz.le hb.le)
  linarith


-- Consume the original zeta23 arch derivative and nonvanishing at
-- the actual right-line argument. No separate supplied arch bound.
private theorem completed_right_re (hQ : 1<q) (hn : χ≠1)
    {w : ℝ} (hw : 1/2<w) (t : ℝ) :
    (logDeriv (completedLSym χ) (right w t)).re ≤
      1/(w-1/2)+(Real.log (q:ℝ)-Real.log Real.pi)/2+
      (Complex.digamma ((right w t+(parity χ:ℂ))/2)).re/2 := by
  have hs : 1<(right w t).re := by simp [right]; linarith
  have hL := DirichletCharacter.LFunction_ne_zero_of_one_le_re χ
    (Or.inl hn) hs.le
  have H := logDeriv_completedLSym_sub_L hQ hn
    (show 0<(right w t).re by linarith) hL
  rw [logDeriv_archChi q (parity χ) (show 0<(right w t).re by linarith)] at H
  have Hr := congrArg Complex.re H
  simp only [Complex.sub_re,Complex.add_re,Complex.div_ofNat_re,
    Complex.ofReal_re,Complex.neg_re,Complex.mul_re,Complex.one_re,
    Complex.one_im,Complex.div_ofNat_im,zero_div,zero_mul,sub_zero] at Hr
  have hb := logDeriv_sharp_right χ hn (c:=1/2+w) (by linarith) t
  have hnorm := (Complex.re_le_norm (logDeriv χ.LFunction (right w t))).trans
    (by simpa [right,show (1/2+w:ℝ)-1=w-1/2 by ring] using hb)
  linarith

private theorem arch_arg_re (w t : ℝ) :
    ((right w t+(parity χ:ℂ))/2).re = (1/2+w+(parity χ:ℝ))/2 := by
  simp [right]
  ring

private theorem arch_arg_im (w t : ℝ) :
    ((right w t+(parity χ:ℂ))/2).im = t/2 := by
  simp [right]

private theorem arch_log_norm {w : ℝ} (hw : 1/2<w) (t : ℝ) :
    Real.log ‖(right w t+(parity χ:ℂ))/2‖ ≤
      (1/2)*Real.log ((w+1.5)^2+t^2)-Real.log 2 := by
  let z := (right w t+(parity χ:ℂ))/2
  have hp0 : 0≤(parity χ:ℝ) := Nat.cast_nonneg _
  have hp1 : (parity χ:ℝ)≤1 := by exact_mod_cast parity_le_one' χ
  have hz : 0<z.re := by dsimp [z]; rw [arch_arg_re]; linarith
  have hzr : 2*z.re≤w+1.5 := by dsimp [z]; rw [arch_arg_re]; linarith
  have hzi : 2*z.im=t := by dsimp [z]; rw [arch_arg_im]; ring
  have hN : 0<‖z‖ := hz.trans_le (Complex.re_le_norm z)
  have hsq : (2*‖z‖)^2≤(w+1.5)^2+t^2 := by
    have H := Complex.sq_norm z
    rw [Complex.normSq_apply] at H
    nlinarith [mul_nonneg (sub_nonneg.mpr hzr)
      (show 0≤w+1.5+2*z.re by linarith)]
  have hlog := Real.log_le_log (by positivity : 0<(2*‖z‖)^2) hsq
  rw [Real.log_pow,Real.log_mul (by norm_num : (2:ℝ)≠0) hN.ne'] at hlog
  linarith

private theorem arch_real_digamma {w : ℝ} (hw : 1/2<w) :
    (Complex.digamma ((right w 0+(parity χ:ℂ))/2)).re ≤
      Real.log (w+1.5)-Real.log 2 := by
  let a := (1/2+w+(parity χ:ℝ))/2
  have ha : 0<a := by
    have hpar : 0≤(parity χ:ℝ) := Nat.cast_nonneg _
    dsimp [a]
    linarith
  have ha1 : a≤(w+1.5)/2 := by
    have h := parity_le_one' χ
    have h' : (parity χ:ℝ)≤1 := by exact_mod_cast h
    dsimp [a]
    linarith
  have he : (right w 0+(parity χ:ℂ))/2=(a:ℂ) := by
    apply Complex.ext <;> simp [right,a] <;> ring
  rw [he]
  have H := (digamma_real_re_sharp ha).trans (Real.log_le_log ha ha1)
  rwa [Real.log_div (by linarith : w+1.5≠0) (by norm_num : (2:ℝ)≠0)] at H

private theorem arch_digamma_re {w : ℝ} (hw : 1/2<w) (t : ℝ) :
    (Complex.digamma ((right w t+(parity χ:ℂ))/2)).re ≤
      (1/2)*Real.log ((w+1.5)^2+t^2)-Real.log 2+2/(w+1/2) := by
  let z := (right w t+(parity χ:ℂ))/2
  have hpar : 0≤(parity χ:ℝ) := Nat.cast_nonneg _
  have hz : 0<z.re := by dsimp [z]; rw [arch_arg_re]; linarith
  have hlow : (w+1/2)/2≤z.re := by dsimp [z]; rw [arch_arg_re]; linarith
  have h := (Complex.re_le_norm (Complex.digamma z-Complex.log z)).trans
    (digamma_log_norm_sharp hz)
  have herr := one_div_le_one_div_of_le (by linarith : 0<(w+1/2)/2) hlow
  rw [show 1/((w+1/2)/2)=2/(w+1/2) by ring] at herr
  rw [Complex.sub_re,Complex.log_re] at h
  have H := arch_log_norm χ hw t
  dsimp [z] at h herr
  linarith

private theorem arch_digamma_height_re {w : ℝ} (hw : 1/2<w)
    {t : ℝ} (ht : 0<|t|) :
    (Complex.digamma ((right w t+(parity χ:ℂ))/2)).re ≤
      (1/2)*Real.log ((w+1.5)^2+t^2)-Real.log 2+Real.pi/|t| := by
  let z := (right w t+(parity χ:ℂ))/2
  have hpar : 0≤(parity χ:ℝ) := Nat.cast_nonneg _
  have hz : 0<z.re := by dsimp [z]; rw [arch_arg_re]; linarith
  have hb : |z.im|=|t|/2 := by
    dsimp [z]
    rw [arch_arg_im,abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  have h := (Complex.re_le_norm (Complex.digamma z-Complex.log z)).trans
    (digamma_log_height_sharp hz (by rw [hb]; positivity))
  rw [Complex.sub_re,Complex.log_re,hb,
    show 2*(|t|/2)=|t| by ring] at h
  have H := arch_log_norm χ hw t
  dsimp [z] at h
  linarith

-- Actual original closed-divisor mass; no supplied cap hypothesis.
theorem shiftedMass_cap
    (hGRH : ∀ r, IsNontrivialZeroL χ r → r.re=1/2)
    {w : ℝ} (hw : 1/2<w) (t : ℝ) :
    shiftedMass χ hq hp w t ≤
      Real.log (q:ℝ)-Real.log (2*Real.pi)+
      (1/2)*Real.log ((w+1.5)^2+t^2)+2/(w-1/2)+2/(w+1/2) := by
  have hn := ne_one_of_primitive hq hp
  have hi : χ⁻¹≠1 := by simpa using hn
  rw [shiftedMass_eq_completed χ hq hp hGRH hw t]
  have H1 := completed_right_re χ hq hn hw t
  have H2 := completed_right_re χ⁻¹ hq hi hw (-t)
  have H3 := arch_digamma_re χ hw t
  have H4 := arch_digamma_re χ⁻¹ hw (-t)
  rw [neg_sq] at H4
  rw [Real.log_mul (by norm_num : (2:ℝ)≠0) Real.pi_ne_zero]
  linarith

theorem widthMass_cap
    (hGRH : ∀ r, IsNontrivialZeroL χ r → r.re=1/2)
    {w : ℝ} (hw : 1/2<w) :
    widthMass χ hq hp w ≤
      Real.log (q:ℝ)-Real.log (2*Real.pi)+Real.log (w+1.5)+2/(w-1/2) := by
  have hn := ne_one_of_primitive hq hp
  have hi : χ⁻¹≠1 := by simpa using hn
  rw [← shiftedMass_zero χ hq hp w,shiftedMass_eq_completed χ hq hp hGRH hw 0,neg_zero]
  have H1 := completed_right_re χ hq hn hw 0
  have H2 := completed_right_re χ⁻¹ hq hi hw 0
  have H3 := arch_real_digamma χ hw
  have H4 := arch_real_digamma χ⁻¹ hw
  rw [Real.log_mul (by norm_num : (2:ℝ)≠0) Real.pi_ne_zero]
  linarith

theorem shiftedMass_height_cap
    (hGRH : ∀ r, IsNontrivialZeroL χ r → r.re=1/2)
    {w : ℝ} (hw : 1/2<w) {t : ℝ} (ht : 0<|t|) :
    shiftedMass χ hq hp w t ≤
      Real.log (q:ℝ)-Real.log (2*Real.pi)+
      (1/2)*Real.log ((w+1.5)^2+t^2)+2/(w-1/2)+Real.pi/|t| := by
  have hn := ne_one_of_primitive hq hp
  have hi : χ⁻¹≠1 := by simpa using hn
  rw [shiftedMass_eq_completed χ hq hp hGRH hw t]
  have H1 := completed_right_re χ hq hn hw t
  have H2 := completed_right_re χ⁻¹ hq hi hw (-t)
  have H3 := arch_digamma_height_re χ hw ht
  have H4 := arch_digamma_height_re χ⁻¹ hw (show 0<|-t| by simpa using ht)
  rw [neg_sq,abs_neg] at H4
  rw [Real.log_mul (by norm_num : (2:ℝ)≠0) Real.pi_ne_zero]
  linarith


-- Monotone right Riemann sum, retaining the first cell explicitly.
-- This uses the same arctan primitive as digamma_cell_height.
theorem reciprocal_square_prefix (B : ℝ) (hB : 0<B) (N : ℕ) :
    (∑ j∈Finset.range N, 1/(((j:ℝ)+1/2)^2+B^2))≤
      1/B^2+Real.pi/(2*B) := by
  let f : ℝ → ℝ := fun t => 1/((t+1/2)^2+B^2)
  let A : ℝ → ℝ := fun t => Real.arctan ((t+1/2)/B)/B
  have hcont : Continuous f := continuous_const.div (by fun_prop) (fun t => by positivity)
  have hcell (j : ℕ) : f ((j:ℝ)+1)≤A ((j:ℝ)+1)-A j := by
    have hder (t : ℝ) (ht : t∈Set.uIcc (j:ℝ) ((j:ℝ)+1)) :
        HasDerivAt A (f t) t := by
      have hd := (((hasDerivAt_id t).add_const (1/2:ℝ)).div_const B).arctan.div_const B
      convert hd using 1
      dsimp [f]
      field_simp [hB.ne'] <;> ring
    have hi := hcont.intervalIntegrable (μ:=volume) (j:ℝ) ((j:ℝ)+1)
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hi
    have hm := intervalIntegral.integral_mono_on (μ:=volume)
      (show (j:ℝ)≤(j:ℝ)+1 by linarith)
      (intervalIntegrable_const (c:=f ((j:ℝ)+1))) hi (fun t ht => by
        dsimp [f]
        have ht0 : 0≤t+1/2 := by linarith [ht.1,Nat.cast_nonneg (α:=ℝ) j]
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith [mul_nonneg (show 0≤(j:ℝ)+1-t by linarith [ht.2])
          (show 0≤(j:ℝ)+1+t+1 by linarith)])
    rw [intervalIntegral.integral_const,hFTC] at hm
    simpa using hm
  have hprefix (n : ℕ) : (∑ j∈Finset.range n,f ((j:ℝ)+1))≤A n-A 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,Nat.cast_succ]
      linarith [hcell n]
  cases N with
  | zero => simp; positivity
  | succ n =>
    rw [Finset.sum_range_succ']
    change (∑ j∈Finset.range n,f ((j+1:ℕ):ℝ))+f 0≤_
    simp only [Nat.cast_add,Nat.cast_one]
    have h0 : f 0≤1/B^2 := by
      dsimp [f]; exact one_div_le_one_div_of_le (by positivity) (by positivity)
    have hA : A n-A 0≤Real.pi/(2*B) := by
      dsimp [A]
      have h1 := Real.arctan_lt_pi_div_two (((n:ℝ)+1/2)/B)
      have h2 := Real.arctan_nonneg.mpr (show 0≤(0+1/2)/B by positivity)
      rw [show Real.pi/(2*B)=(Real.pi/2)/B by ring,← sub_div]
      exact div_le_div_of_nonneg_right (by linarith) hB.le
    linarith [hprefix n]

-- Actual Gamma difference, not separate absolute digamma norms.
theorem digamma_same_height_difference {u v : ℂ}
    (hu : -1/2≤u.re) (hv : -1/2≤v.re) (hiv : u.im=v.im)
    (hB : 0<|u.im|) (hD : ‖u-v‖≤3/2) :
    ‖(Complex.digamma u-Complex.digamma v)/2‖≤
      3/(2*|u.im|^2)+3*Real.pi/(8*|u.im|) := by
  let B := |u.im|
  have hu1 : 0<(u+1).re := by simp; linarith
  have hv1 : 0<(v+1).re := by simp; linarith
  have hun (n : ℕ) : u≠-(n:ℂ) := by
    intro he
    have H := congrArg Complex.im he
    simp at H
    rw [H,abs_zero] at hB
    exact (lt_irrefl _ hB)
  have hvn (n : ℕ) : v≠-(n:ℂ) := by
    intro he
    have H := congrArg Complex.im he
    simp at H
    rw [hiv,H,abs_zero] at hB
    exact (lt_irrefl _ hB)
  have hterm (j : ℕ) :
      ‖1/((j:ℂ)+(v+1))-1/((j:ℂ)+(u+1))‖≤
        (3/2:ℝ)*(1/(((j:ℝ)+1/2)^2+B^2)) := by
    let U := (j:ℂ)+(u+1)
    let V := (j:ℂ)+(v+1)
    have hU : Real.sqrt (((j:ℝ)+1/2)^2+B^2)≤‖U‖ := by
      apply (Real.sqrt_le_iff).2
      refine ⟨norm_nonneg _,?_⟩
      rw [Complex.sq_norm,Complex.normSq_apply]
      dsimp [U,B]
      simp only [Complex.add_re,Complex.add_im,Complex.natCast_re,Complex.natCast_im,
        Complex.one_re,Complex.one_im,zero_add,add_zero,sq_abs]
      nlinarith [mul_nonneg (show 0≤u.re+1/2 by linarith)
        (show 0≤2*(j:ℝ)+u.re+3/2 by linarith [Nat.cast_nonneg (α:=ℝ) j])]
    have hV : Real.sqrt (((j:ℝ)+1/2)^2+B^2)≤‖V‖ := by
      apply (Real.sqrt_le_iff).2
      refine ⟨norm_nonneg _,?_⟩
      rw [Complex.sq_norm,Complex.normSq_apply]
      dsimp [V,B]
      simp only [Complex.add_re,Complex.add_im,Complex.natCast_re,Complex.natCast_im,
        Complex.one_re,Complex.one_im,zero_add,add_zero,sq_abs,hiv]
      nlinarith [mul_nonneg (show 0≤v.re+1/2 by linarith)
        (show 0≤2*(j:ℝ)+v.re+3/2 by linarith [Nat.cast_nonneg (α:=ℝ) j])]
    have hpos : 0<Real.sqrt (((j:ℝ)+1/2)^2+B^2) := Real.sqrt_pos.2 (by positivity)
    have hUn : U≠0 := norm_pos_iff.mp (hpos.trans_le hU)
    have hVn : V≠0 := norm_pos_iff.mp (hpos.trans_le hV)
    have he : 1/V-1/U=(u-v)/(V*U) := by
      field_simp [hUn,hVn]; dsimp [U,V]; ring
    change ‖1/V-1/U‖≤_
    rw [he,norm_div,norm_mul]
    have hm := mul_le_mul hV hU (Real.sqrt_nonneg _) (norm_nonneg V)
    rw [← pow_two,Real.sq_sqrt (by positivity)] at hm
    calc
      _ ≤ (3/2:ℝ)/(‖V‖*‖U‖) := div_le_div_of_nonneg_right hD (by positivity)
      _ ≤ (3/2:ℝ)/(((j:ℝ)+1/2)^2+B^2) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hm
      _ = _ := by ring
  have hlim := (digamma_actual_prefix_limit hu1).sub (digamma_actual_prefix_limit hv1)
  have hlim' : Tendsto (fun N : ℕ => ∑ j∈Finset.range N,
      (1/((j:ℂ)+(v+1))-1/((j:ℂ)+(u+1)))) atTop
      (𝓝 (Complex.digamma (u+1)-Complex.digamma (v+1))) := by
    convert hlim using 1
    funext N
    rw [Finset.sum_sub_distrib]
    ring
  have hshift : ‖Complex.digamma (u+1)-Complex.digamma (v+1)‖≤
      (3/2:ℝ)*(1/B^2+Real.pi/(2*B)) := by
    apply le_of_tendsto hlim'.norm
    filter_upwards with N
    calc
      _ ≤ ∑ j∈Finset.range N, ‖1/((j:ℂ)+(v+1))-1/((j:ℂ)+(u+1))‖ := norm_sum_le _ _
      _ ≤ ∑ j∈Finset.range N,(3/2:ℝ)*(1/(((j:ℝ)+1/2)^2+B^2)) :=
        Finset.sum_le_sum (fun j _ => hterm j)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (reciprocal_square_prefix B hB N) (by norm_num)
  have hU : B≤‖u‖ := Complex.abs_im_le_norm _
  have hV : B≤‖v‖ := by simpa [B,hiv] using Complex.abs_im_le_norm v
  have hrec : ‖v⁻¹-u⁻¹‖≤(3/2:ℝ)/B^2 := by
    have he : v⁻¹-u⁻¹=(u-v)/(v*u) := by
      have hu0 : u≠0 := by simpa using hun 0
      have hv0 : v≠0 := by simpa using hvn 0
      field_simp [hu0,hv0] <;> ring
    rw [he,norm_div,norm_mul]
    have hm := mul_le_mul hV hU hB.le (norm_nonneg v)
    rw [← pow_two] at hm
    exact (div_le_div_of_nonneg_right hD (by positivity)).trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) hm)
  have he : Complex.digamma u-Complex.digamma v =
      (Complex.digamma (u+1)-Complex.digamma (v+1))+(v⁻¹-u⁻¹) := by
    rw [Complex.digamma_apply_add_one u hun,Complex.digamma_apply_add_one v hvn]
    ring
  rw [norm_div,Complex.norm_two,he]
  have H := norm_add_le (Complex.digamma (u+1)-Complex.digamma (v+1)) (v⁻¹-u⁻¹)
  change ‖_+_‖/2≤3/(2*B^2)+3*Real.pi/(8*B)
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).2
  linarith only [H,hshift,hrec,show (3/2:ℝ)*(1/B^2+Real.pi/(2*B))+
    (3/2)/B^2= (3/(2*B^2)+3*Real.pi/(8*B))*2 by ring]

#print axioms reciprocal_square_prefix
#print axioms digamma_same_height_difference



-- Unconditional real projection of the original absolutely summable
-- completed divisor difference. Retain the same source multiplicities.
def actualStripTerm (w t : ℝ) (r : Carrier χ hq hp) : ℝ :=
  (zeroMultL χ r:ℝ)*stripKernel w ((r:ℂ).re-1/2) ((r:ℂ).im-t)

def actualStripMass (w t : ℝ) : ℝ :=
  ∑' r : Carrier χ hq hp, actualStripTerm χ hq hp w t r

theorem actualStripTerm_nonneg {w : ℝ} (hw : 1/2<w) (t : ℝ)
    (r : Carrier χ hq hp) : 0≤actualStripTerm χ hq hp w t r := by
  have ha : |(r:ℂ).re-1/2|<w := abs_lt.mpr
    ⟨by linarith [r.2.2.1],by linarith [r.2.2.2]⟩
  exact mul_nonneg (Nat.cast_nonneg _) (stripKernel_nonneg ha)

theorem actualStripTerm_summable (w t : ℝ) :
    Summable (actualStripTerm χ hq hp w t) := by
  have hs := (primitive_canonical_summable χ hq hp (right w t)).sub
    (primitive_canonical_summable χ hq hp (left w t))
  have hr := Complex.reCLM.summable hs
  apply hr.congr
  intro r
  change (((zeroMultL χ r:ℂ)*canonicalKernel (right w t) r)-
    (zeroMultL χ r:ℂ)*canonicalKernel (left w t) r).re = _
  rw [← mul_sub,canonical_difference]
  simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]
  rw [← one_div,← one_div,stripKernel_reciprocal_pair]
  rfl

theorem actualStripMass_eq_completed {w : ℝ} (hw : 1/2<w) (t : ℝ) :
    actualStripMass χ hq hp w t =
      (logDeriv (completedLSym χ) (right w t)).re+
      (logDeriv (completedLSym χ⁻¹) (right w (-t))).re := by
  have hs : completedLSym χ (right w t) ≠ 0 :=
    completed_ne_of_re_outside χ hq hp (Or.inr (by simp [right]; linarith))
  have hv : completedLSym χ (left w t) ≠ 0 :=
    completed_ne_of_re_outside χ hq hp (Or.inl (by simp [left]; linarith))
  have ev : left w t=1-right w (-t) := by unfold left right; push_cast; ring
  have hf := completed_logDeriv_reflect_inv χ hq hp (right w (-t))
  rw [← ev] at hf
  have H := completed_paired_actual χ hq hp
    (completed_order_actual χ hq hp) hs hv
  rw [hf,sub_neg_eq_add] at H
  have hsum : Summable (fun r : Carrier χ hq hp =>
      (zeroMultL χ r:ℂ)*(1/(right w t-(r:ℂ))-1/(left w t-(r:ℂ)))) := by
    apply ((primitive_canonical_summable χ hq hp (right w t)).sub
      (primitive_canonical_summable χ hq hp (left w t))).congr
    intro r
    rw [← mul_sub,canonical_difference,← one_div,← one_div]
  have Hre := congrArg Complex.re H
  rw [Complex.add_re,Complex.re_tsum hsum] at Hre
  rw [Hre]
  unfold actualStripMass
  apply tsum_congr
  intro r
  simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]
  rw [stripKernel_reciprocal_pair]
  rfl

theorem actualStripMass_on_line
    (hGRH : ∀ r, IsNontrivialZeroL χ r → r.re=1/2) (w t : ℝ) :
    actualStripMass χ hq hp w t=shiftedMass χ hq hp w t := by
  unfold actualStripMass shiftedMass
  apply tsum_congr
  intro r
  simp [actualStripTerm,shiftedTerm,hGRH r r.2,stripKernel_critical]

theorem actualStripMass_cap {w : ℝ} (hw : 1/2<w) (t : ℝ) :
    actualStripMass χ hq hp w t ≤
      Real.log (q:ℝ)-Real.log (2*Real.pi)+
      (1/2)*Real.log ((w+1.5)^2+t^2)+2/(w-1/2)+2/(w+1/2) := by
  have hn := ne_one_of_primitive hq hp
  have hi : χ⁻¹≠1 := by simpa using hn
  rw [actualStripMass_eq_completed χ hq hp hw t]
  have H1 := completed_right_re χ hq hn hw t
  have H2 := completed_right_re χ⁻¹ hq hi hw (-t)
  have H3 := arch_digamma_re χ hw t
  have H4 := arch_digamma_re χ⁻¹ hw (-t)
  rw [neg_sq] at H4
  rw [Real.log_mul (by norm_num : (2:ℝ)≠0) Real.pi_ne_zero]
  linarith

-- Local multiplicity is bounded on the same actual finite source
-- without assuming GRH. This is a count estimate, not a zero-line proof.
theorem finite_actualStrip_count {w B : ℝ} (hw : 1/2<w) (hB : 0≤B)
    (t : ℝ) (S : Finset (Carrier χ hq hp))
    (hS : ∀ r ∈ S, |(r:ℂ).im-t|≤B) :
    (2*(w-1/2)/((w+1/2)^2+B^2))*
      (∑ r ∈ S,(zeroMultL χ r:ℝ)) ≤ actualStripMass χ hq hp w t := by
  rw [Finset.mul_sum]
  apply le_trans (Finset.sum_le_sum (fun r hr => ?_))
    ((actualStripTerm_summable χ hq hp w t).sum_le_tsum S
      (fun r _ => actualStripTerm_nonneg χ hq hp hw t r))
  have ha : |(r:ℂ).re-1/2|≤1/2 := abs_le.mpr
    ⟨by linarith [r.2.2.1],by linarith [r.2.2.2]⟩
  have hy := hS r hr
  have hy2 : ((r:ℂ).im-t)^2≤B^2 := by
    have hh := abs_le.mp hy
    nlinarith [mul_nonneg (show 0≤B-((r:ℂ).im-t) by linarith)
      (show 0≤B+((r:ℂ).im-t) by linarith)]
  have hbound : 2*(w-1/2)/((w+1/2)^2+B^2) ≤
      stripKernel w ((r:ℂ).re-1/2) ((r:ℂ).im-t) :=
    (div_le_div_of_nonneg_left (by linarith : 0≤2*(w-1/2))
      (by positivity) (by linarith : (w+1/2)^2+((r:ℂ).im-t)^2≤(w+1/2)^2+B^2)).trans
      (stripKernel_uniform_lower hw ha)
  unfold actualStripTerm
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg _)

theorem finite_actualStrip_le_cap {w : ℝ} (hw : 1/2<w) (t : ℝ)
    (S : Finset (Carrier χ hq hp)) :
    (∑ r ∈ S, actualStripTerm χ hq hp w t r) ≤
      Real.log (q:ℝ)-Real.log (2*Real.pi)+
      (1/2)*Real.log ((w+1.5)^2+t^2)+2/(w-1/2)+2/(w+1/2) :=
  ((actualStripTerm_summable χ hq hp w t).sum_le_tsum S
    (fun r _ => actualStripTerm_nonneg χ hq hp hw t r)).trans
      (actualStripMass_cap χ hq hp hw t)

#print axioms stripDen_pos
#print axioms stripKernel_nonneg
#print axioms stripKernel_critical
#print axioms stripKernel_even
#print axioms stripKernel_defect
#print axioms stripKernel_excess_iff
#print axioms stripKernel_deficit_iff
#print axioms stripRatio_lower_poly
#print axioms stripRatio_upper_poly
#print axioms stripKernel_uniform_lower
#print axioms stripKernel_reciprocal_pair
#print axioms actualStripTerm_nonneg
#print axioms actualStripTerm_summable
#print axioms actualStripMass_eq_completed
#print axioms actualStripMass_on_line
#print axioms actualStripMass_cap
#print axioms finite_actualStrip_count
#print axioms finite_actualStrip_le_cap



-- On the same actual source, the far negative residual is absolutely
-- summable and paid by a WIDE positive mass. No independent zero census,
-- no GRH hypothesis and no estimate on the middle signed band assumed.
def actualFarDeficit (w R t : ℝ) (r : Carrier χ hq hp) : ℝ :=
  if R≤|(r:ℂ).im-t| then
    shiftedTerm χ hq hp w t r-actualStripTerm χ hq hp w t r
  else 0

theorem actualFarDeficit_bounds {w R : ℝ} (hw : 1≤w) (hR : w≤R)
    (t : ℝ) (r : Carrier χ hq hp) :
    0≤actualFarDeficit χ hq hp w R t r ∧
      actualFarDeficit χ hq hp w R t r≤
        (3*w/R^3)*actualStripTerm χ hq hp R t r := by
  classical
  unfold actualFarDeficit
  split_ifs with hr
  · have ha : |(r:ℂ).re-1/2|≤1/2 := abs_le.mpr
      ⟨by linarith [r.2.2.1],by linarith [r.2.2.2]⟩
    have h := stripDefect_far_absorb hw hR ha hr
    unfold shiftedTerm actualStripTerm
    rw [← mul_sub]
    refine ⟨mul_nonneg (Nat.cast_nonneg _) h.1,?_⟩
    calc
      _ ≤ (zeroMultL χ r:ℝ)*((3*w/R^3)*stripKernel R ((r:ℂ).re-1/2) ((r:ℂ).im-t)) :=
        mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg _)
      _ = _ := by ring
  · exact ⟨le_rfl,mul_nonneg (by positivity)
      (actualStripTerm_nonneg χ hq hp (by linarith) t r)⟩

theorem actualFarDeficit_summable {w R : ℝ} (hw : 1≤w) (hR : w≤R) (t : ℝ) :
    Summable (actualFarDeficit χ hq hp w R t) :=
  Summable.of_nonneg_of_le
    (fun r => (actualFarDeficit_bounds χ hq hp hw hR t r).1)
    (fun r => (actualFarDeficit_bounds χ hq hp hw hR t r).2)
    ((actualStripTerm_summable χ hq hp R t).mul_left (3*w/R^3))

theorem actualFarDeficit_cap {w R : ℝ} (hw : 1≤w) (hR : w≤R) (t : ℝ) :
    (∑' r : Carrier χ hq hp, actualFarDeficit χ hq hp w R t r) ≤
      (3*w/R^3)*(Real.log (q:ℝ)-Real.log (2*Real.pi)+
        (1/2)*Real.log ((R+1.5)^2+t^2)+2/(R-1/2)+2/(R+1/2)) := by
  calc
    _ ≤ ∑' r : Carrier χ hq hp, (3*w/R^3)*actualStripTerm χ hq hp R t r :=
      Summable.tsum_le_tsum
        (fun r => (actualFarDeficit_bounds χ hq hp hw hR t r).2)
        (actualFarDeficit_summable χ hq hp hw hR t)
        ((actualStripTerm_summable χ hq hp R t).mul_left (3*w/R^3))
    _ = (3*w/R^3)*actualStripMass χ hq hp R t := by
      unfold actualStripMass
      rw [tsum_mul_left]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (actualStripMass_cap χ hq hp (by linarith) t) (by positivity)

#print axioms stripDefect_far_bounds
#print axioms stripKernel_far_majorant
#print axioms stripDefect_far_absorb
#print axioms actualFarDeficit_bounds
#print axioms actualFarDeficit_summable
#print axioms actualFarDeficit_cap



theorem shiftedTerm_summable_strip {w : ℝ} (hw : 1≤w) (t : ℝ) :
    Summable (shiftedTerm χ hq hp w t) := by
  apply Summable.of_nonneg_of_le
    (fun r => shiftedTerm_nonneg χ hq hp (by linarith) t r)
    _ ((actualStripTerm_summable χ hq hp w t).mul_left 3)
  intro r
  have ha : |(r:ℂ).re-1/2|≤1/2 := abs_le.mpr
    ⟨by linarith [r.2.2.1],by linarith [r.2.2.2]⟩
  unfold shiftedTerm actualStripTerm
  calc
    _ ≤ (zeroMultL χ r:ℝ)*(3*stripKernel w ((r:ℂ).re-1/2) ((r:ℂ).im-t)) :=
      mul_le_mul_of_nonneg_left (stripKernel_projected_le_three hw ha) (Nat.cast_nonneg _)
    _ = _ := by ring

-- Literal signed residual on the actual same source.
def actualStripDefect (w t : ℝ) (r : Carrier χ hq hp) : ℝ :=
  actualStripTerm χ hq hp w t r-shiftedTerm χ hq hp w t r

theorem actualStripDefect_summable {w : ℝ} (hw : 1≤w) (t : ℝ) :
    Summable (actualStripDefect χ hq hp w t) :=
  (actualStripTerm_summable χ hq hp w t).sub (shiftedTerm_summable_strip χ hq hp hw t)

theorem actualStripDefect_sum {w : ℝ} (hw : 1≤w) (t : ℝ) :
    (∑' r : Carrier χ hq hp, actualStripDefect χ hq hp w t r)=
      actualStripMass χ hq hp w t-shiftedMass χ hq hp w t := by
  unfold actualStripDefect actualStripMass shiftedMass
  exact (actualStripTerm_summable χ hq hp w t).tsum_sub
    (shiftedTerm_summable_strip χ hq hp hw t)

theorem actualStripDefect_near_lower {w : ℝ} (hw : 1≤w) (t : ℝ)
    (r : Carrier χ hq hp) (hr : |(r:ℂ).im-t|≤w/4) :
    (zeroMultL χ r:ℝ)*((r:ℂ).re-1/2)^2/(2*w^3)≤
      actualStripDefect χ hq hp w t r := by
  have ha : |(r:ℂ).re-1/2|≤w/2 := abs_le.mpr
    ⟨by linarith [r.2.2.1],by linarith [r.2.2.2]⟩
  unfold actualStripDefect actualStripTerm shiftedTerm
  rw [← mul_sub]
  calc
    _ = (zeroMultL χ r:ℝ)*(((r:ℂ).re-1/2)^2/(2*w^3)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (stripDefect_near_lower (by linarith) ha hr) (Nat.cast_nonneg _)

#print axioms stripDefect_near_lower
#print axioms stripKernel_projected_le_three
#print axioms shiftedTerm_summable_strip
#print axioms actualStripDefect_summable
#print axioms actualStripDefect_sum
#print axioms actualStripDefect_near_lower

end Dashi.GRHEPShiftedWidthMassExact
