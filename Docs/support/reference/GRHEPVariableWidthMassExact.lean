import GRHEPRealMassExact
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Johl Brown / DASHI. Real-axis variable-width specialization of the
original actual paired divisor identity. Same original completed L actor
and analytic multiplicity, no BMOR count or new analytic axiom.
PNT+, zeta23, Mathlib and original EP/BMOR attribution retained.
Source-written, unelaborated. -/
noncomputable section
namespace Dashi.GRHEPVariableWidthMassExact
open Complex Set MeasureTheory Zeta23 Zeta23.ThmE Complex.Hadamard
open Dashi.GRHEPActualReflectionExact Dashi.GRHEPDivisorFiberExact
open Dashi.GRHEPCompletedOrderAssemblyExact Dashi.GRHEPCanonicalKernelExact
open Dashi.GRHEPRealMassExact

def widthKernel (w y : ℝ) : ℝ := 2*w/(w^2+y^2)

theorem widthKernel_nonneg {w y : ℝ} (hw : 0 ≤ w) :
    0 ≤ widthKernel w y := by
  unfold widthKernel
  positivity

-- Both endpoints of the actual Hadamard difference lie on real lines
-- equidistant from Re=1/2. The zero itself need not have a reflected
-- partner on the same character.
theorem width_kernel_eq (r : ℂ) {w : ℝ} (hw : 0 < w)
    (hr : r.re = 1/2) :
    1/(((1/2+w : ℝ):ℂ)-r)-1/(((1/2-w : ℝ):ℂ)-r) =
      ((widthKernel w r.im : ℝ):ℂ) := by
  let a : ℂ := ((1/2+w : ℝ):ℂ)-r
  let b : ℂ := ((1/2-w : ℝ):ℂ)-r
  let t : ℂ := ((-r.im : ℝ):ℂ)
  have ha : a = (w:ℂ)+t*I := by
    apply Complex.ext <;> simp [a,t,hr] <;> ring
  have hb : b = -(w:ℂ)+t*I := by
    apply Complex.ext <;> simp [b,t,hr] <;> ring
  have ha0 : a ≠ 0 := by
    intro H
    have H' := congrArg Complex.re (ha.symm.trans H)
    simp [t] at H'
    linarith
  have hb0 : b ≠ 0 := by
    intro H
    have H' := congrArg Complex.re (hb.symm.trans H)
    simp [t] at H'
    linarith
  have hprod : a*b = -((w^2+r.im^2:ℝ):ℂ) := by
    rw [ha,hb]
    calc
      _ = -(w:ℂ)^2+t^2*I^2 := by ring
      _ = _ := by rw [Complex.I_sq]; dsimp [t]; push_cast; ring
  have hdiff : b-a = -2*(w:ℂ) := by dsimp [a,b]; push_cast; ring
  change 1/a-1/b = _
  calc
    _ = (b-a)/(a*b) := by field_simp [ha0,hb0] <;> ring
    _ = _ := by rw [hdiff,hprod,neg_div_neg_eq]; unfold widthKernel; push_cast; ring

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : 1 < q) (hp : χ.IsPrimitive)

def widthTerm (w : ℝ) (r : Carrier χ hq hp) : ℝ :=
  (zeroMultL χ r : ℝ)*widthKernel w (r:ℂ).im

def widthMass (w : ℝ) : ℝ := ∑' r : Carrier χ hq hp, widthTerm χ hq hp w r

theorem widthTerm_summable
    (hGRH : ∀ r, IsNontrivialZeroL χ r → r.re = 1/2)
    {w : ℝ} (hw : 0 < w) :
    Summable (widthTerm χ hq hp w) := by
  let s : ℂ := ((1/2+w : ℝ):ℂ)
  let v : ℂ := ((1/2-w : ℝ):ℂ)
  have hs := (primitive_canonical_summable χ hq hp s).sub
    (primitive_canonical_summable χ hq hp v)
  apply Complex.summable_ofReal.mp
  apply hs.congr
  intro r
  rw [← mul_sub,canonical_difference]
  change (zeroMultL χ r : ℂ)*((s-(r:ℂ))⁻¹-(v-(r:ℂ))⁻¹) =
    ((widthTerm χ hq hp w r:ℝ):ℂ)
  rw [← one_div,← one_div,show 1/(s-(r:ℂ))-1/(v-(r:ℂ)) =
    ((widthKernel w (r:ℂ).im:ℝ):ℂ) from width_kernel_eq r hw (hGRH r r.2)]
  simp [widthTerm]

-- Actual completed pair, now at every width >=1. No new order premise:
-- use the existing completed_order_actual source.
theorem widthMass_eq_completed
    (hGRH : ∀ r, IsNontrivialZeroL χ r → r.re = 1/2)
    {w : ℝ} (hw : 1 ≤ w) :
    widthMass χ hq hp w =
      (logDeriv (completedLSym χ) ((1/2+w:ℝ):ℂ)).re +
      (logDeriv (completedLSym χ⁻¹) ((1/2+w:ℝ):ℂ)).re := by
  let s : ℂ := ((1/2+w:ℝ):ℂ)
  let v : ℂ := ((1/2-w:ℝ):ℂ)
  have hs : completedLSym χ s ≠ 0 :=
    completed_ne_of_re_outside χ hq hp (Or.inr (by simp [s]; linarith))
  have hv : completedLSym χ v ≠ 0 :=
    completed_ne_of_re_outside χ hq hp (Or.inl (by simp [v]; linarith))
  have ev : v = 1-s := by dsimp [v,s]; push_cast; ring
  have hf := completed_logDeriv_reflect_inv χ hq hp s
  rw [← ev] at hf
  have H := completed_paired_actual χ hq hp
    (completed_order_actual χ hq hp) hs hv
  rw [hf,sub_neg_eq_add] at H
  have he : (∑' r : Carrier χ hq hp,
    (zeroMultL χ r:ℂ)*(1/(s-(r:ℂ))-1/(v-(r:ℂ)))) =
      ((widthMass χ hq hp w:ℝ):ℂ) := by
    unfold widthMass
    rw [Complex.ofReal_tsum]
    apply tsum_congr
    intro r
    rw [show 1/(s-(r:ℂ))-1/(v-(r:ℂ)) =
      ((widthKernel w (r:ℂ).im:ℝ):ℂ) from
      width_kernel_eq r (by linarith) (hGRH r r.2)]
    simp [widthTerm]
  rw [he] at H
  have Hr := congrArg Complex.re H
  simpa [s] using Hr.symm

theorem finite_width_mass_le
    (hGRH : ∀ r, IsNontrivialZeroL χ r → r.re = 1/2)
    {w : ℝ} (hw : 0 < w) (S : Finset (Carrier χ hq hp)) :
    (∑ r ∈ S, widthTerm χ hq hp w r) ≤ widthMass χ hq hp w := by
  exact (widthTerm_summable χ hq hp hGRH hw).sum_le_tsum S
    (fun r _ => mul_nonneg (Nat.cast_nonneg _) (widthKernel_nonneg hw.le))

-- Exact endpoint correction: for |y|<=U, M_U charges at least 1/U.
theorem width_endpoint_ge {U y : ℝ} (hU : 0 < U) (hy : |y| ≤ U) :
    1/U ≤ widthKernel U y := by
  have hsq : y^2 ≤ U^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hy)
      (show 0 ≤ U+|y| by positivity),sq_abs y]
  unfold widthKernel
  apply (div_le_div_iff₀ hU (by positivity : 0 < U^2+y^2)).2
  nlinarith

-- The integral only needs finite sums of positive kernels. No exchange
-- of an unproved infinite integral and the zero divisor is needed.
theorem finite_width_integral_le_from
    (hGRH : ∀ r, IsNontrivialZeroL χ r → r.re = 1/2)
    {a B : ℝ} (ha : 0 < a) (hB : a ≤ B) (S : Finset (Carrier χ hq hp))
    {F : ℝ → ℝ}
    (hF : IntegrableOn F (Icc a B))
    (hcap : ∀ w ∈ Icc a B, widthMass χ hq hp w/w ≤ F w) :
    (∫ w in Icc a B, (∑ r ∈ S, widthTerm χ hq hp w r)/w) ≤
      ∫ w in Icc a B, F w := by
  have hc : ContinuousOn
      (fun w : ℝ => (∑ r ∈ S, widthTerm χ hq hp w r)/w)
      (Icc a B) := by
    apply ContinuousOn.div
    · apply continuousOn_finset_sum
      intro r hr
      unfold widthTerm widthKernel
      apply continuousOn_const.mul
      apply ContinuousOn.div (continuousOn_const.mul continuousOn_id)
        ((continuousOn_id.pow 2).add continuousOn_const)
      intro w hw
      exact ne_of_gt (by have hw0 := ha.trans_le hw.1; positivity)
    · exact continuousOn_id
    · intro w hw; linarith [ha,hw.1]
  apply setIntegral_mono_on (hc.integrableOn_compact isCompact_Icc) hF measurableSet_Icc
  intro w hw
  exact (div_le_div_of_nonneg_right
    (finite_width_mass_le χ hq hp hGRH (by linarith [ha,hw.1]) S)
    (by linarith [hw.1])).trans (hcap w hw)


theorem finite_width_integral_le
    (hGRH : ∀ r, IsNontrivialZeroL χ r → r.re = 1/2)
    {B : ℝ} (hB : 1 ≤ B) (S : Finset (Carrier χ hq hp))
    {F : ℝ → ℝ}
    (hF : IntegrableOn F (Icc (1:ℝ) B))
    (hcap : ∀ w ∈ Icc (1:ℝ) B, widthMass χ hq hp w/w ≤ F w) :
    (∫ w in Icc (1:ℝ) B, (∑ r ∈ S, widthTerm χ hq hp w r)/w) ≤
      ∫ w in Icc (1:ℝ) B, F w := by
  exact finite_width_integral_le_from χ hq hp hGRH (by norm_num : (0:ℝ)<1) hB S hF hcap

end Dashi.GRHEPVariableWidthMassExact
