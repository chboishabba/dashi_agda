import GRHEPVariableWidthMassExact
import Zeta23.ThmE.FullLineChiProof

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

end Dashi.GRHEPShiftedWidthMassExact
