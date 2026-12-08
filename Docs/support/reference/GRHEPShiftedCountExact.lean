import GRHEPShiftedWidthMassExact
import GRHEPFiniteCutoffKernelExact

/-! DASHI / Johl Brown. A positive shifted-resolvent count from the
actual completed divisor, using finite arctangent integrals. This is
the new BMOR-free high-height count route under GRH, not a substitute
zero enumeration. Source-written, unelaborated. -/
noncomputable section
namespace Dashi.GRHEPShiftedCountExact
open Complex Set MeasureTheory Zeta23 Zeta23.ThmE
open Dashi.GRHEPVariableWidthMassExact Dashi.GRHEPShiftedWidthMassExact
open Dashi.GRHEPRealMassExact Dashi.GRHEPBoundedHeightExact
open Dashi.GRHEPFiniteCutoffKernelExact

theorem shifted_continuous {w : ℝ} (hw : 0<w) (y : ℝ) :
    Continuous (fun t : ℝ => widthKernel w (y-t)) := by
  unfold widthKernel
  exact continuous_const.div
    (continuous_const.add ((continuous_const.sub continuous_id).pow 2))
    (fun t => ne_of_gt (by positivity))

theorem shifted_kernel_integral {w H : ℝ} (hw : 0<w) (hH : 0≤H)
    (y : ℝ) :
    (∫ t in Icc (-H) H, widthKernel w (y-t)) =
      2*(Real.arctan ((H+y)/w)+Real.arctan ((H-y)/w)) := by
  unfold widthKernel
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith : -H≤H)]
  simp only [div_eq_mul_inv]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left,
    integral_inv_sq_add_sq hw.ne']
  rw [show y- -H=H+y by ring,show (y-H)/w= -((H-y)/w) by ring,
    Real.arctan_neg]
  field_simp [hw.ne'] <;> ring

theorem window_kernel_lower {T d w y : ℝ} (hT : 0≤T) (hd : 0<d)
    (hw : 0<w) (hy : |y|≤T) :
    4*Real.arctan (d/w) ≤
      ∫ t in Icc (-(T+d)) (T+d), widthKernel w (y-t) := by
  rw [shifted_kernel_integral hw (by linarith)]
  have H := abs_le.mp hy
  have h1 : d/w≤(T+d+y)/w := div_le_div_of_nonneg_right (by linarith [H.1]) hw.le
  have h2 : d/w≤(T+d-y)/w := div_le_div_of_nonneg_right (by linarith [H.2]) hw.le
  have ha := Real.strictMono_arctan.monotone h1
  have hb := Real.strictMono_arctan.monotone h2
  linarith

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : 1<q) (hp : χ.IsPrimitive)

-- Exact closed carrier, including both endpoints, embedded into the
-- original subtype; multiplicity is the same zeroMultL.
def closedCarrier (U : ℝ) : Finset (Carrier χ hq hp) := by
  classical
  let S := closedHeightZeros (LZeros (LSeam_of hq hp)) U
  exact S.attach.map ⟨fun r => ⟨r.1,(mem_closedHeightZeros.mp r.2).1⟩,
    fun a b h => Subtype.ext (congrArg Subtype.val h)⟩

theorem mem_closedCarrier {U : ℝ} {r : Carrier χ hq hp} :
    r∈closedCarrier χ hq hp U ↔ |(r:ℂ).im|≤U := by
  classical
  unfold closedCarrier
  rw [Finset.mem_map]
  constructor
  · rintro ⟨a,_,ha⟩
    have H := (mem_closedHeightZeros.mp a.2).2
    simpa only [← ha] using H
  · intro hr
    exact ⟨⟨r.1,mem_closedHeightZeros.mpr ⟨r.2,hr⟩⟩,
      Finset.mem_attach _ _,Subtype.ext rfl⟩

theorem closedCarrier_count (U : ℝ) :
    (∑ r ∈ closedCarrier χ hq hp U, (zeroMultL χ r:ℝ)) =
      closedCount (LZeros (LSeam_of hq hp)) U := by
  classical
  unfold closedCarrier closedCount
  rw [Finset.sum_map]
  simp [Finset.sum_attach,LZeros]

-- Only finite window sums are integrated. The actual shiftedMass is
-- used pointwise by positivity, so no infinite integral interchange.
theorem finite_window_count_le
    (hGRH : ∀ r, IsNontrivialZeroL χ r → r.re=1/2)
    {T d w : ℝ} (hT : 0≤T) (hd : 0<d) (hw : 0<w)
    (S : Finset (Carrier χ hq hp))
    (hS : ∀ r∈S, |(r:ℂ).im|≤T)
    {F : ℝ→ℝ} (hF : IntegrableOn F (Icc (-(T+d)) (T+d)))
    (hcap : ∀ t∈Icc (-(T+d)) (T+d), shiftedMass χ hq hp w t≤F t) :
    (4*Real.arctan (d/w))*(∑ r∈S,(zeroMultL χ r:ℝ)) ≤
      ∫ t in Icc (-(T+d)) (T+d), F t := by
  classical
  let J := Icc (-(T+d)) (T+d)
  have hi : ∀ r∈S, IntegrableOn (fun t => shiftedTerm χ hq hp w t r) J := by
    intro r hr
    unfold shiftedTerm
    exact ((continuous_const.mul (shifted_continuous hw (r:ℂ).im)).continuousOn
      .integrableOn_compact isCompact_Icc)
  have hsum : IntegrableOn (fun t => ∑ r∈S, shiftedTerm χ hq hp w t r) J :=
    integrable_finset_sum S hi
  calc
    _ = ∑ r∈S, (zeroMultL χ r:ℝ)*(4*Real.arctan (d/w)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intros
      ring
    _ ≤ ∑ r∈S, ∫ t in J, shiftedTerm χ hq hp w t r := by
      apply Finset.sum_le_sum
      intro r hr
      unfold shiftedTerm
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (window_kernel_lower hT hd hw (hS r hr)) (Nat.cast_nonneg _)
    _ = ∫ t in J, ∑ r∈S, shiftedTerm χ hq hp w t r :=
      (integral_finset_sum S hi).symm
    _ ≤ _ := setIntegral_mono_on hsum hF measurableSet_Icc
      (fun t ht => (finite_shifted_le χ hq hp hGRH hw t S).trans (hcap t ht))

theorem actual_closed_count_le
    (hGRH : ∀ r, IsNontrivialZeroL χ r → r.re=1/2)
    {T d w : ℝ} (hT : 0≤T) (hd : 0<d) (hw : 0<w)
    {F : ℝ→ℝ} (hF : IntegrableOn F (Icc (-(T+d)) (T+d)))
    (hcap : ∀ t∈Icc (-(T+d)) (T+d), shiftedMass χ hq hp w t≤F t) :
    (4*Real.arctan (d/w))*closedCount (LZeros (LSeam_of hq hp)) T ≤
      ∫ t in Icc (-(T+d)) (T+d), F t := by
  rw [← closedCarrier_count χ hq hp T]
  exact finite_window_count_le χ hq hp hGRH hT hd hw
    (closedCarrier χ hq hp T) (fun r hr => (mem_closedCarrier χ hq hp).mp hr) hF hcap

-- The scalar count loss is O(T^(-1/3) log(qT)) after dividing by T.
-- This rational inequality is independent of the analytic cap.
theorem normalized_count_budget {R x p : ℝ} (hR : 0≤R)
    (hx : 0≤x) (hxe : x≤0.022) (hp : 3.14≤p) (hp' : p≤22/7) :
    ((1+x)*(R+6*x)+p/2*(x^2+1.5*x^3))/(p-2*x) ≤
      R/p+x*(0.54*R+2.1) := by
  have hden : 0<p-2*x := by linarith
  have hp0 : 0<p := by linarith
  have ha : (p+2)/(p*(p-2*x))≤0.54 := by
    apply (div_le_iff₀ (mul_pos hp0 hden)).2
    have H := mul_le_mul (show (3.14:ℝ)≤p from hp)
      (show (3.096:ℝ)≤p-2*x by linarith) (by norm_num) hp0.le
    nlinarith only [H,hp']
  have hb : (6*(1+x)+p/2*x*(1+1.5*x))/(p-2*x)≤2.1 := by
    apply (div_le_iff₀ hden).2
    have h1 := mul_le_mul hp' hxe hx (by norm_num : (0:ℝ)≤22/7)
    have h2 := mul_le_mul h1 (show 1+1.5*x≤1+1.5*0.022 by linarith)
      (by positivity) (by norm_num : (0:ℝ)≤(22/7)*0.022)
    nlinarith only [h2,hxe,hp]
  have he :
      ((1+x)*(R+6*x)+p/2*(x^2+1.5*x^3))/(p-2*x) =
        R/p+x*(R*((p+2)/(p*(p-2*x)))+
          (6*(1+x)+p/2*x*(1+1.5*x))/(p-2*x)) := by
    field_simp [hp0.ne',hden.ne'] <;> ring
  rw [he]
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left ha hR) hb) hx) _

end Dashi.GRHEPShiftedCountExact
