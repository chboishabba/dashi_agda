import GRHEPShiftedWidthMassExact
import GRHEPFiniteCutoffKernelExact
import Mathlib.Analysis.Convex.Deriv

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



-- Each off-line atom consists of two positive half-width kernels.
-- Use the exact original arctangent primitive for BOTH widths; no
-- pointwise GRH approximation and no infinite integral interchange.
theorem stripKernel_width_split (w a y : ℝ) :
    stripKernel w a y=(widthKernel (w-a) y+widthKernel (w+a) y)/2 := by
  unfold stripKernel widthKernel
  ring


-- Midpoint concavity of atan on nonnegative reals, from its actual
-- derivative. Invert the positive half-widths to obtain the exact
-- convexity inequality in width, with no w+1/2 loss.
theorem arctan_nonneg_concave : ConcaveOn ℝ (Ici 0) Real.arctan := by
  apply AntitoneOn.concaveOn_of_deriv (convex_Ici 0)
    Real.continuous_arctan.continuousOn
  · exact Real.differentiable_arctan.differentiableOn
  · rw [interior_Ici]
    intro x hx y hy hxy
    rw [(Real.hasDerivAt_arctan x).deriv,(Real.hasDerivAt_arctan y).deriv]
    have hx0 : 0≤x := (show 0<x from hx).le
    have hy0 : 0≤y := (show 0<y from hy).le
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (add_nonneg hx0 hy0)]

theorem arctan_half_width_midpoint {d w a : ℝ}
    (hd : 0<d) (ha : |a|<w) :
    2*Real.arctan (d/w)≤
      Real.arctan (d/(w-a))+Real.arctan (d/(w+a)) := by
  have h := abs_lt.mp ha
  have hw : 0<w := (abs_nonneg a).trans_lt ha
  have hm : 0<w-a := by linarith
  have hp : 0<w+a := by linarith
  have hc := arctan_nonneg_concave.2
    (show (w-a)/d∈Ici 0 from div_nonneg hm.le hd.le)
    (show (w+a)/d∈Ici 0 from div_nonneg hp.le hd.le)
    (show (0:ℝ)≤1/2 by norm_num) (show (0:ℝ)≤1/2 by norm_num)
    (show (1/2:ℝ)+1/2=1 by norm_num)
  simp only [smul_eq_mul] at hc
  rw [show (1/2:ℝ)*((w-a)/d)+(1/2)*((w+a)/d)=w/d by ring] at hc
  have h₁ := Real.arctan_inv_of_pos (div_pos hm hd)
  have h₂ := Real.arctan_inv_of_pos (div_pos hp hd)
  have h₃ := Real.arctan_inv_of_pos (div_pos hw hd)
  rw [inv_div] at h₁ h₂ h₃
  linarith

theorem strip_window_kernel_lower {T d w a y : ℝ}
    (hT : 0≤T) (hd : 0<d) (hw : 1/2<w) (ha : |a|≤1/2)
    (hy : |y|≤T) :
    4*Real.arctan (d/w) ≤
      ∫ t in Icc (-(T+d)) (T+d), stripKernel w a (y-t) := by
  have hh := abs_le.mp ha
  have hm : 0<w-a := by linarith
  have hp : 0<w+a := by linarith
  have hW : 0<w+1/2 := by linarith
  let J := Icc (-(T+d)) (T+d)
  have hi₁ : IntegrableOn (fun t => widthKernel (w-a) (y-t)) J :=
    (shifted_continuous hm y).continuousOn.integrableOn_compact isCompact_Icc
  have hi₂ : IntegrableOn (fun t => widthKernel (w+a) (y-t)) J :=
    (shifted_continuous hp y).continuousOn.integrableOn_compact isCompact_Icc
  have h₁ := window_kernel_lower hT hd hm hy
  have h₂ := window_kernel_lower hT hd hp hy
  have hj := arctan_half_width_midpoint hd (show |a|<w from ha.trans_lt hw)
  calc
    _ ≤ ((∫ t in J,widthKernel (w-a) (y-t))+
          (∫ t in J,widthKernel (w+a) (y-t)))/2 := by linarith
    _ = _ := by
      simp only [stripKernel_width_split]
      rw [integral_div,integral_add hi₁ hi₂]

theorem actual_strip_closed_count_le
    {T d w : ℝ} (hT : 0≤T) (hd : 0<d) (hw : 1/2<w)
    {F : ℝ→ℝ} (hF : IntegrableOn F (Icc (-(T+d)) (T+d)))
    (hcap : ∀ t∈Icc (-(T+d)) (T+d), actualStripMass χ hq hp w t≤F t) :
    (4*Real.arctan (d/w))*closedCount (LZeros (LSeam_of hq hp)) T ≤
      ∫ t in Icc (-(T+d)) (T+d), F t := by
  classical
  let S := closedCarrier χ hq hp T
  let J := Icc (-(T+d)) (T+d)
  have ha (r : Carrier χ hq hp) : |(r:ℂ).re-1/2|≤1/2 :=
    abs_le.mpr ⟨by linarith [r.2.2.1],by linarith [r.2.2.2]⟩
  have hi : ∀ r∈S, IntegrableOn (fun t => actualStripTerm χ hq hp w t r) J := by
    intro r hr
    have h := abs_le.mp (ha r)
    have hm : 0<w-((r:ℂ).re-1/2) := by linarith
    have hp' : 0<w+((r:ℂ).re-1/2) := by linarith
    unfold actualStripTerm
    simp only [stripKernel_width_split]
    exact (continuous_const.mul (((shifted_continuous hm (r:ℂ).im).add
      (shifted_continuous hp' (r:ℂ).im)).div_const 2)).continuousOn.integrableOn_compact isCompact_Icc
  have hsum : IntegrableOn (fun t => ∑ r∈S,actualStripTerm χ hq hp w t r) J :=
    integrable_finset_sum S hi
  rw [← closedCarrier_count χ hq hp T]
  change (4*Real.arctan (d/w))*(∑ r∈S,(zeroMultL χ r:ℝ))≤_
  calc
    _ = ∑ r∈S,(zeroMultL χ r:ℝ)*(4*Real.arctan (d/w)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intros
      ring
    _ ≤ ∑ r∈S, ∫ t in J, actualStripTerm χ hq hp w t r := by
      apply Finset.sum_le_sum
      intro r hr
      unfold actualStripTerm
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (strip_window_kernel_lower hT hd hw (ha r)
          ((mem_closedCarrier χ hq hp).mp hr)) (Nat.cast_nonneg _)
    _ = ∫ t in J, ∑ r∈S,actualStripTerm χ hq hp w t r :=
      (integral_finset_sum S hi).symm
    _ ≤ _ := setIntegral_mono_on hsum hF measurableSet_Icc (fun t ht =>
      ((actualStripTerm_summable χ hq hp w t).sum_le_tsum S
        (fun r _ => actualStripTerm_nonneg χ hq hp hw t r)).trans (hcap t ht))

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


-- Exact primitive for the actual shifted logarithmic majorant.
private def logPrimitive (C t : ℝ) :=
    t/2*Real.log (C^2+t^2)-t+C*Real.arctan (t/C)

private theorem logPrimitive_deriv {C : ℝ} (hC : 0<C) (t : ℝ) :
    HasDerivAt (logPrimitive C) ((1/2)*Real.log (C^2+t^2)) t := by
  have hpos : 0<C^2+t^2 := by positivity
  have hsq := (hasDerivAt_const t (C^2)).add ((hasDerivAt_id t).pow 2)
  have hl := hsq.log hpos.ne'
  have ht := (hasDerivAt_id t).div_const 2
  have ha := ((hasDerivAt_id t).div_const C).arctan.const_mul C
  have hd := ((ht.mul hl).sub (hasDerivAt_id t)).add ha
  convert hd using 1
  · rfl
  · field_simp [hC.ne',hpos.ne'] <;> ring

theorem shifted_log_integral {C H : ℝ} (hC : 0<C) (hH : 0≤H) :
    (∫ t in Icc (-H) H, (1/2)*Real.log (C^2+t^2)) =
      H*Real.log (C^2+H^2)-2*H+2*C*Real.arctan (H/C) := by
  have hcont : Continuous (fun t : ℝ => (1/2)*Real.log (C^2+t^2)) := by
    apply continuous_const.mul
    exact (continuous_const.add (continuous_id.pow 2)).log
      (fun t => ne_of_gt (by positivity))
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -H≤H),
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => logPrimitive_deriv hC t) (hcont.intervalIntegrable _ _)]
  unfold logPrimitive
  rw [neg_sq,neg_div,Real.arctan_neg]
  ring

-- The positive arctangent identity pays the exact endpoint.  Do not
-- discard the finite -H term or add an O(log H) surplus.
theorem shifted_log_integral_upper {C H : ℝ} (hC : 0<C) (hCH : C≤H) :
    (∫ t in Icc (-H) H, (1/2)*Real.log (C^2+t^2)) ≤
      2*(H*Real.log H-H+Real.pi*C/2) := by
  have hH : 0<H := hC.trans_le hCH
  rw [shifted_log_integral hC hH.le]
  let v := C/H
  have hv : 0<v := div_pos hC hH
  have hv1 : v≤1 := (div_le_iff₀ hH).2 (by simpa [v] using hCH)
  have hl := Real.log_one_add_le_self (x:=v^2) (by positivity)
  have hv2 : v^2≤1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hv1) (show 0≤1+v by linarith)]
  have ha : v/2≤Real.arctan v := by
    have h0 := (arctan_bounds hv.le).1
    have h1 : v/2≤v/(1+v^2) :=
      div_le_div_of_nonneg_left hv.le (by positivity) (by linarith)
    exact h1.trans h0
  have hprod := mul_le_mul_of_nonneg_left ha (show 0≤2*C by positivity)
  have hrel : H*v=C := by dsimp [v]; field_simp [hH.ne'] <;> ring
  have hmul := mul_le_mul_of_nonneg_left hl hH.le
  have hlog : Real.log (C^2+H^2)=2*Real.log H+Real.log (1+v^2) := by
    rw [← Real.log_pow,← Real.log_mul (pow_ne_zero _ hH.ne') (by positivity : 1+v^2≠0)]
    congr 1
    dsimp [v]
    field_simp [hH.ne'] <;> ring
  have hrec : Real.arctan (H/C)+Real.arctan v=Real.pi/2 := by
    have h := Real.arctan_inv_of_pos hv
    have hinv : v⁻¹=H/C := by dsimp [v]; rw [inv_div]
    rw [hinv] at h
    linarith
  rw [hlog]
  have hpay : H*v^2=C*v := by rw [pow_two,← mul_assoc,hrel]
  nlinarith

-- Use the ACTUAL mass upper cap from the same completed-function
-- producer; the previous finite-window theorem no longer needs a
-- downstream supplied pointwise cap on this path.
theorem actual_count_shifted_upper
    (hGRH : ∀ r, IsNontrivialZeroL χ r → r.re=1/2)
    {T d w : ℝ} (hT : 0≤T) (hd : 0<d) (hw : 1/2<w)
    (hCH : w+1.5≤T+d) :
    closedCount (LZeros (LSeam_of hq hp)) T ≤
      ((T+d)*(Real.log (q:ℝ)-Real.log (2*Real.pi)+
        Real.log (T+d)-1+2/(w-1/2)+2/(w+1/2))+
        Real.pi*(w+1.5)/2)/(2*Real.arctan (d/w)) := by
  let H := T+d
  let C := w+1.5
  let K := Real.log (q:ℝ)-Real.log (2*Real.pi)+2/(w-1/2)+2/(w+1/2)
  let F := fun t : ℝ => K+(1/2)*Real.log (C^2+t^2)
  have hH : 0<H := by dsimp [H]; linarith
  have hC : 0<C := by dsimp [C]; linarith
  have hcont : Continuous (fun t : ℝ => (1/2)*Real.log (C^2+t^2)) := by
    apply continuous_const.mul
    exact (continuous_const.add (continuous_id.pow 2)).log
      (fun t => ne_of_gt (by positivity))
  have hF : IntegrableOn F (Icc (-H) H) :=
    (continuous_const.add hcont).continuousOn.integrableOn_compact isCompact_Icc
  have hcap : ∀ t∈Icc (-H) H, shiftedMass χ hq hp w t≤F t := by
    intro t ht
    have hc := shiftedMass_cap χ hq hp hGRH hw t
    dsimp [F,K,C]
    linarith
  have hcount := actual_closed_count_le χ hq hp hGRH hT hd
    (by linarith : 0<w) hF hcap
  have hlog := shifted_log_integral_upper hC hCH
  have hsum : (∫ t in Icc (-H) H, F t) =
      2*H*K+∫ t in Icc (-H) H,(1/2)*Real.log (C^2+t^2) := by
    unfold F
    rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -H≤H),
      intervalIntegral.integral_add intervalIntegrable_const (hcont.intervalIntegrable _ _),
      intervalIntegral.integral_const,smul_eq_mul,
      intervalIntegral.integral_of_le (by linarith : -H≤H),
      ← integral_Icc_eq_integral_Ioc]
    ring
  change (4*Real.arctan (d/w))*closedCount (LZeros (LSeam_of hq hp)) T ≤
    ∫ t in Icc (-H) H,F t at hcount
  rw [hsum] at hcount
  have hatan : 0<Real.arctan (d/w) :=
    Real.arctan_pos.mpr (div_pos hd (by linarith))
  apply (le_div_iff₀ (by positivity : 0<2*Real.arctan (d/w))).2
  dsimp [H,C,K] at hcount hlog
  linarith


-- Same integrated explicit cap and original denominator, no GRH.
-- This zero count is independent of GRH, not the EP prime estimate.
theorem actual_strip_count_upper
    {T d w : ℝ} (hT : 0≤T) (hd : 0<d) (hw : 1/2<w)
    (hCH : w+1.5≤T+d) :
    closedCount (LZeros (LSeam_of hq hp)) T ≤
      ((T+d)*(Real.log (q:ℝ)-Real.log (2*Real.pi)+
        Real.log (T+d)-1+2/(w-1/2)+2/(w+1/2))+
        Real.pi*(w+1.5)/2)/(2*Real.arctan (d/w)) := by
  let H := T+d
  let C := w+1.5
  let K := Real.log (q:ℝ)-Real.log (2*Real.pi)+2/(w-1/2)+2/(w+1/2)
  let F := fun t : ℝ => K+(1/2)*Real.log (C^2+t^2)
  have hH : 0<H := by dsimp [H]; linarith
  have hC : 0<C := by dsimp [C]; linarith
  have hcont : Continuous (fun t : ℝ => (1/2)*Real.log (C^2+t^2)) := by
    apply continuous_const.mul
    exact (continuous_const.add (continuous_id.pow 2)).log
      (fun t => ne_of_gt (by positivity))
  have hF : IntegrableOn F (Icc (-H) H) :=
    (continuous_const.add hcont).continuousOn.integrableOn_compact isCompact_Icc
  have hcap : ∀ t∈Icc (-H) H, actualStripMass χ hq hp w t≤F t := by
    intro t ht
    have hc := actualStripMass_cap χ hq hp hw t
    dsimp [F,K,C]
    linarith
  have hcount := actual_strip_closed_count_le χ hq hp hT hd hw hF hcap
  have hlog := shifted_log_integral_upper hC hCH
  have hsum : (∫ t in Icc (-H) H, F t) =
      2*H*K+∫ t in Icc (-H) H,(1/2)*Real.log (C^2+t^2) := by
    unfold F
    rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -H≤H),
      intervalIntegral.integral_add intervalIntegrable_const (hcont.intervalIntegrable _ _),
      intervalIntegral.integral_const,smul_eq_mul,
      intervalIntegral.integral_of_le (by linarith : -H≤H),
      ← integral_Icc_eq_integral_Ioc]
    ring
  change (4*Real.arctan (d/w))*closedCount (LZeros (LSeam_of hq hp)) T ≤
    ∫ t in Icc (-H) H,F t at hcount
  rw [hsum] at hcount
  have hatan : 0<Real.arctan (d/w) :=
    Real.arctan_pos.mpr (div_pos hd (by linarith))
  apply (le_div_iff₀ (by positivity : 0<2*Real.arctan (d/w))).2
  dsimp [H,C,K] at hcount hlog
  linarith


-- The cubic address retains the exact same T, not a sampled height.
-- x=T^(-1/3) and T*x^3=1 is its exact geometric relation.
theorem actual_normalized_strip_count
    {T x : ℝ} (hT : 100000≤T) (hx : 0<x) (hxe : x≤0.022)
    (hTx : T*x^3=1) :
    closedCount (LZeros (LSeam_of hq hp)) T/T ≤
      (Real.log (q:ℝ)-Real.log (2*Real.pi)+Real.log T-1)/Real.pi+
      x*(0.54*(Real.log (q:ℝ)-Real.log (2*Real.pi)+Real.log T-1)+2.1) := by
  let w := 1/x
  let d := T*x
  let R := Real.log (q:ℝ)-Real.log (2*Real.pi)+Real.log T-1
  have hT0 : 0<T := by linarith
  have hw : 1/2<w := by
    dsimp [w]
    exact (lt_div_iff₀ hx).2 (by linarith)
  have hd : 0<d := mul_pos hT0 hx
  have hC : w+1.5≤T+d := by
    have he : w=T*x^2 := by
      dsimp [w]
      apply (div_eq_iff hx.ne').2
      nlinarith [hTx]
    rw [he]
    have hx2 : x^2≤0.022^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hxe) (show 0≤0.022+x by linarith)]
    have hm := mul_le_mul_of_nonneg_left hx2 hT0.le
    dsimp [d] at hd ⊢
    linarith
  have hR : 0≤R := by
    have hqR : 1<(q:ℝ) := by exact_mod_cast hq
    have hqlog := Real.log_nonneg hqR.le
    have hpi : Real.pi<4 := by linarith [Real.pi_lt_d2]
    have hlogpi : Real.log (2*Real.pi)≤Real.log 8 :=
      Real.log_le_log (by positivity) (by linarith)
    have hlogT : Real.log 32≤Real.log T :=
      Real.log_le_log (by norm_num) (by linarith)
    have h8 : Real.log (8:ℝ)=3*Real.log 2 := by
      rw [show (8:ℝ)=2^3 by norm_num,Real.log_pow]; norm_num
    have h32 : Real.log (32:ℝ)=5*Real.log 2 := by
      rw [show (32:ℝ)=2^5 by norm_num,Real.log_pow]; norm_num
    dsimp [R]
    linarith [Real.log_two_gt_d9]
  have heps : 2/(w-1/2)+2/(w+1/2)≤5*x := by
    have h1 : 2/(w-1/2)≤3*x := by
      apply (div_le_iff₀ (by linarith : 0<w-1/2)).2
      have he : x*w=1 := by dsimp [w]; field_simp [hx.ne']
      nlinarith [he,hxe]
    have h2 : 2/(w+1/2)≤2*x := by
      apply (div_le_iff₀ (by linarith : 0<w+1/2)).2
      have he : x*w=1 := by dsimp [w]; field_simp [hx.ne']
      nlinarith
    linarith
  have hlog : Real.log (T+d)≤Real.log T+x := by
    have he : T+d=T*(1+x) := by dsimp [d]; ring
    rw [he,Real.log_mul hT0.ne' (by positivity : 1+x≠0)]
    linarith [Real.log_one_add_le_self (x:=x) (by linarith)]
  have harg : d/w=x⁻¹ := by
    dsimp [d,w]
    field_simp [hx.ne']
    nlinarith [hTx]
  have hden : Real.pi-2*x≤2*Real.arctan (d/w) := by
    rw [harg,Real.arctan_inv_of_pos hx]
    linarith [(arctan_bounds hx.le).2]
  have hp : 3.14≤Real.pi := Real.pi_gt_d2.le
  have hp' : Real.pi≤22/7 := by linarith [Real.pi_lt_d4]
  have hden0 : 0<Real.pi-2*x := by linarith
  have hatan : 0<2*Real.arctan (d/w) := hden0.trans_le hden
  let N := closedCount (LZeros (LSeam_of hq hp)) T
  have hN : 0≤N := by
    dsimp [N]
    rw [← closedCarrier_count χ hq hp T]
    positivity
  have hc := actual_strip_count_upper χ hq hp hT0.le hd hw hC
  have hc' := (le_div_iff₀ hatan).1 hc
  have hcost : Real.log (q:ℝ)-Real.log (2*Real.pi)+Real.log (T+d)-1+
      2/(w-1/2)+2/(w+1/2)≤R+6*x := by
    dsimp [R]; linarith
  have hnum := mul_le_mul_of_nonneg_left hcost (by positivity : 0≤T+d)
  have hdenN := mul_le_mul_of_nonneg_left hden hN
  have hcross : N*(Real.pi-2*x)≤
      (T+d)*(R+6*x)+Real.pi*(w+1.5)/2 := by
    change N*(2*Real.arctan (d/w))≤_ at hc'
    linarith
  have he : (T+d)*(R+6*x)+Real.pi*(w+1.5)/2 =
      T*((1+x)*(R+6*x)+Real.pi/2*(x^2+1.5*x^3)) := by
    have hw' : w=T*x^2 := by
      dsimp [w]
      apply (div_eq_iff hx.ne').2
      nlinarith [hTx]
    rw [hw']
    dsimp [d]
    linear_combination -(3/4)*Real.pi*hTx
  have hnormalized : N/T≤
      ((1+x)*(R+6*x)+Real.pi/2*(x^2+1.5*x^3))/(Real.pi-2*x) := by
    apply (le_div_iff₀ hden0).2
    have H := hcross
    rw [he] at H
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hT0).2
    exact H
  exact hnormalized.trans (normalized_count_budget hR hx.le hxe hp hp')


-- Compatibility wrapper: the old GRH premise is not used.
theorem actual_normalized_shifted_count
    (hGRH : ∀ r, IsNontrivialZeroL χ r → r.re=1/2)
    {T x : ℝ} (hT : 100000≤T) (hx : 0<x) (hxe : x≤0.022)
    (hTx : T*x^3=1) :
    closedCount (LZeros (LSeam_of hq hp)) T/T ≤
      (Real.log (q:ℝ)-Real.log (2*Real.pi)+Real.log T-1)/Real.pi+
      x*(0.54*(Real.log (q:ℝ)-Real.log (2*Real.pi)+Real.log T-1)+2.1) :=
  actual_normalized_strip_count χ hq hp hT hx hxe hTx

-- Exact address of the original height, also reused for the Abel endpoint.
theorem shifted_height_cubic_address {T : ℝ} (hT : 100000≤T) :
    0<T^(-(1/3:ℝ)) ∧ T^(-(1/3:ℝ))≤0.022 ∧
      T*(T^(-(1/3:ℝ)))^3=1 := by
  let x := T^(-(1/3:ℝ))
  have hT0 : 0<T := by linarith
  have hx : 0<x := Real.rpow_pos_of_pos hT0 _
  have hTx : T*x^3=1 := by
    dsimp [x]
    rw [← Real.rpow_mul_natCast hT0.le,
      show -(1/3:ℝ)*(3:ℕ) = -1 by norm_num,Real.rpow_neg_one,
      mul_inv_cancel₀ hT0.ne']
  have hxe : x≤0.022 := by
    by_contra! hn
    have hc : (0.022:ℝ)^3<x^3 := by
      have hm := mul_pos (sub_pos.mpr hn)
        (show 0<x^2+0.022*x+0.022^2 by positivity)
      nlinarith
    have h := mul_lt_mul_of_pos_left hc hT0
    have h' := mul_le_mul_of_nonneg_right hT
      (show 0≤(0.022:ℝ)^3 by norm_num)
    rw [hTx] at h
    linarith
  exact ⟨hx,hxe,hTx⟩

-- Literal all-real-height interface; the cubic address is constructed,
-- not supplied as an additional analytic hypothesis.
theorem actual_normalized_strip_count_rpow
    {T : ℝ} (hT : 100000≤T) :
    closedCount (LZeros (LSeam_of hq hp)) T/T ≤
      (Real.log (q:ℝ)-Real.log (2*Real.pi)+Real.log T-1)/Real.pi+
      T^(-(1/3:ℝ))*
        (0.54*(Real.log (q:ℝ)-Real.log (2*Real.pi)+Real.log T-1)+2.1) := by
  obtain ⟨hx,hxe,hTx⟩ := shifted_height_cubic_address hT
  exact actual_normalized_strip_count χ hq hp hT hx hxe hTx

theorem actual_normalized_shifted_count_rpow
    (hGRH : ∀ r, IsNontrivialZeroL χ r → r.re=1/2)
    {T : ℝ} (hT : 100000≤T) :
    closedCount (LZeros (LSeam_of hq hp)) T/T ≤
      (Real.log (q:ℝ)-Real.log (2*Real.pi)+Real.log T-1)/Real.pi+
      T^(-(1/3:ℝ))*
        (0.54*(Real.log (q:ℝ)-Real.log (2*Real.pi)+Real.log T-1)+2.1) :=
  actual_normalized_strip_count_rpow χ hq hp hT

#print axioms stripKernel_width_split
#print axioms arctan_nonneg_concave
#print axioms arctan_half_width_midpoint
#print axioms strip_window_kernel_lower
#print axioms actual_strip_closed_count_le
#print axioms actual_strip_count_upper
#print axioms actual_normalized_strip_count
#print axioms actual_normalized_strip_count_rpow



-- The actual centered open window is constructed from the already
-- available closed carrier, not supplied as a separate list of zeros.
def centeredStripCarrier (t R : ℝ) : Finset (Carrier χ hq hp) := by
  classical
  exact (closedCarrier χ hq hp (|t|+R)).filter (fun r => |(r:ℂ).im-t|<R)

theorem mem_centeredStripCarrier {t R : ℝ} {r : Carrier χ hq hp} :
    r∈centeredStripCarrier χ hq hp t R ↔ |(r:ℂ).im-t|<R := by
  classical
  unfold centeredStripCarrier
  rw [Finset.mem_filter,mem_closedCarrier]
  constructor
  · exact And.right
  · intro hr
    refine ⟨?_,hr⟩
    have H := abs_add ((r:ℂ).im-t) t
    rw [sub_add_cancel] at H
    linarith

def actualNearCurvature (w R t : ℝ) : ℝ := by
  classical
  exact ∑ r∈centeredStripCarrier χ hq hp t R,
    if |(r:ℂ).im-t|≤w/4 then
      (zeroMultL χ r:ℝ)*((r:ℂ).re-1/2)^2
    else 0

def actualNearDefect (w R t : ℝ) : ℝ := by
  classical
  exact ∑ r∈centeredStripCarrier χ hq hp t R,
    if |(r:ℂ).im-t|≤w/4 then actualStripDefect χ hq hp w t r else 0

def actualMiddleDefect (w R t : ℝ) : ℝ := by
  classical
  exact ∑ r∈centeredStripCarrier χ hq hp t R,
    if |(r:ℂ).im-t|≤w/4 then 0 else actualStripDefect χ hq hp w t r

theorem actualNearCurvature_nonneg (w R t : ℝ) :
    0≤actualNearCurvature χ hq hp w R t := by
  classical
  unfold actualNearCurvature
  exact Finset.sum_nonneg fun r _ => by split_ifs <;> positivity

theorem actualNearCurvature_le_near {w : ℝ} (hw : 1≤w) (R t : ℝ) :
    actualNearCurvature χ hq hp w R t/(2*w^3)≤
      actualNearDefect χ hq hp w R t := by
  classical
  unfold actualNearCurvature actualNearDefect
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro r hr
  split_ifs with h
  · exact actualStripDefect_near_lower χ hq hp hw t r h
  · simp

-- The finite window and the complementary infinite tail reopen the
-- exact same signed residual. The boundary |y|=R belongs to the tail.
theorem actualStripDefect_cut {w R : ℝ} (hw : 1≤w) (hR : w≤R) (t : ℝ) :
    actualStripMass χ hq hp w t-shiftedMass χ hq hp w t =
      actualNearDefect χ hq hp w R t+actualMiddleDefect χ hq hp w R t-
        ∑' r : Carrier χ hq hp, actualFarDeficit χ hq hp w R t r := by
  classical
  let S := centeredStripCarrier χ hq hp t R
  let D := actualStripDefect χ hq hp w t
  let F := actualFarDeficit χ hq hp w R t
  have hD : Summable D := actualStripDefect_summable χ hq hp hw t
  have hF : Summable F := actualFarDeficit_summable χ hq hp hw hR t
  have hlocal : (∑' r : Carrier χ hq hp, D r+F r)=∑ r∈S,D r := by
    calc
      _ = ∑ r∈S,(D r+F r) := by
        apply tsum_eq_sum
        intro r hr
        have hnr : ¬ |(r:ℂ).im-t|<R := by
          intro h
          exact hr ((mem_centeredStripCarrier χ hq hp).mpr h)
        dsimp [D,F]
        unfold actualFarDeficit actualStripDefect
        rw [if_pos (le_of_not_gt hnr)]
        ring
      _ = _ := by
        apply Finset.sum_congr rfl
        intro r hr
        have hlt := (mem_centeredStripCarrier χ hq hp).mp hr
        dsimp [F]
        unfold actualFarDeficit
        rw [if_neg (not_le.mpr hlt),add_zero]
  have hsum : (∑' r : Carrier χ hq hp,D r+F r)=
      actualNearDefect χ hq hp w R t+actualMiddleDefect χ hq hp w R t := by
    rw [hlocal]
    unfold actualNearDefect actualMiddleDefect
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r hr
    split_ifs <;> simp [D]
  rw [hD.tsum_add hF,actualStripDefect_sum χ hq hp hw t] at hsum
  change actualStripMass χ hq hp w t-shiftedMass χ hq hp w t+
    (∑' r : Carrier χ hq hp, actualFarDeficit χ hq hp w R t r)=_ at hsum
  linarith

-- The entire remote signed deficit is now paid explicitly. The middle
-- band remains literal signed data, not an assumed nonnegative mass.
theorem actualNearCurvature_le_completed_budget {w R : ℝ} (hw : 1≤w)
    (hR : w≤R) (t : ℝ) :
    actualNearCurvature χ hq hp w R t/(2*w^3)≤
      (logDeriv (completedLSym χ) (right w t)).re+
      (logDeriv (completedLSym χ⁻¹) (right w (-t))).re-
      shiftedMass χ hq hp w t-actualMiddleDefect χ hq hp w R t+
      (3*w/R^3)*(Real.log (q:ℝ)-Real.log (2*Real.pi)+
        (1/2)*Real.log ((R+1.5)^2+t^2)+2/(R-1/2)+2/(R+1/2)) := by
  have hn := actualNearCurvature_le_near χ hq hp hw R t
  have hc := actualStripDefect_cut χ hq hp hw hR t
  have hf := actualFarDeficit_cap χ hq hp hw hR t
  rw [actualStripMass_eq_completed χ hq hp (by linarith) t] at hc
  linarith

#print axioms mem_centeredStripCarrier
#print axioms actualNearCurvature_nonneg
#print axioms actualNearCurvature_le_near
#print axioms actualStripDefect_cut
#print axioms actualNearCurvature_le_completed_budget

end Dashi.GRHEPShiftedCountExact
