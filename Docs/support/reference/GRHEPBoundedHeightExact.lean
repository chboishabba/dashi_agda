import GRHSharpCutoffInfiniteExact
import GRHEPScalarExact
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.Real.Pi.Bounds

/-! EP Lemmas 17/30: boundary-retaining finite Abel receiver on actual
zeta23 zero carriers. The sharp count input is EP Theorem 15 (Bennett,
Martin, O'Bryant and Rechnitzer, Corollary 1.2); it is not obtained from
the weaker existing local-window count. Original zeta23 and Mathlib
attribution retained. DASHI owns this finite receiver and transport.
Source proof candidates, not kernel receipts. -/
noncomputable section
namespace Dashi.GRHEPBoundedHeightExact
open MeasureTheory Set Complex Zeta23 Zeta23.ThmE
open scoped BigOperators

-- A closed symmetric window matters: the original half-open
-- ZeroConfig.window (-U) U would lose the negative endpoint.
def closedHeightZeros (Z : ZeroConfig) (U : ℝ) : Finset ℂ := by
  classical
  exact (Z.finite_window (-U-1) U).toFinset.filter (fun ρ => |ρ.im| ≤ U)

theorem mem_closedHeightZeros {Z : ZeroConfig} {U : ℝ} {ρ : ℂ} :
    ρ ∈ closedHeightZeros Z U ↔ ρ ∈ Z.carrier ∧ |ρ.im| ≤ U := by
  classical
  unfold closedHeightZeros
  rw [Finset.mem_filter,Set.Finite.mem_toFinset]
  change (ρ ∈ Z.carrier ∧ -U-1 < ρ.im ∧ ρ.im ≤ U) ∧ |ρ.im| ≤ U ↔ _
  constructor
  · rintro ⟨⟨hρ,_,_⟩,h⟩
    exact ⟨hρ,h⟩
  · rintro ⟨hρ,h⟩
    have H := abs_le.mp h
    exact ⟨⟨hρ,by linarith [H.1],H.2⟩,h⟩

def cumulative {ι : Type*} (s : Finset ι) (height mass : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ s, if height i ≤ t then mass i else 0

def closedCount (Z : ZeroConfig) (U : ℝ) : ℝ :=
  ∑ ρ ∈ closedHeightZeros Z U, (Z.mult ρ : ℝ)

theorem cumulative_closedCount (Z : ZeroConfig) {t U : ℝ} (ht : t ≤ U) :
    cumulative (closedHeightZeros Z U) (fun ρ => |ρ.im|)
      (fun ρ => (Z.mult ρ:ℝ)) t = closedCount Z t := by
  classical
  unfold cumulative closedCount
  rw [← Finset.sum_filter]
  congr 1
  ext ρ
  simp only [Finset.mem_filter,mem_closedHeightZeros]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans ht⟩,h.2⟩⟩

theorem inverse_square_integral {a U : ℝ} (ha : 0 < a) (hU : a ≤ U) :
    (∫ t in Icc a U, 1/t^2) = 1/a-1/U := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hU]
  have hne : ∀ t ∈ Icc a U, t ≠ 0 := fun t ht => (ha.trans_le ht.1).ne'
  have hi : ContinuousOn (fun t : ℝ => 1/t^2) (Icc a U) :=
    continuousOn_const.div (continuousOn_id.pow 2) (fun t ht => pow_ne_zero _ (hne t ht))
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => -t⁻¹) (f' := fun t => 1/t^2) (a := a) (b := U)
    (fun t ht => by
      rw [uIcc_of_le hU] at ht
      simpa [one_div] using (hasDerivAt_inv (hne t ht)).neg)
    (hi.intervalIntegrable_of_Icc hU)
  rw [H]
  simp [one_div]
  ring

theorem cumulative_integrable {ι : Type*} (s : Finset ι)
    (height mass : ι → ℝ) {a U : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t => cumulative s height mass t / t^2) (Icc a U) := by
  classical
  have hi : ContinuousOn (fun t : ℝ => 1/t^2) (Icc a U) :=
    continuousOn_const.div (continuousOn_id.pow 2)
      (fun t ht => pow_ne_zero _ (ha.trans_le ht.1).ne')
  have hg := hi.integrableOn_compact isCompact_Icc
  have hterm : ∀ i ∈ s, IntegrableOn
      ((Ici (height i)).indicator (fun t => mass i*(1/t^2))) (Icc a U) := by
    intro i hi
    exact (hg.const_mul (mass i)).indicator measurableSet_Ici
  have H := integrable_finset_sum s hterm
  have he : (fun t => cumulative s height mass t / t^2) =
      fun t => ∑ i ∈ s, (Ici (height i)).indicator (fun t => mass i*(1/t^2)) t := by
    funext t
    unfold cumulative
    rw [div_eq_mul_inv,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h : height i ≤ t <;> simp [Set.indicator,Set.mem_Ici,h,one_div]
  rw [he]
  exact H

-- The clipped inverse is the actual finite layer-cake receiver. In
-- particular zero ordinates and multiplicities need no special limit.
theorem clipped_inverse_identity {ι : Type*} (s : Finset ι)
    (height mass : ι → ℝ) {a U : ℝ} (ha : 0 < a) (hU : a ≤ U)
    (hs : ∀ i ∈ s, height i ≤ U) :
    (∑ i ∈ s, mass i / max a (height i)) =
      cumulative s height mass U / U +
        ∫ t in Icc a U, cumulative s height mass t / t^2 := by
  classical
  have hU0 : 0 < U := ha.trans_le hU
  have hi : ContinuousOn (fun t : ℝ => 1/t^2) (Icc a U) :=
    continuousOn_const.div (continuousOn_id.pow 2)
      (fun t ht => pow_ne_zero _ (ha.trans_le ht.1).ne')
  have hg := hi.integrableOn_compact isCompact_Icc
  have hterm : ∀ i ∈ s, IntegrableOn
      ((Ici (height i)).indicator (fun t => mass i*(1/t^2))) (Icc a U) := by
    intro i hi
    exact (hg.const_mul (mass i)).indicator measurableSet_Ici
  have he : (fun t => cumulative s height mass t / t^2) =
      fun t => ∑ i ∈ s, (Ici (height i)).indicator (fun t => mass i*(1/t^2)) t := by
    funext t
    unfold cumulative
    rw [div_eq_mul_inv,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h : height i ≤ t <;> simp [Set.indicator,Set.mem_Ici,h,one_div]
  have hc : cumulative s height mass U = ∑ i ∈ s, mass i := by
    unfold cumulative
    apply Finset.sum_congr rfl
    intro i hi
    rw [if_pos (hs i hi)]
  rw [hc,he,integral_finset_sum s hterm,Finset.sum_div,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hmax : max a (height i) ≤ U := max_le hU (hs i hi)
  have hmax0 : 0 < max a (height i) := ha.trans_le (le_max_left _ _)
  have hset : Icc a U ∩ Ici (height i) = Icc (max a (height i)) U := by
    ext t
    simp only [Set.mem_inter_iff,Set.mem_Icc,Set.mem_Ici,max_le_iff]
    tauto
  rw [setIntegral_indicator measurableSet_Ici,hset,integral_const_mul,
    inverse_square_integral hmax0 hmax]
  ring

-- Generic boundary charge; with a=5/7 and c=2 this is exactly 3/5,
-- not the independent central upper bound 2.
theorem central_outer_identity {ι : Type*} (s : Finset ι)
    (height mass : ι → ℝ) {a U c : ℝ} (ha : 0 < a) (hU : a ≤ U)
    (hs : ∀ i ∈ s, height i ≤ U) :
    (∑ i ∈ s, if height i ≤ a then c*mass i else mass i/height i) =
      (c-1/a)*cumulative s height mass a +
      cumulative s height mass U/U +
      ∫ t in Icc a U, cumulative s height mass t/t^2 := by
  rw [add_assoc,← clipped_inverse_identity s height mass ha hU hs]
  unfold cumulative
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : height i ≤ a
  · rw [if_pos h,if_pos h,max_eq_left h]
    ring
  · rw [if_neg h,if_neg h,max_eq_right (le_of_not_ge h)]
    ring

theorem critical_line_power_norm {x : ℝ} (hx : 0 < x) {ρ : ℂ}
    (hρ : ρ.re = 1/2) :
    ‖(x:ℂ)^ρ‖ = Real.sqrt x := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne') ρ,
    ← Complex.ofReal_log hx.le,Complex.norm_exp]
  have he : (((Real.log x:ℝ):ℂ)*ρ).re = Real.log x/2 := by
    simp [Complex.mul_re,hρ]
    ring
  rw [he,← Real.log_sqrt hx.le,Real.exp_log (Real.sqrt_pos.2 hx)]

-- A literal complex zero family, not an invented replacement of its
-- ordinates. Multiplicity remains the original analytic multiplicity.
theorem boundedHeight_zero_norm (Z : ZeroConfig) {x U : ℝ}
    (hx : 0 < x) (hU : (5/7:ℝ) ≤ U)
    (hline : ∀ ρ ∈ Z.carrier, ρ.re = 1/2) :
    ‖∑ ρ ∈ closedHeightZeros Z U, (Z.mult ρ:ℂ)*((x:ℂ)^ρ/ρ)‖ ≤
      Real.sqrt x*((3/5:ℝ)*closedCount Z (5/7)+closedCount Z U/U+
        ∫ t in Icc (5/7:ℝ) U, closedCount Z t/t^2) := by
  classical
  let s := closedHeightZeros Z U
  let height := fun ρ : ℂ => |ρ.im|
  let mass := fun ρ : ℂ => (Z.mult ρ:ℝ)
  have hs : ∀ ρ ∈ s, height ρ ≤ U := fun ρ hρ => (mem_closedHeightZeros.mp hρ).2
  have hterm : ∀ ρ ∈ s,
      ‖(Z.mult ρ:ℂ)*((x:ℂ)^ρ/ρ)‖ ≤
        Real.sqrt x*(if height ρ ≤ 5/7 then 2*mass ρ else mass ρ/height ρ) := by
    intro ρ hρ
    have hl := hline ρ (mem_closedHeightZeros.mp hρ).1
    have hn : (1/2:ℝ) ≤ ‖ρ‖ := by
      have H := Complex.abs_re_le_norm ρ
      rw [hl,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)] at H
      exact H
    have hn0 : 0 < ‖ρ‖ := by linarith
    rw [norm_mul,norm_div,critical_line_power_norm hx hl,Complex.norm_natCast]
    have hm : 0 ≤ mass ρ := by dsimp [mass]; positivity
    change mass ρ*(Real.sqrt x/‖ρ‖) ≤ _
    by_cases h : height ρ ≤ 5/7
    · rw [if_pos h]
      have H := div_le_div_of_nonneg_left (Real.sqrt_nonneg x) (by norm_num : (0:ℝ)<1/2) hn
      calc
        _ ≤ mass ρ*(Real.sqrt x/(1/2:ℝ)) := mul_le_mul_of_nonneg_left H hm
        _ = _ := by ring
    · rw [if_neg h]
      have hh : 0 < height ρ := by linarith
      have H := div_le_div_of_nonneg_left (Real.sqrt_nonneg x) hh (Complex.abs_im_le_norm ρ)
      calc
        _ ≤ mass ρ*(Real.sqrt x/height ρ) := mul_le_mul_of_nonneg_left H hm
        _ = _ := by ring
  calc
    _ ≤ ∑ ρ ∈ s, ‖(Z.mult ρ:ℂ)*((x:ℂ)^ρ/ρ)‖ := norm_sum_le _ _
    _ ≤ ∑ ρ ∈ s, Real.sqrt x*(if height ρ ≤ 5/7 then 2*mass ρ else mass ρ/height ρ) :=
      Finset.sum_le_sum hterm
    _ = _ := by
      rw [← Finset.mul_sum,central_outer_identity s height mass (by norm_num) hU hs]
      norm_num
      rw [cumulative_closedCount Z hU,cumulative_closedCount Z le_rfl]
      congr 1
      apply setIntegral_congr_fun measurableSet_Icc
      intro t ht
      rw [cumulative_closedCount Z ht.2]

-- The sharp external zero-count input, stated on the same closed carrier.
-- The published BMOR Corollary 1.2 has log(q*t), NOT log(q*t/(2*pi)).
-- EP arXiv v4 Theorem 15 prints the latter. Preserve the exact offset
-- in the original expansion chart, rather than silently identifying them.
def bmorOffset : ℝ := 0.247*Real.log (2*Real.pi)
def bmorConstant : ℝ := 6.894+bmorOffset

def epCountEnvelope (q : ℕ) (t : ℝ) : ℝ :=
  t/Real.pi*Real.log ((q:ℝ)*t/(2*Real.pi*Real.exp 1))+
    0.247*Real.log ((q:ℝ)*t/(2*Real.pi))+bmorConstant

def EPCountSource (Z : ZeroConfig) (q : ℕ) : Prop :=
  ∀ t : ℝ, 5/7 ≤ t → closedCount Z t ≤ epCountEnvelope q t

-- Final envelope transfer: this consumes the actual missing count
-- authority explicitly. It does not deduce EP 15 from the local count.
theorem boundedHeight_of_epCount (Z : ZeroConfig) (q : ℕ) {x U : ℝ}
    (hx : 0 < x) (hU : (5/7:ℝ) ≤ U)
    (hline : ∀ ρ ∈ Z.carrier, ρ.re = 1/2)
    (hcount : EPCountSource Z q)
    (hi : IntegrableOn (fun t => epCountEnvelope q t/t^2) (Icc (5/7:ℝ) U)) :
    ‖∑ ρ ∈ closedHeightZeros Z U, (Z.mult ρ:ℂ)*((x:ℂ)^ρ/ρ)‖ ≤
      Real.sqrt x*((3/5:ℝ)*epCountEnvelope q (5/7)+epCountEnvelope q U/U+
        ∫ t in Icc (5/7:ℝ) U, epCountEnvelope q t/t^2) := by
  have hU0 : 0 < U := by linarith
  have hI := cumulative_integrable (closedHeightZeros Z U)
    (fun ρ => |ρ.im|) (fun ρ => (Z.mult ρ:ℝ)) (by norm_num : (0:ℝ)<5/7)
  have hIc : IntegrableOn (fun t => closedCount Z t/t^2) (Icc (5/7:ℝ) U) := by
    apply hI.congr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [cumulative_closedCount Z ht.2]
  have hInt := setIntegral_mono_on hIc hi measurableSet_Icc
    (fun t ht => div_le_div_of_nonneg_right (hcount t ht.1) (sq_nonneg t))
  apply (boundedHeight_zero_norm Z hx hU hline).trans
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg x)
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (hcount (5/7) le_rfl) (by norm_num))
    (div_le_div_of_nonneg_right (hcount U hU) hU0.le)) hInt


-- Literal primitive for the Bennett–Martin–O'Bryant–Rechnitzer envelope
-- divided by height squared. Keep the negative endpoint residual.
def epCountLog (q : ℕ) : ℝ := Real.log ((q:ℝ)/(2*Real.pi))

def epCountPrimitive (q : ℕ) (t : ℝ) : ℝ :=
  ((Real.log t)^2/2+(epCountLog q-1)*Real.log t)/Real.pi -
    (0.247*(epCountLog q+Real.log t+1)+bmorConstant)/t

theorem epCountEnvelope_expand {q : ℕ} (hq : 0 < q) {t : ℝ} (ht : 0 < t) :
    epCountEnvelope q t =
      t/Real.pi*(Real.log t+epCountLog q-1)+
        0.247*(Real.log t+epCountLog q)+bmorConstant := by
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have hp : 0 < 2*Real.pi := by positivity
  have h1 : Real.log ((q:ℝ)*t/(2*Real.pi)) =
      Real.log t+epCountLog q := by
    unfold epCountLog
    rw [Real.log_div (mul_ne_zero hqR.ne' ht.ne') hp.ne',
      Real.log_mul hqR.ne' ht.ne',Real.log_div hqR.ne' hp.ne']
    ring
  have h2 : Real.log ((q:ℝ)*t/(2*Real.pi*Real.exp 1)) =
      Real.log t+epCountLog q-1 := by
    have he : (q:ℝ)*t/(2*Real.pi*Real.exp 1) =
        ((q:ℝ)*t/(2*Real.pi))/Real.exp 1 := by ring
    rw [he,Real.log_div (div_ne_zero (mul_ne_zero hqR.ne' ht.ne') hp.ne')
      (Real.exp_pos 1).ne',Real.log_exp,h1]
  unfold epCountEnvelope
  rw [h1,h2]

theorem epCountPrimitive_hasDeriv {q : ℕ} (hq : 0 < q) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (epCountPrimitive q) (epCountEnvelope q t/t^2) t := by
  let K := epCountLog q
  have hl := Real.hasDerivAt_log ht.ne'
  have h1 := (((hl.pow 2).div_const 2).add (hl.const_mul (K-1))).div_const Real.pi
  have h2 := (((hl.add_const (K+1)).const_mul (0.247:ℝ)).add_const
    bmorConstant).div (hasDerivAt_id t) ht.ne'
  have H := h1.sub h2
  convert H using 1
  · funext v
    unfold epCountPrimitive
    dsimp [K]
    ring
  · rw [epCountEnvelope_expand hq ht]
    dsimp [K]
    field_simp [ht.ne',Real.pi_ne_zero] <;> ring

theorem epCountEnvelope_div_continuousOn {q : ℕ} (hq : 0 < q)
    {a U : ℝ} (ha : 0 < a) :
    ContinuousOn (fun t => epCountEnvelope q t/t^2) (Icc a U) := by
  have hlog : ContinuousOn Real.log (Icc a U) :=
    fun t ht => (Real.continuousAt_log (ha.trans_le ht.1).ne').continuousWithinAt
  have h1 : ContinuousOn (fun t : ℝ =>
      (t/Real.pi*(Real.log t+epCountLog q-1)+
      0.247*(Real.log t+epCountLog q)+bmorConstant)/t^2) (Icc a U) := by
    apply ContinuousOn.div
    · exact (((continuousOn_id.div_const Real.pi).mul
          ((hlog.add continuousOn_const).sub continuousOn_const)).add
          (continuousOn_const.mul (hlog.add continuousOn_const))).add continuousOn_const
    · exact continuousOn_id.pow 2
    · intro t ht
      exact pow_ne_zero _ (ha.trans_le ht.1).ne'
  apply h1.congr
  intro t ht
  rw [epCountEnvelope_expand hq (ha.trans_le ht.1)]

theorem epCountEnvelope_integral {q : ℕ} (hq : 0 < q)
    {a U : ℝ} (ha : 0 < a) (hU : a ≤ U) :
    (∫ t in Icc a U, epCountEnvelope q t/t^2) =
      epCountPrimitive q U-epCountPrimitive q a := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hU]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro t ht
    rw [uIcc_of_le hU] at ht
    exact epCountPrimitive_hasDeriv hq (ha.trans_le ht.1)
  · exact (epCountEnvelope_div_continuousOn hq ha).intervalIntegrable_of_Icc hU

-- The exact residual -0.247/U survives the two endpoint contributions.
theorem epCount_endpoint_cancel {q : ℕ} (hq : 0 < q) {U : ℝ} (hU : 0 < U) :
    epCountEnvelope q U/U+epCountPrimitive q U =
      ((Real.log U)^2/2+epCountLog q*Real.log U+epCountLog q-1)/Real.pi
        -0.247/U := by
  rw [epCountEnvelope_expand hq hU]
  unfold epCountPrimitive
  field_simp [hU.ne',Real.pi_ne_zero] <;> ring

def epHeightBudget (q : ℕ) (U : ℝ) : ℝ :=
  (3/5:ℝ)*epCountEnvelope q (5/7)-epCountPrimitive q (5/7)+
    ((Real.log U)^2/2+epCountLog q*Real.log U+epCountLog q-1)/Real.pi
    -0.247/U

-- Exact evaluated Lemma 30 receiver. Only the sharp count authority and
-- GRH remain analytic premises; no integral or free scalar majorant.
theorem boundedHeight_of_epCount_evaluated (Z : ZeroConfig) (q : ℕ)
    {x U : ℝ} (hq : 0 < q) (hx : 0 < x) (hU : (5/7:ℝ) ≤ U)
    (hline : ∀ ρ ∈ Z.carrier, ρ.re = 1/2)
    (hcount : EPCountSource Z q) :
    ‖∑ ρ ∈ closedHeightZeros Z U, (Z.mult ρ:ℂ)*((x:ℂ)^ρ/ρ)‖ ≤
      Real.sqrt x*epHeightBudget q U := by
  have ha : (0:ℝ) < 5/7 := by norm_num
  have h := boundedHeight_of_epCount Z q hx hU hline hcount
    ((epCountEnvelope_div_continuousOn hq ha).integrableOn_compact isCompact_Icc)
  rw [epCountEnvelope_integral hq ha hU] at h
  have he := epCount_endpoint_cancel hq (ha.trans_le hU)
  unfold epHeightBudget
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg x)
  linarith [he]

-- Instantiate on the actual primitive L-zero configuration and actual
-- analytic order multiplicity, without an alternate count semantics.
theorem primitive_epHeightBudget {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1 < q) (hp : χ.IsPrimitive)
    {x U : ℝ} (hx : 0 < x) (hU : (5/7:ℝ) ≤ U)
    (hGRH : ∀ ρ, IsNontrivialZeroL χ ρ → ρ.re = 1/2)
    (hcount : EPCountSource (LZeros (LSeam_of hq hp)) q) :
    ‖∑ ρ ∈ closedHeightZeros (LZeros (LSeam_of hq hp)) U,
      (zeroMultL χ ρ:ℂ)*((x:ℂ)^ρ/ρ)‖ ≤ Real.sqrt x*epHeightBudget q U := by
  apply boundedHeight_of_epCount_evaluated (LZeros (LSeam_of hq hp)) q
    (by omega) hx hU _ hcount
  intro ρ hρ
  exact hGRH ρ (by simpa only [LZeros_carrier,Set.mem_setOf_eq] using hρ)



-- Distinct external authority: actual BMOR 2021 Cor. 1.2 on this
-- closed, multiplicity-preserving carrier. No axiom or proof admission.
def bmorMain (q : ℕ) (t : ℝ) : ℝ :=
  t/Real.pi*Real.log ((q:ℝ)*t/(2*Real.pi*Real.exp 1))

def BMORCorollarySource (Z : ZeroConfig) (q : ℕ) : Prop :=
  ∀ t : ℝ, 5/7 ≤ t →
    |closedCount Z t-bmorMain q t| ≤
      min (0.247*Real.log ((q:ℝ)*t)+6.894)
          (0.298*Real.log ((q:ℝ)*t)+4.358)

theorem bmorEnvelope_eq {q : ℕ} (hq : 0 < q) {t : ℝ} (ht : 0 < t) :
    epCountEnvelope q t = bmorMain q t+0.247*Real.log ((q:ℝ)*t)+6.894 := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hp : (2*Real.pi:ℝ) ≠ 0 := by positivity
  unfold epCountEnvelope bmorMain bmorConstant bmorOffset
  rw [Real.log_div (mul_ne_zero hq'.ne' ht.ne') hp]
  ring

theorem bmorCorollary_to_count (Z : ZeroConfig) {q : ℕ} (hq : 0 < q)
    (h : BMORCorollarySource Z q) : EPCountSource Z q := by
  intro t ht
  have ht0 : 0 < t := by linarith
  rw [bmorEnvelope_eq hq ht0]
  have H := (h t ht).trans (min_le_left _ _)
  linarith [le_abs_self (closedCount Z t-bmorMain q t)]

-- Retain the other side of the same donor for central-mass receivers
-- with a negative coefficient, e.g. EP Lemma 17.
theorem bmorCorollary_lower (Z : ZeroConfig) {q : ℕ}
    (h : BMORCorollarySource Z q) {t : ℝ} (ht : 5/7 ≤ t) :
    bmorMain q t-min (0.247*Real.log ((q:ℝ)*t)+6.894)
      (0.298*Real.log ((q:ℝ)*t)+4.358) ≤ closedCount Z t := by
  have H := (abs_le.mp (h t ht)).1
  linarith

def printedEPEnvelope (q : ℕ) (t : ℝ) : ℝ :=
  bmorMain q t+0.247*Real.log ((q:ℝ)*t/(2*Real.pi))+6.894

def printedEPPrimitive (q : ℕ) (t : ℝ) : ℝ :=
  ((Real.log t)^2/2+(epCountLog q-1)*Real.log t)/Real.pi -
    (0.247*(epCountLog q+Real.log t+1)+6.894)/t

def printedEPHeightBudget (q : ℕ) (U : ℝ) : ℝ :=
  (3/5:ℝ)*printedEPEnvelope q (5/7)-printedEPPrimitive q (5/7)+
    ((Real.log U)^2/2+epCountLog q*Real.log U+epCountLog q-1)/Real.pi
    -0.247/U

-- The missing allowance propagates with exact coefficient
-- 3/5 + 7/5 = 2, independently of q or U.
theorem epHeightBudget_printed_correction (q : ℕ) (U : ℝ) :
    epHeightBudget q U = printedEPHeightBudget q U+2*bmorOffset := by
  unfold epHeightBudget printedEPHeightBudget epCountEnvelope printedEPEnvelope
    bmorMain epCountPrimitive printedEPPrimitive bmorConstant
  ring

theorem bmorOffset_positive : 0 < bmorOffset := by
  unfold bmorOffset
  exact mul_pos (by norm_num) (Real.log_pos (by linarith [Real.pi_gt_three]))

theorem primitive_bmorHeightBudget {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1 < q) (hp : χ.IsPrimitive)
    {x U : ℝ} (hx : 0 < x) (hU : (5/7:ℝ) ≤ U)
    (hGRH : ∀ ρ, IsNontrivialZeroL χ ρ → ρ.re = 1/2)
    (hcount : BMORCorollarySource (LZeros (LSeam_of hq hp)) q) :
    ‖∑ ρ ∈ closedHeightZeros (LZeros (LSeam_of hq hp)) U,
      (zeroMultL χ ρ:ℂ)*((x:ℂ)^ρ/ρ)‖ ≤
        Real.sqrt x*(printedEPHeightBudget q U+2*bmorOffset) := by
  rw [← epHeightBudget_printed_correction]
  exact primitive_epHeightBudget χ hq hp hx hU hGRH
    (bmorCorollary_to_count _ (by omega) hcount)

-- Exact coefficient decomposition, BEFORE rational enclosures. In
-- particular use log(q/(2*pi)), not log(q/(2*pi*e)), in the error term.
def bmorHeightLogCoeff : ℝ :=
  (1-Real.log (5/7)+ (3/5)*(5/7))/Real.pi+2*0.247

def bmorHeightConst : ℝ := epHeightBudget 1 1+0.247

theorem bmorHeight_split {q : ℕ} (hq : 0 < q) {U : ℝ} (hU : 0 < U) :
    epHeightBudget q U =
      (Real.log U)^2/(2*Real.pi)+
      (Real.log q/Real.pi-Real.log (2*Real.pi)/Real.pi)*Real.log U+
      bmorHeightLogCoeff*Real.log q+bmorHeightConst-0.247/U := by
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have hp : (2*Real.pi:ℝ) ≠ 0 := by positivity
  unfold bmorHeightConst epHeightBudget
  rw [epCountEnvelope_expand hq (by norm_num : (0:ℝ)<5/7),
    epCountEnvelope_expand (by norm_num : 0<(1:ℕ)) (by norm_num : (0:ℝ)<5/7)]
  unfold epCountPrimitive epCountLog bmorHeightLogCoeff
  rw [Real.log_div hqR.ne' hp,Real.log_div (by norm_num : (1:ℝ)≠0) hp]
  norm_num
  ring

-- Numerical receiver separate from transcendental certificate admission.
-- Exact rational interval checker supplies candidate caps for these
-- three scalar constants, not a kernel proof.
theorem bmorHeight_scalar_receiver {q : ℕ} (hq : 1 ≤ q) {U : ℝ} (hU : 1 ≤ U)
    (hlog : bmorHeightLogCoeff ≤ 1.056)
    (hc : bmorHeightConst ≤ 12.310)
    (hp : 0.585 ≤ Real.log (2*Real.pi)/Real.pi) :
    epHeightBudget q U ≤
      (Real.log U)^2/(2*Real.pi)+(Real.log q/Real.pi-0.585)*Real.log U+
        1.056*Real.log q+12.310 := by
  have hU0 : 0 < U := by linarith
  have hu := Real.log_nonneg hU
  have hqlog := Real.log_nonneg (by exact_mod_cast hq : (1:ℝ) ≤ q)
  rw [bmorHeight_split (by omega) hU0]
  have h1 := mul_le_mul_of_nonneg_right
    (sub_le_sub_left hp (Real.log q/Real.pi)) hu
  have h2 := mul_le_mul_of_nonneg_right hlog hqlog
  have h3 : 0 ≤ (0.247:ℝ)/U := by positivity
  linarith


end Dashi.GRHEPBoundedHeightExact
