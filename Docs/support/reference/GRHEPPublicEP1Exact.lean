import GRHEPUniformProgressionExact

/-! EP Theorem 1: original public count and classical principal-value
logarithmic integral. Ernvall-Hytönen–Palojärvi arXiv:2003.01925v4,
Theorems 1,3; Mathlib AbelSummation and interval integral attribution.
DASHI integration; all bodies are candidates until kernel replay.
-/
noncomputable section
namespace Dashi.GRHEPPublicEP1Exact
open Real MeasureTheory Filter Set intervalIntegral
open scoped Topology Interval BigOperators
open Dashi.GRHEPUniformProgressionExact Dashi.GRHEPProgressionReceiverExact
open Dashi.GRHEPPerronMangoldtExact Dashi.GRHDirichletWeightedPrimeExact
open Dashi.GRHAllCharacterSharpBudgetExact Zeta23 Zeta23.ThmE
set_option maxHeartbeats 4000000

def pairedLi (u : ℝ) : ℝ := 1/Real.log (1+u)+1/Real.log (1-u)

theorem pairedLi_bounds {u : ℝ} (hu : 0<u) (hu1 : u<1) :
    0≤pairedLi u ∧ pairedLi u≤2 := by
  let a := Real.log (1+u)
  let b := -Real.log (1-u)
  have ha : 0<a := Real.log_pos (by linarith)
  have hb : 0<b := by dsimp [b]; exact neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
  have ha1 : a≤u := by
    dsimp [a]; linarith [Real.log_le_sub_one_of_pos (show 0<1+u by linarith)]
  have ha2 : u/(1+u)≤a := by
    have H := Real.one_sub_inv_le_log_of_pos (show 0<1+u by linarith)
    convert H using 1 <;> field_simp <;> ring
  have hb1 : u≤b := by
    dsimp [b]; linarith [Real.log_le_sub_one_of_pos (show 0<1-u by linarith)]
  have hb2 : b≤u/(1-u) := by
    have H := Real.one_sub_inv_le_log_of_pos (show 0<1-u by linarith)
    dsimp [b]
    have he : 1-(1-u)⁻¹= -(u/(1-u)) := by field_simp <;> ring
    rw [he] at H
    linarith
  have h1 := one_div_le_one_div_of_le ha (ha1.trans hb1)
  have h2 := one_div_le_one_div_of_le (show 0<u/(1+u) by positivity) ha2
  have h3 := one_div_le_one_div_of_le hb hb2
  have h4 : 1/(u/(1+u))=1/u+1 := by field_simp <;> ring
  have h5 : 1/(u/(1-u))=1/u-1 := by field_simp <;> ring
  rw [h4] at h2; rw [h5] at h3
  have he : pairedLi u=1/a-1/b := by simp [pairedLi,a,b]
  rw [he]
  constructor <;> linarith

private theorem bounded_open_integrable {f : ℝ → ℝ} (hm : Measurable f)
    {a b C : ℝ} (hab : a≤b)
    (h : ∀ u∈Ioo a b, ‖f u‖≤C) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
  apply (integrableOn_const (C:=C) (s:=Ioo a b) (μ:=volume) (by simp [Real.volume_Ioo])).mono'
  · exact hm.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact h u hu

theorem pairedLi_integrable {a b : ℝ} (ha : 0≤a) (hab : a≤b) (hb : b≤1) :
    IntervalIntegrable pairedLi volume a b := by
  apply bounded_open_integrable (C:=2)
  · unfold pairedLi
    exact (measurable_const.div (Real.measurable_log.comp (measurable_const.add measurable_id))).add
      (measurable_const.div (Real.measurable_log.comp (measurable_const.sub measurable_id)))
  · exact hab
  · intro u hu
    have H := pairedLi_bounds (show 0<u by linarith [hu.1]) (show u<1 by linarith [hu.2])
    simpa [Real.norm_eq_abs,abs_of_nonneg H.1] using H.2

def classicalLi (x : ℝ) : ℝ :=
  (∫ u in (0:ℝ)..1, pairedLi u)+(∫ t in (2:ℝ)..x, 1/Real.log t)

theorem classicalLi_two_bounds : 0≤classicalLi 2 ∧ classicalLi 2≤2 := by
  have hi := pairedLi_integrable (a:=0) (b:=1) (by norm_num) (by norm_num) (by norm_num)
  have h0 := intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num : (0:ℝ)≤1)
    (intervalIntegrable_const (c:=(0:ℝ))) hi
    (fun u hu => (pairedLi_bounds hu.1 hu.2).1)
  have h2 := intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num : (0:ℝ)≤1)
    hi (intervalIntegrable_const (c:=(2:ℝ)))
    (fun u hu => (pairedLi_bounds hu.1 hu.2).2)
  simpa [classicalLi] using And.intro h0 h2

private theorem reciprocal_log_integrable {a b : ℝ} (ha : 1<a) (hb : 1<b) :
    IntervalIntegrable (fun u : ℝ => 1/Real.log u) volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply continuousOn_const.div
  · apply Real.continuousOn_log.mono
    intro u hu
    have h := (min_le_iff.mp (show min a b≤u from hu.1))
    have h' : 1<u := by rcases h with h|h <;> linarith
    simp; linarith
  · intro u hu
    have h := (min_le_iff.mp (show min a b≤u from hu.1))
    have h' : 1<u := by rcases h with h|h <;> linarith
    exact (Real.log_pos h').ne'

-- Exact paired change of variables at the original t=1±epsilon.
-- The negative-side integrand is bounded on (epsilon,1), including
-- approach to t=0 after reflection. Endpoints are measure zero.
theorem classicalLi_truncation {x e : ℝ} (hx : 2≤x) (he : 0<e) (he1 : e<1) :
    |((∫ t in (0:ℝ)..1-e, 1/Real.log t)+
       (∫ t in 1+e..x, 1/Real.log t))-classicalLi x|≤2*e := by
  let f : ℝ → ℝ := fun u => 1/Real.log u
  have hpos : IntervalIntegrable (fun u => f (1+u)) volume e 1 := by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_const.div
    · exact Real.continuousOn_log.comp (by fun_prop) (fun u hu => by
        rw [uIcc_of_le he1.le] at hu
        simp; linarith [hu.1])
    · intro u hu
      rw [uIcc_of_le he1.le] at hu
      exact (Real.log_pos (by linarith [hu.1])).ne'
  have hneg : IntervalIntegrable (fun u => f (1-u)) volume e 1 := by
    apply bounded_open_integrable (C:=1/e)
    · exact measurable_const.div (Real.measurable_log.comp (measurable_const.sub measurable_id))
    · exact he1.le
    · intro u hu
      have hb : 0< -Real.log (1-u) := neg_pos.mpr
        (Real.log_neg (by linarith [hu.2]) (by linarith [hu.1]))
      have H := Real.log_le_sub_one_of_pos (show 0<1-u by linarith [hu.2])
      have hh : e≤ -Real.log (1-u) := by linarith [hu.1]
      dsimp [f]
      rw [Real.norm_eq_abs,abs_div,abs_one,abs_of_neg (neg_pos.mp hb)]
      exact one_div_le_one_div_of_le he hh
  have hleft := intervalIntegral.integral_comp_sub_left (f:=f) (a:=e) (b:=1) 1
  have hright := intervalIntegral.integral_comp_add_left (f:=f) (a:=e) (b:=1) 1
  have hs := intervalIntegral.integral_add_adjacent_intervals
    (reciprocal_log_integrable (show 1<1+e by linarith) (by norm_num : (1:ℝ)<2))
    (reciprocal_log_integrable (by norm_num : (1:ℝ)<2) (show 1<x by linarith))
  have hpair : (∫ u in e..1,pairedLi u)=
      (∫ t in 0..1-e,f t)+(∫ t in 1+e..2,f t) := by
    unfold pairedLi
    rw [intervalIntegral.integral_add hpos hneg,hleft,hright]
    norm_num
    ring
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (pairedLi_integrable (a:=0) (b:=e) he.le he.le he1.le)
    (pairedLi_integrable he.le he1.le le_rfl)
  have heq : (∫ t in 0..1-e,f t)+(∫ t in 1+e..x,f t)-classicalLi x=
      -(∫ u in 0..e,pairedLi u) := by
    unfold classicalLi
    change _-( (∫ u in 0..1,pairedLi u)+(∫ t in 2..x,f t))=_
    linarith only [hs,hpair,hsplit]
  rw [heq,abs_neg]
  have hi := pairedLi_integrable (a:=0) (b:=e) he.le he.le he1.le
  have H0 := intervalIntegral.integral_mono_on_of_le_Ioo he.le
    (intervalIntegrable_const (c:=(0:ℝ))) hi
    (fun u hu => (pairedLi_bounds hu.1 (hu.2.trans he1)).1)
  have H2 := intervalIntegral.integral_mono_on_of_le_Ioo he.le hi
    (intervalIntegrable_const (c:=(2:ℝ)))
    (fun u hu => (pairedLi_bounds hu.1 (hu.2.trans he1)).2)
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_zero] at H0 H2
  rw [abs_of_nonneg H0]
  linarith

theorem classicalLi_is_original_PV {x : ℝ} (hx : 2≤x) :
    Tendsto (fun e : ℝ => (∫ t in (0:ℝ)..1-e, 1/Real.log t)+
      (∫ t in 1+e..x, 1/Real.log t)) (𝓝[>] (0:ℝ)) (𝓝 (classicalLi x)) := by
  apply Metric.tendsto_nhdsWithin_nhds.mpr
  intro ε hε
  refine ⟨min 1 (ε/3),lt_min (by norm_num) (by positivity),?_⟩
  intro e he hd
  have he0 : 0<e := he
  rw [Real.dist_eq,sub_zero,abs_of_pos he0] at hd
  have H := classicalLi_truncation hx he0 (hd.trans_le (min_le_left _ _))
  rw [Real.dist_eq]
  exact H.trans_lt (by have h := hd.trans_le (min_le_right _ _); linarith)

-- The main term in Abel's identity uses the literal principal value,
-- with its additive normalization bounded by 1.45 after projection.
theorem classicalLi_normalization {φ : ℝ} (hφ : 2≤φ) :
    |(2/Real.log 2-classicalLi 2)/φ|≤1.45 := by
  have hlog : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hl := ep_round_log_two
  have h2 : 2≤2/Real.log 2 := by
    apply (le_div_iff₀ hlog).2
    linarith [hl.2]
  have h0 := classicalLi_two_bounds
  rw [abs_of_nonneg (div_nonneg (by linarith [h0.2]) (by linarith))]
  apply (div_le_iff₀ (by linarith : 0<φ)).2
  have H : 2/Real.log 2≤2.90 := by
    apply (div_le_iff₀ hlog).2
    linarith [hl.1]
  linarith [h0.1]

#print axioms classicalLi_is_original_PV
#print axioms classicalLi_normalization
end Dashi.GRHEPPublicEP1Exact
