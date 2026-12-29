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
    have h' : 1<u := (lt_min ha hb).trans_le hu.1
    simp; linarith
  · intro u hu
    have h' : 1<u := (lt_min ha hb).trans_le hu.1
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
    norm_num <;> ring
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (pairedLi_integrable (a:=0) (b:=e) le_rfl he.le he1.le)
    (pairedLi_integrable he.le he1.le le_rfl)
  have heq : (∫ t in 0..1-e,f t)+(∫ t in 1+e..x,f t)-classicalLi x=
      -(∫ u in 0..e,pairedLi u) := by
    unfold classicalLi
    change _-( (∫ u in 0..1,pairedLi u)+(∫ t in 2..x,f t))=_
    linarith only [hs,hpair,hsplit]
  rw [heq,abs_neg]
  have hi := pairedLi_integrable (a:=0) (b:=e) le_rfl he.le he1.le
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

-- Three logarithmic weights, with oriented primitives. The
-- first split remains valid even when sqrt(x)<2.
def logWeight (k : ℕ) (u : ℝ) : ℝ := 1/(u*(Real.log u)^k)
def logPrimitive (k : ℕ) (u : ℝ) : ℝ :=
  if k=1 then Real.log (Real.log u)
  else if k=2 then -1/Real.log u else -1/(2*(Real.log u)^2)

private theorem uIcc_gt_one {a b u : ℝ} (ha : 1<a) (hb : 1<b)
    (hu : u∈uIcc a b) : 1<u :=
  (lt_min ha hb).trans_le hu.1

theorem logWeight_nonneg (k : ℕ) {u : ℝ} (hu : 1<u) :
    0≤logWeight k u := by
  have h := Real.log_pos hu
  unfold logWeight
  positivity

theorem logWeight_integrable (k : ℕ) {a b : ℝ} (ha : 1<a) (hb : 1<b) :
    IntervalIntegrable (logWeight k) volume a b := by
  apply ContinuousOn.intervalIntegrable
  unfold logWeight
  apply continuousOn_const.div
  · apply continuousOn_id.mul
    apply ContinuousOn.pow
    exact Real.continuousOn_log.mono (fun u hu => by
      have H := uIcc_gt_one ha hb hu
      simp; linarith)
  · intro u hu
    have H := uIcc_gt_one ha hb hu
    have hl := Real.log_pos H
    positivity

theorem logPrimitive_deriv {k : ℕ} (hk : k=1 ∨ k=2 ∨ k=3)
    {u : ℝ} (hu : 1<u) :
    HasDerivAt (logPrimitive k) (logWeight k u) u := by
  have h0 : 0<u := by linarith
  have hl := Real.log_pos hu
  have H := Real.hasDerivAt_log h0.ne'
  rcases hk with rfl | rfl | rfl
  · have hd := (Real.hasDerivAt_log hl.ne').comp u H
    convert hd using 1
    · funext z; simp [logPrimitive,Function.comp_def]
    · simp [logWeight]
      field_simp [h0.ne',hl.ne'] <;> ring
  · have hd := H.inv hl.ne'
    convert hd.neg using 1
    · funext z; simp [logPrimitive,one_div]
    · simp [logWeight]
      field_simp [h0.ne',hl.ne'] <;> ring
  · have hd := ((H.pow 2).const_mul (2:ℝ)).inv
      (show (2:ℝ)*(Real.log u)^2≠0 by positivity)
    convert hd.neg using 1
    · funext z; simp [logPrimitive,one_div]
    · simp [logWeight]
      field_simp [h0.ne',hl.ne'] <;> ring

theorem logWeight_integral {k : ℕ} (hk : k=1 ∨ k=2 ∨ k=3)
    {a b : ℝ} (ha : 1<a) (hb : 1<b) :
    (∫ u in a..b,logWeight k u)=logPrimitive k b-logPrimitive k a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu => logPrimitive_deriv hk (uIcc_gt_one ha hb hu))
    (logWeight_integrable k ha hb)

private theorem rootWeight_integrable (k : ℕ) {a b : ℝ} (ha : 1<a) (hb : 1<b) :
    IntervalIntegrable (fun u => Real.sqrt u*logWeight k u) volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply Real.continuous_sqrt.continuousOn.mul
  unfold logWeight
  apply continuousOn_const.div
  · apply continuousOn_id.mul
    apply ContinuousOn.pow
    exact Real.continuousOn_log.mono (fun u hu => by
      have H := uIcc_gt_one ha hb hu
      simp; linarith)
  · intro u hu
    have H := uIcc_gt_one ha hb hu
    have hl := Real.log_pos H
    positivity

private theorem invRoot_integrable {a b : ℝ} (ha : 1<a) (hb : 1<b) :
    IntervalIntegrable (fun u => 1/Real.sqrt u) volume a b := by
  apply ContinuousOn.intervalIntegrable
  exact continuousOn_const.div Real.continuous_sqrt.continuousOn
    (fun u hu => (Real.sqrt_pos.2 (by linarith [uIcc_gt_one ha hb hu])).ne')

theorem invRoot_integral {a b : ℝ} (ha : 1<a) (hb : 1<b) :
    (∫ u in a..b,1/Real.sqrt u)=2*(Real.sqrt b-Real.sqrt a) := by
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun u => 2*Real.sqrt u) (f':=fun u => 1/Real.sqrt u)
    (fun u hu => by
      have h0 : 0<u := by linarith [uIcc_gt_one ha hb hu]
      have hs := Real.sqrt_pos.2 h0
      convert (Real.hasDerivAt_sqrt h0.ne').const_mul (2:ℝ) using 1
      field_simp [hs.ne'] <;> ring)
    (invRoot_integrable ha hb)
  linarith

theorem split_log_integral {k : ℕ} (hk : k=1 ∨ k=2 ∨ k=3)
    {x : ℝ} (hx : 3≤x) :
    (∫ u in 2..x,Real.sqrt u*logWeight k u)≤
      Real.sqrt (Real.sqrt x)*(logPrimitive k (Real.sqrt x)-logPrimitive k 2)+
      (2/Real.log x)^k*2*(Real.sqrt x-Real.sqrt (Real.sqrt x)) := by
  let X := Real.sqrt x
  let Y := Real.sqrt X
  let L := Real.log x
  have hx0 : 0<x := by linarith
  have hX0 : 0<X := Real.sqrt_pos.2 hx0
  have hXsq : X^2=x := Real.sq_sqrt hx0.le
  have hX : 1<X := by
    by_contra! hn
    nlinarith [mul_nonneg hX0.le (show 0≤1-X by linarith)]
  have hXx : X≤x := by nlinarith [mul_nonneg hX0.le (show 0≤X-1 by linarith)]
  have hL : 0<L := Real.log_pos (by linarith)
  have hY : 0≤Y := Real.sqrt_nonneg _
  have hi := logWeight_integrable k (by norm_num : (1:ℝ)<2) hX
  have hroot := rootWeight_integrable k (by norm_num : (1:ℝ)<2) hX
  have hfirst : (∫ u in 2..X,Real.sqrt u*logWeight k u)≤
      Y*(∫ u in 2..X,logWeight k u) := by
    by_cases h : 2≤X
    · have H := intervalIntegral.integral_mono_on h hroot (hi.const_mul Y)
        (fun u hu => mul_le_mul_of_nonneg_right
          (Real.sqrt_le_sqrt hu.2) (logWeight_nonneg k (by linarith [hu.1])))
      rwa [intervalIntegral.integral_const_mul] at H
    · have h' : X≤2 := le_of_not_ge h
      have H := intervalIntegral.integral_mono_on h' (hi.symm.const_mul Y) hroot.symm
        (fun u hu => mul_le_mul_of_nonneg_right
          (Real.sqrt_le_sqrt hu.1) (logWeight_nonneg k (hX.trans_le hu.1)))
      rw [intervalIntegral.integral_const_mul] at H
      rw [intervalIntegral.integral_symm (f:=fun u => Real.sqrt u*logWeight k u) X 2,
        intervalIntegral.integral_symm (f:=logWeight k) X 2]
      linarith
  have hlogX : Real.log X=L/2 := Real.log_sqrt hx0.le
  let C := (2/L)^k
  have hsecond : (∫ u in X..x,Real.sqrt u*logWeight k u)≤
      C*(∫ u in X..x,1/Real.sqrt u) := by
    have H := intervalIntegral.integral_mono_on hXx
      (rootWeight_integrable k hX (by linarith))
      ((invRoot_integrable hX (by linarith)).const_mul C) (fun u hu => by
        have hu1 := hX.trans_le hu.1
        have hu0 : 0<u := by linarith
        have hs := Real.sqrt_pos.2 hu0
        have hl := Real.log_pos hu1
        have hlog := Real.log_le_log hX0 hu.1
        rw [hlogX] at hlog
        have hr : 1/Real.log u≤2/L := by
          apply (div_le_div_iff₀ hl hL).2
          linarith
        have hp := pow_le_pow_left₀ (by positivity : 0≤1/Real.log u) hr k
        have hh := mul_le_mul_of_nonneg_right hp (show 0≤1/Real.sqrt u by positivity)
        have he : Real.sqrt u*logWeight k u=(1/Real.log u)^k*(1/Real.sqrt u) := by
          unfold logWeight
          rw [div_pow,one_pow]
          field_simp [hu0.ne',hs.ne',hl.ne']
          nlinarith [Real.sq_sqrt hu0.le]
        rw [he]
        exact hh)
    rwa [intervalIntegral.integral_const_mul] at H
  rw [logWeight_integral hk (by norm_num : (1:ℝ)<2) hX] at hfirst
  rw [invRoot_integral hX (by linarith)] at hsecond
  have hadd := intervalIntegral.integral_add_adjacent_intervals hroot
    (rootWeight_integrable k hX (by linarith : 1<x))
  change _≤Y*(logPrimitive k X-logPrimitive k 2)+C*2*(X-Y)
  rw [← hadd]
  dsimp [Y] at *
  linarith

-- Exact three displayed split estimates; no loss at 3<=x<4.
theorem split_log_one {x : ℝ} (hx : 3≤x) :
    (∫ u in 2..x,Real.sqrt u*logWeight 1 u)≤
      Real.sqrt (Real.sqrt x)*(Real.log (Real.log x/2)-Real.log (Real.log 2))+
      4*(Real.sqrt x-Real.sqrt (Real.sqrt x))/Real.log x := by
  have H := split_log_integral (k:=1) (by decide) hx
  simp only [logPrimitive,if_pos rfl,Real.log_sqrt (by linarith : 0≤x),pow_one] at H
  convert H using 1 <;> ring

theorem split_log_two {x : ℝ} (hx : 3≤x) :
    (∫ u in 2..x,Real.sqrt u*logWeight 2 u)≤
      Real.sqrt (Real.sqrt x)*(1/Real.log 2-2/Real.log x)+
      8*(Real.sqrt x-Real.sqrt (Real.sqrt x))/(Real.log x)^2 := by
  have H := split_log_integral (k:=2) (by decide) hx
  simp only [logPrimitive,show (2:ℕ)≠1 by decide,if_false,if_pos rfl,
    Real.log_sqrt (by linarith : 0≤x)] at H
  have hL := Real.log_pos (show 1<x by linarith)
  have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
  convert H using 1 <;> field_simp [hL.ne',hl.ne'] <;> ring

theorem split_log_three {x : ℝ} (hx : 3≤x) :
    (∫ u in 2..x,Real.sqrt u*logWeight 3 u)≤
      Real.sqrt (Real.sqrt x)*(1/(2*(Real.log 2)^2)-2/(Real.log x)^2)+
      16*(Real.sqrt x-Real.sqrt (Real.sqrt x))/(Real.log x)^3 := by
  have H := split_log_integral (k:=3) (by decide) hx
  simp only [logPrimitive,show (3:ℕ)≠1 by decide,show (3:ℕ)≠2 by decide,
    if_false,Real.log_sqrt (by linarith : 0≤x)] at H
  have hL := Real.log_pos (show 1<x by linarith)
  have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
  convert H using 1 <;> field_simp [hL.ne',hl.ne'] <;> ring

#print axioms split_log_integral


private theorem theta_weight_integrable (q a : ℕ) [NeZero q]
    {x : ℝ} (hx : 2≤x) :
    IntervalIntegrable (fun u => logWeight 2 u*thetaReal (a:ZMod q) u) volume 2 x := by
  let c : ℕ → ℝ := fun n => if (a:ZMod q)=(n:ZMod q) ∧ n.Prime then Real.log n else 0
  have hsum (u : ℝ) : (∑ n∈Finset.Icc 0 ⌊u⌋₊,c n)=thetaReal (a:ZMod q) u := by
    unfold thetaReal
    rw [theta_log]
    have he : Finset.range (⌊u⌋₊+1)=Finset.Icc 0 ⌊u⌋₊ := by
      ext n
      simp only [Finset.mem_range,Finset.mem_Icc,Nat.zero_le,true_and]
      omega
    rw [he]
    rfl
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx]
  have H := integrableOn_mul_sum_Icc (m:=0) c (show (0:ℝ)≤2 by norm_num)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hx).mp
      (logWeight_integrable 2 (by norm_num) (by linarith)))
  simpa only [hsum] using H

private theorem logSquared_integrable {x : ℝ} (hx : 2≤x) :
    IntervalIntegrable (fun u : ℝ => 1/(Real.log u)^2) volume 2 x := by
  apply ContinuousOn.intervalIntegrable
  apply continuousOn_const.div
  · apply ContinuousOn.pow
    exact Real.continuousOn_log.mono (fun u hu => by
      have H := uIcc_gt_one (by norm_num : (1:ℝ)<2) (by linarith : 1<x) hu
      simp; linarith)
  · intro u hu
    have H := uIcc_gt_one (by norm_num : (1:ℝ)<2) (by linarith : 1<x) hu
    have h := Real.log_pos H
    positivity

theorem abel_main_integral {x : ℝ} (hx : 2≤x) :
    x/Real.log x+(∫ u in 2..x,1/(Real.log u)^2)=
      2/Real.log 2+(∫ u in 2..x,1/Real.log u) := by
  have h1 := reciprocal_log_integrable (by norm_num : (1:ℝ)<2) (by linarith : 1<x)
  have h2 := logSquared_integrable hx
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun u : ℝ => u/Real.log u)
    (f':=fun u : ℝ => 1/Real.log u-1/(Real.log u)^2)
    (fun u hu => by
      have hu1 := uIcc_gt_one (by norm_num : (1:ℝ)<2) (by linarith : 1<x) hu
      have hu0 : 0<u := by linarith
      have hlog := Real.log_pos hu1
      convert (hasDerivAt_id u).div (Real.hasDerivAt_log hu0.ne') hlog.ne' using 1
      field_simp [hu0.ne',hlog.ne'] <;> ring)
    (h1.sub h2)
  rw [intervalIntegral.integral_sub h1 h2] at H
  linarith

private theorem weighted_main_integrable {φ x : ℝ} (hx : 2≤x) :
    IntervalIntegrable (fun u => logWeight 2 u*(u/φ)) volume 2 x := by
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.mul
  · unfold logWeight
    apply continuousOn_const.div
    · apply continuousOn_id.mul
      apply ContinuousOn.pow
      exact Real.continuousOn_log.mono (fun u hu => by
        have H := uIcc_gt_one (by norm_num : (1:ℝ)<2) (by linarith : 1<x) hu
        simp; linarith)
    · intro u hu
      have H := uIcc_gt_one (by norm_num : (1:ℝ)<2) (by linarith : 1<x) hu
      have h := Real.log_pos H
      positivity
  · exact (continuous_id.div_const φ).continuousOn

theorem actual_abel_residual_identity (q a : ℕ) [NeZero q] {x : ℝ} (hx : 2≤x) :
    publicCountReal q a x-classicalLi x/(q.totient:ℝ)=
      (thetaReal (a:ZMod q) x-x/(q.totient:ℝ))/Real.log x+
      (∫ u in 2..x,logWeight 2 u*(thetaReal (a:ZMod q) u-u/(q.totient:ℝ)))+
      (2/Real.log 2-classicalLi 2)/(q.totient:ℝ) := by
  let φ : ℝ := q.totient
  let θ := thetaReal (a:ZMod q)
  let w := logWeight 2
  have hφ : 0<φ := by
    dsimp [φ]; exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hA := actual_public_abel q a hx
  have hA' : publicCountReal q a x=θ x/Real.log x+(∫ u in 2..x,w u*θ u) := by
    rw [hA]
    congr 1
    apply intervalIntegral.integral_congr
    intro u hu
    dsimp [w,logWeight]
    ring
  have hi := theta_weight_integrable q a hx
  have hm := weighted_main_integrable (φ:=φ) hx
  have hsub : (∫ u in 2..x,w u*(θ u-u/φ))=
      (∫ u in 2..x,w u*θ u)-(∫ u in 2..x,w u*(u/φ)) := by
    simp_rw [mul_sub]
    exact intervalIntegral.integral_sub hi hm
  have hM : (∫ u in 2..x,w u*(u/φ))=(∫ u in 2..x,1/(Real.log u)^2)/φ := by
    rw [← intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    intro u hu
    have hu1 := uIcc_gt_one (by norm_num : (1:ℝ)<2) (by linarith : 1<x) hu
    have hu0 : 0<u := by linarith
    have hl := Real.log_pos hu1
    dsimp [w,logWeight]
    field_simp [hu0.ne',hl.ne',hφ.ne']
  have hI := abel_main_integral hx
  have hLi : classicalLi x=classicalLi 2+(∫ u in 2..x,1/Real.log u) := by
    simp [classicalLi]
  change publicCountReal q a x-classicalLi x/φ=
    (θ x-x/φ)/Real.log x+(∫ u in 2..x,w u*(θ u-u/φ))+
      (2/Real.log 2-classicalLi 2)/φ
  rw [hA',hsub,hM,hLi]
  have H := congrArg (fun v : ℝ => v/φ) hI
  dsimp at H
  linarith only [H, show (θ x-x/φ)/Real.log x=
      θ x/Real.log x-(x/Real.log x)/φ by ring]

-- General coefficients are just the fixed existing EP3 envelope,
-- not a supplied alternative arithmetic actor.
def thetaEnvelope (A B C D E R : ℝ) (u : ℝ) : ℝ :=
  Real.sqrt u*(A*(Real.log u)^2+B*Real.log u+C+D/Real.log u)+E*Real.log u+R

theorem actual_abel_weighted_bound (q a : ℕ) [NeZero q]
    {x A B C D E R : ℝ} (hx : 2≤x) (hφ : 2≤(q.totient:ℝ))
    (hA : 0≤A) (hB : 0≤B) (hC : 0≤C) (hD : 0≤D) (hE : 0≤E) (hR : 0≤R)
    (hθ : ∀ u∈Icc 2 x, |thetaReal (a:ZMod q) u-u/(q.totient:ℝ)|≤
      thetaEnvelope A B C D E R u) :
    let L := Real.log x
    let X := Real.sqrt x
    let l := Real.log 2
    |publicCountReal q a x-classicalLi x/(q.totient:ℝ)|≤
      A*X*L+B*X+C*X/L+D*X/L^2+E+R/L+
      2*A*(X-Real.sqrt 2)+
      B*(∫ u in 2..x,Real.sqrt u*logWeight 1 u)+
      C*(∫ u in 2..x,Real.sqrt u*logWeight 2 u)+
      D*(∫ u in 2..x,Real.sqrt u*logWeight 3 u)+
      E*(Real.log L-Real.log l)+R*(1/l-1/L)+1.45 := by
  dsimp
  let L := Real.log x
  let X := Real.sqrt x
  let l := Real.log 2
  let φ : ℝ := q.totient
  let θ := thetaReal (a:ZMod q)
  let w := logWeight 2
  let F := fun u => w u*(θ u-u/φ)
  let G := fun u => A*(1/Real.sqrt u)+
    B*(Real.sqrt u*logWeight 1 u)+C*(Real.sqrt u*logWeight 2 u)+
    D*(Real.sqrt u*logWeight 3 u)+E*logWeight 1 u+R*logWeight 2 u
  have hL : 0<L := Real.log_pos (by linarith)
  have hl : 0<l := Real.log_pos (by norm_num)
  have hi : IntervalIntegrable F volume 2 x := by
    dsimp [F]
    simp_rw [mul_sub]
    exact (theta_weight_integrable q a hx).sub (weighted_main_integrable hx)
  have hbase : 1<x := by linarith
  have hAint := (invRoot_integrable (by norm_num : (1:ℝ)<2) hbase).const_mul A
  have hBint := (rootWeight_integrable 1 (by norm_num : (1:ℝ)<2) hbase).const_mul B
  have hCint := (rootWeight_integrable 2 (by norm_num : (1:ℝ)<2) hbase).const_mul C
  have hDint := (rootWeight_integrable 3 (by norm_num : (1:ℝ)<2) hbase).const_mul D
  have hEint := (logWeight_integrable 1 (by norm_num : (1:ℝ)<2) hbase).const_mul E
  have hRint := (logWeight_integrable 2 (by norm_num : (1:ℝ)<2) hbase).const_mul R
  have hg : IntervalIntegrable G volume 2 x :=
    ((((hAint.add hBint).add hCint).add hDint).add hEint).add hRint
  have hpoint (u : ℝ) (hu : u∈Icc 2 x) : ‖F u‖≤G u := by
    have hu0 : 0<u := by linarith [hu.1]
    have hus := Real.sqrt_pos.2 hu0
    have hul := Real.log_pos (show 1<u by linarith [hu.1])
    have hw := logWeight_nonneg 2 (show 1<u by linarith [hu.1])
    have H := mul_le_mul_of_nonneg_left (hθ u hu) hw
    have he : w u*thetaEnvelope A B C D E R u=G u := by
      dsimp [w,G,thetaEnvelope,logWeight]
      set S := Real.sqrt u
      set l := Real.log u
      have hS : 0<S := hus
      have hlog : 0<l := hul
      have hs : S^2=u := Real.sq_sqrt hu0.le
      rw [← hs]
      field_simp [hS.ne',hlog.ne'] <;> ring
    dsimp [F]
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hw]
    exact H.trans_eq he
  have hI := (intervalIntegral.norm_integral_le_integral_norm (f:=F) hx).trans
    (intervalIntegral.integral_mono_on hx hi.norm hg hpoint)
  have hG : (∫ u in 2..x,G u)=
      2*A*(X-Real.sqrt 2)+
      B*(∫ u in 2..x,Real.sqrt u*logWeight 1 u)+
      C*(∫ u in 2..x,Real.sqrt u*logWeight 2 u)+
      D*(∫ u in 2..x,Real.sqrt u*logWeight 3 u)+
      E*(Real.log L-Real.log l)+R*(1/l-1/L) := by
    unfold G
    rw [intervalIntegral.integral_add ((((hAint.add hBint).add hCint).add hDint).add hEint) hRint,
      intervalIntegral.integral_add (((hAint.add hBint).add hCint).add hDint) hEint,
      intervalIntegral.integral_add ((hAint.add hBint).add hCint) hDint,
      intervalIntegral.integral_add (hAint.add hBint) hCint,
      intervalIntegral.integral_add hAint hBint]
    simp_rw [intervalIntegral.integral_const_mul]
    rw [invRoot_integral (by norm_num : (1:ℝ)<2) hbase,
      logWeight_integral (k:=1) (by decide) (by norm_num) hbase,
      logWeight_integral (k:=2) (by decide) (by norm_num) hbase]
    simp only [logPrimitive,if_pos rfl,show (2:ℕ)≠1 by decide,if_false]
    dsimp [X,L,l]
    ring
  rw [hG,Real.norm_eq_abs] at hI
  have hN := classicalLi_normalization hφ
  have hEnd := div_le_div_of_nonneg_right (hθ x ⟨hx,le_rfl⟩) hL.le
  have hEnd' : |(θ x-x/φ)/L|≤A*X*L+B*X+C*X/L+D*X/L^2+E+R/L := by
    rw [abs_div,abs_of_pos hL]
    apply hEnd.trans_eq
    dsimp [thetaEnvelope,X,L]
    field_simp [hL.ne'] <;> ring
  have hEq := actual_abel_residual_identity q a hx
  change publicCountReal q a x-classicalLi x/φ=
    (θ x-x/φ)/L+(∫ u in 2..x,F u)+(2/Real.log 2-classicalLi 2)/φ at hEq
  rw [hEq]
  have hT := abs_add_le ((θ x-x/φ)/L) (∫ u in 2..x,F u)
  have hT' := abs_add_le ((θ x-x/φ)/L+(∫ u in 2..x,F u)) ((2/Real.log 2-classicalLi 2)/φ)
  linarith only [hEnd',hI,hN,hT,hT']

#print axioms actual_abel_residual_identity
#print axioms actual_abel_weighted_bound


-- Exponential tangent: the two lower bounds used in the existing
-- signed remainder, without optimizing by derivative/root finding.
theorem ep1_quarter_bounds {L : ℝ} (hL : 0<L) :
    0.67≤Real.exp (L/4)/L ∧ 0.113≤Real.exp (L/4)/L^2 ∧
    Real.log L≤3*(Real.exp (L/4)/L) := by
  have htan (z : ℝ) : Real.exp 1*z≤Real.exp z := by
    have H := mul_le_mul_of_nonneg_left
      (show z≤Real.exp (z-1) by linarith [Real.add_one_le_exp (z-1)])
      (Real.exp_pos 1).le
    rwa [← Real.exp_add,show 1+(z-1)=z by ring] at H
  have he := ep3_exp_one_bounds.1
  have hY : 0<Real.exp (L/4) := Real.exp_pos _
  have hY8 : Real.exp (L/4)=(Real.exp (L/8))^2 := by
    rw [pow_two,← Real.exp_add,show L/8+L/8=L/4 by ring]
  have h1 := htan (L/4)
  have h2 := mul_le_mul_of_nonneg_right he (show 0≤L/4 by positivity)
  have h3 := htan (L/8)
  have h4 := mul_le_mul_of_nonneg_right he (show 0≤L/8 by positivity)
  have h5 : 2.7*(L/8)≤Real.exp (L/8) := h4.trans h3
  have h6 := pow_le_pow_left₀ (show 0≤2.7*(L/8) by positivity) h5 2
  rw [← hY8] at h6
  have hW : 0.67≤Real.exp (L/4)/L := by
    apply (le_div_iff₀ hL).2
    linarith
  have hZ : 0.113≤Real.exp (L/4)/L^2 := by
    apply (le_div_iff₀ (by positivity : 0<L^2)).2
    nlinarith only [h6,sq_nonneg L]
  have hLog4 : Real.log 4≤1.4 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    norm_num
    linarith [ep_round_log_two.2]
  have H := Real.log_le_sub_one_of_pos (show 0<L/4 by positivity)
  rw [Real.log_div hL.ne' (by norm_num : (4:ℝ)≠0)] at H
  have hlog : Real.log L≤L/4+0.4 := by linarith
  have hz := (le_div_iff₀ (by positivity : 0<L^2)).1 hZ
  have hW' : 0.113*L≤Real.exp (L/4)/L := by
    apply (le_div_iff₀ hL).2
    nlinarith only [hz]
  have hpart1 : L/4≤2.3*(Real.exp (L/4)/L) := by
    linarith
  have hpart2 : (0.4:ℝ)≤0.6*(Real.exp (L/4)/L) := by
    linarith
  have hW0 : 0≤Real.exp (L/4)/L := by positivity
  exact ⟨hW,hZ,by linarith⟩

-- Published EP1 target, with x^(1/4) written as sqrt(sqrt x).
def ep1Target (q : ℕ) (x : ℝ) : ℝ :=
  let L := Real.log x
  let Q := Real.log (q:ℝ)
  let X := Real.sqrt x
  let Y := Real.sqrt X
  let A := 1/(8*Real.pi*(q.totient:ℝ))+1/(6*Real.pi)
  A*X*L+(0.184*Q+8.396)*X+(6.05*Q+158.745)*X/L+
    (5.048*Q^2+152.085*Q+1731.270)*X/L^2+
    (0.184*Q+8.250)*Y*Real.log L+
    (5.254*Q^2+121.765*Q+939.260)*Y+
    (80.768*Q^2+1753.168*Q+11605.056)*X/L^3-237.934

-- Exact scalar transport of the old (slightly wider) theta budget.
-- The old 1.4262 allowance is deliberately retained in C here:
-- the new actual theta bound is stronger, so its prior signed
-- remainder proof remains valid without altering any constants.
theorem ep1_signed_scalar {Q L X Y φ : ℝ}
    (hQ : 0≤Q) (hL : 0<L) (hX : 0<X)
    (hY : Y=Real.exp (L/4)) (hφ : 2≤φ) :
    let l := Real.log 2
    let A := 1/(8*Real.pi*φ)+1/(6*Real.pi)
    let B := 0.184*Q+8.250
    let C := 5.314*Q+125.7442
    let D := 5.048*Q^2+109.573*Q+725.316
    let E := 2.015*Q+0.5
    let R := uniformR Q
    A*X*L+B*X+C*X/L+D*X/L^2+E+R/L+
      2*A*(X-Real.sqrt 2)+
      B*(Y*(Real.log (L/2)-Real.log l)+4*(X-Y)/L)+
      C*(Y*(1/l-2/L)+8*(X-Y)/L^2)+
      D*(Y*(1/(2*l^2)-2/L^2)+16*(X-Y)/L^3)+
      E*(Real.log L-Real.log l)+R*(1/l-1/L)+1.45 <
    A*X*L+(0.184*Q+8.396)*X+(6.05*Q+158.745)*X/L+
      (5.048*Q^2+152.085*Q+1731.270)*X/L^2+
      B*Y*Real.log L+(5.254*Q^2+121.765*Q+939.260)*Y+
      (80.768*Q^2+1753.168*Q+11605.056)*X/L^3-237.934 := by
  dsimp
  let l := Real.log 2
  let A := 1/(8*Real.pi*φ)+1/(6*Real.pi)
  let B := 0.184*Q+8.250
  let C := 5.314*Q+125.7442
  let D := 5.048*Q^2+109.573*Q+725.316
  let E := 2.015*Q+0.5
  let R := uniformR Q
  have hl : 0<l := Real.log_pos (by norm_num)
  have hY0 : 0<Y := by rw [hY]; positivity
  have hφ0 : 0<φ := by linarith
  have hA : 0<A := by dsimp [A]; positivity
  have hB : 0≤B := by dsimp [B]; positivity
  have hC : 0≤C := by dsimp [C]; positivity
  have hD : 0≤D := by dsimp [D]; positivity
  have hE : 0≤E := by dsimp [E]; positivity
  have hR : 0≤R := by dsimp [R,uniformR]; positivity
  have hlog2lo : 0.693147≤l := by linarith [ep_round_log_two.1]
  have hlInv : 1/l≤1.45 := by
    apply (div_le_iff₀ hl).2
    linarith [ep_round_log_two.1]
  have hll : -0.45≤Real.log l := by
    have H := Real.one_sub_inv_le_log_of_pos hl
    rw [← one_div] at H
    linarith
  have hlogpart : Real.log (L/2)-Real.log l≤Real.log L := by
    rw [Real.log_div hL.ne' (by norm_num : (2:ℝ)≠0)]
    linarith
  have hlogcharge := mul_le_mul_of_nonneg_left hlogpart (mul_nonneg hB hY0.le)
  have hA1 : 1/(8*Real.pi*φ)≤1/(16*Real.pi) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    nlinarith [mul_nonneg (sub_nonneg.mpr hφ) Real.pi_pos.le]
  have hA2 : 11/(24*Real.pi)<0.146 := by
    apply (div_lt_iff₀ (by positivity : 0<24*Real.pi)).2
    linarith [Real.pi_gt_d20]
  have hA3 : 2*A≤0.146 := by
    dsimp [A]
    have he : 2*(1/(16*Real.pi)+1/(6*Real.pi))=11/(24*Real.pi) := by ring
    linarith
  have h1 : B+2*A≤0.184*Q+8.396 := by dsimp [B]; linarith
  have h2 : C+4*B≤6.05*Q+158.745 := by dsimp [B,C]; linarith
  have h3 : D+8*C≤5.048*Q^2+152.085*Q+1731.270 := by dsimp [C,D]; linarith
  have h4 : C/l+D/(2*l^2)≤5.254*Q^2+121.765*Q+939.260 :=
    positive_coefficients hQ hlog2lo
  have h5 : 16*D=80.768*Q^2+1753.168*Q+11605.056 := by dsimp [D]; ring
  have h6 : 11.364*Q+284.488≤4*B+2*C := by dsimp [B,C]; linarith
  have h7 : 10.096*Q^2+261.658*Q+2456.585≤8*C+2*D := by dsimp [C,D]; linarith
  have h8 : E*(1-Real.log l)+1.45≤3*Q+3 := by
    have H := mul_le_mul_of_nonneg_left (show 1-Real.log l≤1.45 by linarith) hE
    dsimp [E] at *
    linarith
  have h9 : R/l≤1.45*R := by
    have H := mul_le_mul_of_nonneg_left hlInv hR
    convert H using 1 <;> ring
  have h10 : 0≤16*D*Y/L^3 := by positivity
  have h11 : 0<2*A*Real.sqrt 2 := by positivity
  have ⟨hW,hZ,hV⟩ := ep1_quarter_bounds hL
  rw [← hY] at hW hZ hV
  have hSig := signed_remainder hQ hW hZ hV
  have H1 := mul_le_mul_of_nonneg_right h1 hX.le
  have H2 := mul_le_mul_of_nonneg_right h2 (show 0≤X/L by positivity)
  have H3 := mul_le_mul_of_nonneg_right h3 (show 0≤X/L^2 by positivity)
  have H4 := mul_le_mul_of_nonneg_right h4 hY0.le
  have H6 := mul_le_mul_of_nonneg_right h6 (show 0≤Y/L by positivity)
  have H7 := mul_le_mul_of_nonneg_right h7 (show 0≤Y/L^2 by positivity)
  let U := A*X*L+(B+2*A)*X+(C+4*B)*(X/L)+(D+8*C)*(X/L^2)+
    B*Y*Real.log L+(C/l+D/(2*l^2))*Y+16*D*(X/L^3)
  let S := -(4*B+2*C)*(Y/L)-(8*C+2*D)*(Y/L^2)-
    16*D*Y/L^3-2*A*Real.sqrt 2+E*Real.log L+E*(1-Real.log l)+R/l+1.45
  have hExpand :
      A*X*L+B*X+C*X/L+D*X/L^2+E+R/L+2*A*(X-Real.sqrt 2)+
      B*(Y*(Real.log (L/2)-Real.log l)+4*(X-Y)/L)+
      C*(Y*(1/l-2/L)+8*(X-Y)/L^2)+
      D*(Y*(1/(2*l^2)-2/L^2)+16*(X-Y)/L^3)+
      E*(Real.log L-Real.log l)+R*(1/l-1/L)+1.45 =
      U+S+B*Y*(Real.log (L/2)-Real.log l-Real.log L) := by
    dsimp [U,S]
    ring
  have hSmall : B*Y*(Real.log (L/2)-Real.log l-Real.log L)≤0 := by
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hB hY0.le) (by linarith)
  have hSU : S < -237.934 := by
    dsimp [S]
    linarith only [h10,h11,h8,h9,H6,H7,hSig]
  have hU : U≤A*X*L+(0.184*Q+8.396)*X+(6.05*Q+158.745)*X/L+
      (5.048*Q^2+152.085*Q+1731.270)*X/L^2+
      B*Y*Real.log L+(5.254*Q^2+121.765*Q+939.260)*Y+
      (80.768*Q^2+1753.168*Q+11605.056)*X/L^3 := by
    dsimp [U]
    rw [h5]
    linarith only [H1,H2,H3,H4]
  change A*X*L+B*X+C*X/L+D*X/L^2+E+R/L+2*A*(X-Real.sqrt 2)+
      B*(Y*(Real.log (L/2)-Real.log l)+4*(X-Y)/L)+
      C*(Y*(1/l-2/L)+8*(X-Y)/L^2)+
      D*(Y*(1/(2*l^2)-2/L^2)+16*(X-Y)/L^3)+
      E*(Real.log L-Real.log l)+R*(1/l-1/L)+1.45 < _
  rw [hExpand]
  linarith only [hSmall,hSU,hU]

-- End-to-end actual public count with the strict original EP1
-- coefficient target. Conditional only on the original primitive
-- zero-line hypotheses and isolated principal RH source.
theorem actual_real_ep1 (hs : PrincipalSource)
    {q : ℕ} [NeZero q] (hq : 3≤q) (a : ℕ) (ha : IsUnit (a:ZMod q))
    (hGRH : ∀ (d : ℕ) [NeZero d] (η : DirichletCharacter ℂ d),
      d ∣ q → η.IsPrimitive → ∀ ρ, IsNontrivialZeroL η ρ → ρ.re=1/2)
    {x : ℝ} (hx : (q:ℝ)≤x) :
    |publicCountReal q a x-classicalLi x/(q.totient:ℝ)|<ep1Target q x := by
  let Q := Real.log (q:ℝ)
  let L := Real.log x
  let X := Real.sqrt x
  let Y := Real.sqrt X
  let A := 1/(8*Real.pi*(q.totient:ℝ))+1/(6*Real.pi)
  let B := 0.184*Q+8.250
  let C := 5.314*Q+125.7442
  let D := 5.048*Q^2+109.573*Q+725.316
  let E := 2.015*Q+0.5
  let R := uniformR Q
  have hqR : (3:ℝ)≤q := by exact_mod_cast hq
  have hx3 : 3≤x := hqR.trans hx
  have hx2 : 2≤x := by linarith
  have hx0 : 0<x := by linarith
  have hQ : 0≤Q := Real.log_nonneg (by linarith)
  have hL : 0<L := Real.log_pos (by linarith)
  have hX : 0<X := Real.sqrt_pos.2 hx0
  have hφN : 2≤q.totient := by
    have H := Dashi.GRHEPParityExact.primitive_odd_census hq
    have hpos := Nat.totient_pos.mpr (show 0<q by omega)
    omega
  have hφ : (2:ℝ)≤q.totient := by exact_mod_cast hφN
  have hA : 0≤A := by dsimp [A]; positivity
  have hB : 0≤B := by dsimp [B]; positivity
  have hC : 0≤C := by dsimp [C]; positivity
  have hD : 0≤D := by dsimp [D]; positivity
  have hE : 0≤E := by dsimp [E]; positivity
  have hR : 0≤R := by dsimp [R,uniformR]; positivity
  have hY : Y=Real.exp (L/4) := by
    have hY0 : 0<Y := Real.sqrt_pos.2 hX
    have he : Real.log Y=L/4 := by
      dsimp [Y,X,L]
      rw [Real.log_sqrt (Real.sqrt_nonneg x),Real.log_sqrt hx0.le]
      ring
    rw [← he,Real.exp_log hY0]
  have hθ (u : ℝ) (hu : u∈Icc 2 x) :
      |thetaReal (a:ZMod q) u-u/(q.totient:ℝ)|≤thetaEnvelope A B C D E R u := by
    have H := actual_real_theta_ep1_input hs hq (a:ZMod q) ha hGRH hu.1
    apply H.trans
    unfold ep3PublishedMain thetaEnvelope
    dsimp [A,B,C,D,E,R,Q]
    have H' := mul_nonneg (Real.sqrt_nonneg u) (show 0≤(1.4262:ℝ) by norm_num)
    nlinarith
  have H := actual_abel_weighted_bound q a hx2 hφ hA hB hC hD hE hR hθ
  have H1 := mul_le_mul_of_nonneg_left (split_log_one hx3) hB
  have H2 := mul_le_mul_of_nonneg_left (split_log_two hx3) hC
  have H3 := mul_le_mul_of_nonneg_left (split_log_three hx3) hD
  have HS := ep1_signed_scalar hQ hL hX hY hφ
  dsimp at H HS
  unfold ep1Target
  dsimp [A,B,C,D,E,R,L,Q,X,Y] at *
  linarith only [H,H1,H2,H3,HS]

-- Original EP3 piecewise remainder, using the stronger uniform
-- bound and the already-certified e enclosure. No interval grid.
theorem uniformR_lt_epR1 {q : ℕ} (hq : 3≤q) :
    uniformR (Real.log (q:ℝ))<epR1 q := by
  let Q := Real.log (q:ℝ)
  have hq0 : 0<(q:ℝ) := by exact_mod_cast (show 0<q by omega)
  have hQ : 0≤Q := Real.log_nonneg (by exact_mod_cast (show 1≤q by omega))
  have hExp12 : Real.exp 12<400000 := by
    have H := pow_le_pow_left₀ (Real.exp_pos 1).le ep3_exp_one_bounds.2 12
    rw [← Real.exp_nat_mul] at H
    norm_num at H
    exact H.trans_lt (by norm_num)
  have hExp13 : 400000<Real.exp 13 := by
    have H := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2.7) ep3_exp_one_bounds.1 13
    rw [← Real.exp_nat_mul] at H
    norm_num at H
    exact (by norm_num : (400000:ℝ)<2.7^13).trans_le H
  unfold epR1 uniformR
  dsimp
  split_ifs with h h'
  · have hqr : (q:ℝ)<400000 := by exact_mod_cast h
    have h13 : Q<13 := (Real.log_lt_iff_lt_exp hq0).2 (hqr.trans hExp13)
    have h1 : 0≤0.014*Real.sqrt (q:ℝ)*Q := by positivity
    have h2 : 0≤0.034*Real.sqrt (q:ℝ) := by positivity
    linarith
  · have hqr : (400000:ℝ)≤q := by exact_mod_cast (show 400000≤q by omega)
    have h12 : 12≤Q := (Real.le_log_iff_exp_le hq0).2 (hExp12.le.trans hqr)
    nlinarith [sq_nonneg (Q-12)]
  · have hqr : (400000:ℝ)≤q := by exact_mod_cast (show 400000≤q by omega)
    have h12 : 12≤Q := (Real.le_log_iff_exp_le hq0).2 (hExp12.le.trans hqr)
    have hlog : 0≤Real.log Q := Real.log_nonneg (by linarith)
    have hpos : 0≤0.297*Real.log Q*Q^2 := by positivity
    nlinarith [sq_nonneg (Q-12)]

theorem actual_real_ep3_original (hs : PrincipalSource)
    {q : ℕ} [NeZero q] (hq : 3≤q) (a : ZMod q) (ha : IsUnit a)
    (hGRH : ∀ (d : ℕ) [NeZero d] (η : DirichletCharacter ℂ d),
      d ∣ q → η.IsPrimitive → ∀ ρ, IsNontrivialZeroL η ρ → ρ.re=1/2)
    {x : ℝ} (hx : 2≤x) :
    |psiReal a x-x/(q.totient:ℝ)|<ep3PublishedMain q x+epR1 q := by
  have H := actual_real_ep3_published hs hq a ha hGRH hx
  have HR := uniformR_lt_epR1 hq
  linarith

#print axioms ep1_signed_scalar
#print axioms actual_real_ep1
#print axioms actual_real_ep3_original


-- Integer representatives, including negative a, stay on the same
-- natural prime carrier; no replacement arithmetic progression.
def publicCountIntReal (q : ℕ) [NeZero q] (a : ℤ) (x : ℝ) : ℝ :=
  publicCountReal q (a:ZMod q).val x

theorem publicCountIntReal_literal (q : ℕ) [NeZero q] (a : ℤ) (x : ℝ) :
    publicCountIntReal q a x=
      ∑ n∈Finset.range (⌊x⌋₊+1), if n.Prime ∧ (n:ℤ) ≡ a [ZMOD (q:ℤ)]
        then (1:ℝ) else 0 := by
  classical
  unfold publicCountIntReal publicCountReal
  rw [publicCount_eq_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro n hn
  have he : n%q=(a:ZMod q).val%q ↔ (n:ℤ) ≡ a [ZMOD (q:ℤ)] := by
    rw [← nat_residue_iff q (a:ZMod q).val n,ZMod.natCast_zmod_val]
    rw [← ZMod.intCast_eq_intCast_iff]
    simp only [Int.cast_natCast,eq_comm]
  by_cases hp : n.Prime <;> simp [hp,he]

theorem actual_real_ep1_integer_residue (hs : PrincipalSource)
    {q : ℕ} [NeZero q] (hq : 3≤q) (a : ℤ) (ha : IsUnit (a:ZMod q))
    (hGRH : ∀ (d : ℕ) [NeZero d] (η : DirichletCharacter ℂ d),
      d ∣ q → η.IsPrimitive → ∀ ρ, IsNontrivialZeroL η ρ → ρ.re=1/2)
    {x : ℝ} (hx : (q:ℝ)≤x) :
    |publicCountIntReal q a x-classicalLi x/(q.totient:ℝ)|<ep1Target q x := by
  have hunit : IsUnit ((a:ZMod q).val:ZMod q) := by
    rwa [ZMod.natCast_zmod_val]
  exact actual_real_ep1 hs hq (a:ZMod q).val hunit hGRH hx

#print axioms publicCountIntReal_literal
#print axioms actual_real_ep1_integer_residue


-- Feed the existing public least-prime receiver without changing
-- its epError definition or requiring a new analytic estimate input.
theorem actual_integer_ep3_original (hs : PrincipalSource)
    {q : ℕ} [NeZero q] (hq : 3≤q) (a : ZMod q) (ha : IsUnit a)
    (hGRH : ∀ (d : ℕ) [NeZero d] (η : DirichletCharacter ℂ d),
      d ∣ q → η.IsPrimitive → ∀ ρ, IsNontrivialZeroL η ρ → ρ.re=1/2)
    {x : ℕ} (hx : 2≤x) :
    |psi a x-(x:ℝ)/(q.totient:ℝ)|<epError q x := by
  have H := actual_real_ep3_original hs hq a ha hGRH (show (2:ℝ)≤x by exact_mod_cast hx)
  unfold psiReal at H
  rw [Nat.floor_natCast] at H
  have he : ep3PublishedMain q (x:ℝ)+epR1 q=epError q x := by
    unfold ep3PublishedMain epError
    ring
  rwa [he] at H

theorem actual_prime_exists_of_ep_margin (hs : PrincipalSource)
    {q : ℕ} [NeZero q] (hq : 3≤q) (a : ZMod q) (ha : IsUnit a)
    (hGRH : ∀ (d : ℕ) [NeZero d] (η : DirichletCharacter ℂ d),
      d ∣ q → η.IsPrimitive → ∀ ρ, IsNontrivialZeroL η ρ → ρ.re=1/2)
    {x : ℕ} (hx : 2≤x)
    (hmargin : epError q x+(properSupport a x).card*Real.log x<
      (x:ℝ)/(q.totient:ℝ)) :
    ∃ p : ℕ, p≤x ∧ p.Prime ∧ a=(p:ZMod q) :=
  prime_exists_of_ep_estimate a x hq hx ha (actual_integer_ep3_original hs hq a ha hGRH hx) hmargin

#print axioms actual_integer_ep3_original
#print axioms actual_prime_exists_of_ep_margin

end Dashi.GRHEPPublicEP1Exact
