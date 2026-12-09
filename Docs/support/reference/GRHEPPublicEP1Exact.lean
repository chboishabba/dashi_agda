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
      field_simp [hu0.ne',hus.ne',hul.ne']
      have hs := Real.sq_sqrt hu0.le
      linear_combination (A*(Real.log u)^3)*hs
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

end Dashi.GRHEPPublicEP1Exact
