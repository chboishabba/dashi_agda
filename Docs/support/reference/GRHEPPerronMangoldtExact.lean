import GRHEPPerronKernelExact
import GRHEPExistingAnalyticExact
import GRHEPShiftedWidthMassExact
import GRHEPScalarIntervalExact
import GRHEPFarLeftExact
import GRHEPBoundedHeightExact
import GRHEPContourBandMassExact
import GRHEPNarrowHeightScalarExact
import GRHDirichletWeightedPrimeExact
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Max

/-! Johl Brown / DASHI. Original EP Lemma28 finite-height Dirichlet
series transport. Use the actual twisted von Mangoldt L-series and
the original normalized zeta23 vertical integral; no smoothed proxy.
Mathlib, zeta23/PNT+ and Ernvall-Hytönen–Palojärvi attribution retained.
Source-written; kernel not run. -/
noncomputable section
namespace Dashi.GRHEPPerronMangoldtExact
open Complex Set MeasureTheory Filter Topology Asymptotics Zeta23 Zeta23.ThmE
open Dashi.GRHEPPerronKernelExact Dashi.GRHEPExistingAnalyticExact
open Dashi.GRHDirichletWeightedPrimeExact
open scoped Interval BigOperators ArithmeticFunction LSeries.notation

def coeff {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
    χ (n : ZMod q)*(Λ n:ℂ)

def actualIntegrand {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (x : ℝ) (s : ℂ) : ℂ :=
    (-logDeriv χ.LFunction s)*((x:ℂ)^s/s)

def actualPerron {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (x c T : ℝ) : ℂ :=
    VIntegral' (actualIntegrand χ x) c (-T) T

def summand {q : ℕ} (χ : DirichletCharacter ℂ q)
    (x c : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
    coeff χ n*kernel (Real.log (x/(n:ℝ))) (point c t)

@[simp] theorem coeff_zero {q : ℕ} (χ : DirichletCharacter ℂ q) : coeff χ 0=0 := by
  simp [coeff]

theorem coeff_eq {q : ℕ} (χ : DirichletCharacter ℂ q) :
    coeff χ = (↗χ * ↗Λ) := by
  rfl

theorem coeff_summable {q : ℕ} (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1<s.re) : LSeriesSummable (coeff χ) s := by
  rw [coeff_eq]
  exact DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs

-- Exact same character and same arithmetic coefficient, for every real x>0.
-- At n=0, the LSeries convention and von Mangoldt coefficient both vanish.
theorem summand_eq {q : ℕ} (χ : DirichletCharacter ℂ q)
    {x : ℝ} (hx : 0<x) (c t : ℝ) (n : ℕ) :
    summand χ x c n t =
      LSeries.term (coeff χ) (point c t) n*((x:ℂ)^(point c t)/point c t) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [summand]
  · let s := point c t
    have hnR : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hnC : (n:ℂ)≠0 := by exact_mod_cast hn
    have hxC : (x:ℂ)≠0 := by exact_mod_cast hx.ne'
    have hpow : (x:ℂ)^s/(n:ℂ)^s =
        Complex.exp ((Real.log (x/(n:ℝ)):ℂ)*s) := by
      rw [Complex.cpow_def_of_ne_zero hxC,Complex.cpow_def_of_ne_zero hnC,
        ← Complex.exp_sub,Real.log_div hx.ne' hnR.ne']
      rw [← Complex.ofReal_log hx.le]
      have hlogn : Complex.log (n:ℂ)=(Real.log (n:ℝ):ℂ) := by
        rw [Complex.ofReal_log hnR.le,Complex.ofReal_natCast]
      rw [hlogn]
      push_cast
      congr 1
      ring
    unfold summand kernel
    rw [LSeries.term_of_ne_zero hn]
    change coeff χ n*(Complex.exp ((Real.log (x/(n:ℝ)):ℂ)*s)/s) =
      coeff χ n/(n:ℂ)^s*((x:ℂ)^s/s)
    rw [← hpow]
    ring

theorem summand_continuous {q : ℕ} (χ : DirichletCharacter ℂ q)
    (x : ℝ) {c : ℝ} (hc : 0<c) (n : ℕ) :
    Continuous (summand χ x c n) := by
  unfold summand kernel point
  apply continuous_const.mul
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro t h
  have he := congrArg Complex.re h
  simp at he
  linarith

def majorant {q : ℕ} (χ : DirichletCharacter ℂ q) (x c : ℝ) (n : ℕ) : ℝ :=
    ‖LSeries.term (coeff χ) (c:ℂ) n‖*(x^c/c)

theorem majorant_summable {q : ℕ} (χ : DirichletCharacter ℂ q)
    (x : ℝ) {c : ℝ} (hc : 1<c) : Summable (majorant χ x c) := by
  have h : Summable (LSeries.term (coeff χ) (c:ℂ)) :=
    coeff_summable χ (s:=(c:ℂ)) (by simpa using hc)
  exact h.norm.mul_right _

theorem summand_majorized {q : ℕ} (χ : DirichletCharacter ℂ q)
    {x c : ℝ} (hx : 0<x) (hc : 0<c) (n : ℕ) (t : ℝ) :
    ‖summand χ x c n t‖≤majorant χ x c n := by
  rw [summand_eq χ hx,norm_mul,norm_div,Complex.norm_cpow_eq_rpow_re_of_pos hx,
    point_re]
  have hterm : ‖LSeries.term (coeff χ) (point c t) n‖ =
      ‖LSeries.term (coeff χ) (c:ℂ) n‖ := by
    simp only [LSeries.norm_term_eq,point_re,Complex.ofReal_re]
  rw [hterm]
  unfold majorant
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply div_le_div_of_nonneg_left (Real.rpow_nonneg hx.le _) hc
  simpa [abs_of_pos hc] using Complex.abs_re_le_norm (point c t)

theorem integrand_hasSum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : 1<q) (hp : χ.IsPrimitive) {x c : ℝ} (hx : 0<x) (hc : 1<c) (t : ℝ) :
    HasSum (fun n => summand χ x c n t) (actualIntegrand χ x (point c t)) := by
  have hs : 1<(point c t).re := by simpa using hc
  have h := coeff_summable χ hs
  have he : (fun n => summand χ x c n t) =
      fun n => LSeries.term (coeff χ) (point c t) n*((x:ℂ)^(point c t)/point c t) :=
    funext (summand_eq χ hx c t)
  rw [he,actualIntegrand,perron_integrand_source χ hq hp x hs]
  change HasSum _ ((LSeries (coeff χ) (point c t))*_)
  have hsum : Summable (LSeries.term (coeff χ) (point c t)) := h
  exact hsum.hasSum.mul_right _

-- The actual finite interval, not an infinite vertical integral. Use
-- Mathlib's existing countable dominated-convergence theorem, with a
-- summable constant majorant on the entire finite interval.
theorem actualPerron_hasSum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : 1<q) (hp : χ.IsPrimitive) {x c T : ℝ} (hx : 0<x) (hc : 1<c) :
    HasSum (fun n : ℕ => coeff χ n*perron (Real.log (x/(n:ℝ))) c T)
      (actualPerron χ x c T) := by
  have hc0 : 0<c := by linarith
  have hS := majorant_summable χ x hc
  have hi := intervalIntegral.hasSum_integral_of_dominated_convergence
    (a:=-T) (b:=T) (μ:=volume)
    (F:=summand χ x c) (f:=fun t => actualIntegrand χ x (point c t))
    (fun n _ => majorant χ x c n)
    (fun n => (summand_continuous χ x hc0 n).aestronglyMeasurable)
    (fun n => Eventually.of_forall fun t _ => summand_majorized χ hx hc0 n t)
    (Eventually.of_forall fun _ _ => hS)
    ((continuous_const : Continuous (fun _ : ℝ => ∑' n, majorant χ x c n)).intervalIntegrable)
    (Eventually.of_forall fun t _ => integrand_hasSum χ hq hp hx hc t)
  let k : ℂ := (1/(2*(Real.pi:ℂ)*I))*I
  have H := hi.mul_left k
  have he : (fun n => k*(∫ t in -T..T,summand χ x c n t)) =
      fun n => coeff χ n*perron (Real.log (x/(n:ℝ))) c T := by
    funext n
    unfold summand perron VIntegral' VIntegral k
    rw [intervalIntegral.integral_const_mul]
    simp only [smul_eq_mul]
    ring
  rw [he] at H
  unfold actualPerron VIntegral' VIntegral
  simpa only [k,smul_eq_mul,mul_assoc,point] using H

theorem actualPerron_eq_tsum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : 1<q) (hp : χ.IsPrimitive) {x c T : ℝ} (hx : 0<x) (hc : 1<c) :
    actualPerron χ x c T =
      ∑' n : ℕ, coeff χ n*perron (Real.log (x/(n:ℝ))) c T :=
  (actualPerron_hasSum χ hq hp (T:=T) hx hc).tsum_eq.symm

#print axioms actualPerron_hasSum

-- The step at an integer cutoff is literally the existing charPsiHalf.
theorem step_nat {x n : ℕ} (hx : 0<x) (hn : 0<n) :
    stepWeight (Real.log ((x:ℝ)/(n:ℝ))) =
      if n<x then 1 else if n=x then 1/2 else 0 := by
  have hxR : (0:ℝ)<x := by exact_mod_cast hx
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  rcases lt_trichotomy n x with h | h | h
  · have hR : (n:ℝ)<x := by exact_mod_cast h
    have hl := Real.log_pos ((lt_div_iff₀ hnR).2 (by simpa using hR))
    simp [stepWeight,h,not_lt.mpr hl.le,hl.ne']
  · subst n
    rw [div_self hxR.ne',Real.log_one]
    simp [stepWeight]
  · have hR : (x:ℝ)<n := by exact_mod_cast h
    have hl := Real.log_neg (div_pos hxR hnR)
      ((div_lt_iff₀ hnR).2 (by simpa using hR))
    simp [stepWeight,hl,not_lt.mpr h.le,ne_of_gt h]

theorem step_hasSum_charPsiHalf {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {x : ℕ} (hx : 0<x) :
    HasSum (fun n : ℕ => coeff χ n*stepWeight (Real.log ((x:ℝ)/(n:ℝ))))
      (charPsiHalf χ x) := by
  classical
  have hz : ∀ n ∉ Finset.range (x+1),
      coeff χ n*stepWeight (Real.log ((x:ℝ)/(n:ℝ)))=0 := by
    intro n hn
    have h : x<n := by simp only [Finset.mem_range,not_lt] at hn; omega
    rw [step_nat hx (hx.trans h)]
    simp [not_lt.mpr h.le,ne_of_gt h]
  have hsum := hasSum_sum_of_ne_finset_zero hz
  have he : (∑ n ∈ Finset.range (x+1),
      coeff χ n*stepWeight (Real.log ((x:ℝ)/(n:ℝ))))=charPsiHalf χ x := by
    rw [Finset.sum_range_succ, charPsiHalf, charPsi, twistedWeight, Finset.sum_range_succ]
    have hprefix : (∑ n ∈ Finset.range x,
        coeff χ n*stepWeight (Real.log ((x:ℝ)/(n:ℝ)))) =
        ∑ n ∈ Finset.range x, (Λ n:ℂ)*χ (n:ZMod q) := by
      apply Finset.sum_congr rfl
      intro n hn
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [coeff]
      · rw [step_nat hx (Nat.pos_of_ne_zero hn0)]
        simp [Finset.mem_range.mp hn,coeff,mul_comm]
    rw [hprefix,step_nat hx hx]
    simp [coeff]
    ring
  rwa [he] at hsum

def errorCap {q : ℕ} (χ : DirichletCharacter ℂ q)
    (x : ℕ) (c T : ℝ) (n : ℕ) : ℝ :=
  if n=0 then 0 else if n=x then ‖coeff χ n‖*(c/T) else
    ‖coeff χ n‖*Real.exp (Real.log ((x:ℝ)/(n:ℝ))*c)*
      min 1 (1/(T*|Real.log ((x:ℝ)/(n:ℝ))|))

private theorem exp_ratio {x n : ℝ} (hx : 0<x) (hn : 0<n) (c : ℝ) :
    Real.exp (Real.log (x/n)*c)=x^c/n^c := by
  rw [Real.log_div hx.ne' hn.ne',sub_mul,Real.exp_sub,
    ← Real.rpow_def_of_pos hx,← Real.rpow_def_of_pos hn]

theorem errorCap_nonneg {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℕ)
    {c T : ℝ} (hc : 0<c) (hT : 0<T) (n : ℕ) :
    0≤errorCap χ x c T n := by
  unfold errorCap
  split_ifs <;> positivity

theorem errorCap_summable {q : ℕ} (χ : DirichletCharacter ℂ q)
    {x : ℕ} (hx : 0<x) {c T : ℝ} (hc : 1<c) (hT : 0<T) :
    Summable (errorCap χ x c T) := by
  classical
  have hxR : (0:ℝ)<x := by exact_mod_cast hx
  let f : ℕ → ℝ := fun n => (x:ℝ)^c*‖LSeries.term (coeff χ) (c:ℂ) n‖
  let g : ℕ → ℝ := fun n => if n=x then ‖coeff χ n‖*(c/T) else 0
  have hs : Summable (LSeries.term (coeff χ) (c:ℂ)) :=
    coeff_summable χ (by simpa using hc)
  have hf : Summable f := hs.norm.mul_left _
  have hg : Summable g := by
    apply (hasSum_sum_of_ne_finset_zero (s:={x}) (f:=g) ?_).summable
    intro n hn
    simp [g,show n≠x by simpa using hn]
  apply Summable.of_nonneg_of_le (errorCap_nonneg χ x (by linarith) hT)
    (g:=fun n => f n+g n) _ (hf.add hg)
  intro n
  have hf0 : 0≤f n := by dsimp [f]; positivity
  have hg0 : 0≤g n := by dsimp [g]; split_ifs <;> positivity
  by_cases hn : n=0
  · simpa [errorCap,hn] using add_nonneg hf0 hg0
  by_cases he : n=x
  · simp only [errorCap,if_neg hn,if_pos he,g]
    linarith
  have hnR : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hpos : 0≤‖coeff χ n‖*Real.exp (Real.log ((x:ℝ)/(n:ℝ))*c) := by positivity
  have hmul := mul_le_mul_of_nonneg_left
    (min_le_left (1:ℝ) (1/(T*|Real.log ((x:ℝ)/(n:ℝ))|))) hpos
  have heq : ‖coeff χ n‖*Real.exp (Real.log ((x:ℝ)/(n:ℝ))*c)=f n := by
    unfold f
    rw [exp_ratio hxR hnR,LSeries.norm_term_eq,if_neg hn,Complex.ofReal_re]
    ring
  rw [errorCap,if_neg hn,if_neg he,← heq]
  linarith

theorem term_error_le {q : ℕ} (χ : DirichletCharacter ℂ q)
    {x : ℕ} (hx : 0<x) {c T : ℝ} (hc : 0<c) (hT : 0<T) (n : ℕ) :
    ‖coeff χ n*(perron (Real.log ((x:ℝ)/(n:ℝ))) c T-
      stepWeight (Real.log ((x:ℝ)/(n:ℝ))))‖ ≤ errorCap χ x c T n := by
  by_cases hn : n=0
  · simp [hn,errorCap]
  have hxR : (0:ℝ)<x := by exact_mod_cast hx
  have hnR : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [norm_mul,errorCap,if_neg hn]
  by_cases he : n=x
  · subst n
    rw [if_pos rfl,div_self hxR.ne',Real.log_one]
    exact mul_le_mul_of_nonneg_left (half_weight_error hc hT).le (norm_nonneg _)
  · rw [if_neg he]
    have ha : Real.log ((x:ℝ)/(n:ℝ))≠0 := by
      intro hz
      have hp := div_pos hxR hnR
      have h2 : (x:ℝ)/(n:ℝ)=1 :=
        Real.log_injOn_pos hp (by norm_num) (by simpa using hz)
      have h3 : (x:ℝ)=(n:ℝ) := by
        simpa using (div_eq_iff hnR.ne').1 h2
      exact he (by exact_mod_cast h3.symm)
    have hh := mul_le_mul_of_nonneg_left (sharp_min_error ha hc hT).le (norm_nonneg (coeff χ n))
    convert hh using 1 <;> ring

-- Exact original integer half-cutoff with its actual character coefficient.
-- This is the arithmetic error SERIES before EP's four region estimates.
theorem actual_half_error_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : 1<q) (hp : χ.IsPrimitive) {x : ℕ} (hx : 0<x)
    {c T : ℝ} (hc : 1<c) (hT : 0<T) :
    ‖actualPerron χ x c T-charPsiHalf χ x‖ ≤ ∑' n, errorCap χ x c T n := by
  have hxR : (0:ℝ)<x := by exact_mod_cast hx
  have h1 := actualPerron_hasSum χ hq hp (T:=T) hxR hc
  have h2 := step_hasSum_charPsiHalf χ hx
  have H := h1.sub h2
  simp only [← mul_sub] at H
  have hs := errorCap_summable χ hx hc hT
  have hb := term_error_le χ hx (by linarith : 0<c) hT
  have hn := Summable.of_nonneg_of_le (fun n => norm_nonneg _) hb hs
  rw [← H.tsum_eq]
  exact (norm_tsum_le_tsum_norm hn).trans (Summable.tsum_le_tsum hb hn hs)


-- First region of the original Lemma28. The far region is paid by the
-- existing sharp untwisted Mangoldt norm, rather than a new Euler constant
-- or an independently supplied zeta logarithmic derivative estimate.
def farRegion (x n : ℕ) : Prop :=
    (n:ℝ) ≤ 4*(x:ℝ)/5 ∨ 5*(x:ℝ)/4 ≤ (n:ℝ)

noncomputable instance (x n : ℕ) : Decidable (farRegion x n) :=
  Classical.propDecidable _

theorem far_log_separation {x n : ℕ} (hx : 0<x) (hn : 0<n)
    (hf : farRegion x n) :
    Real.log (5/4) ≤ |Real.log ((x:ℝ)/(n:ℝ))| := by
  have hxR : (0:ℝ)<x := by exact_mod_cast hx
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  rcases hf with hl | hr
  · have hratio : (5/4:ℝ)≤(x:ℝ)/(n:ℝ) :=
      (le_div_iff₀ hnR).2 (by linarith)
    have hlog := Real.log_le_log (by norm_num : (0:ℝ)<5/4) hratio
    exact hlog.trans (le_abs_self _)
  · have hratio : (5/4:ℝ)≤(n:ℝ)/(x:ℝ) :=
      (le_div_iff₀ hxR).2 (by linarith)
    have hlog := Real.log_le_log (by norm_num : (0:ℝ)<5/4) hratio
    have he : Real.log ((n:ℝ)/(x:ℝ)) = -Real.log ((x:ℝ)/(n:ℝ)) := by
      rw [Real.log_div hnR.ne' hxR.ne',Real.log_div hxR.ne' hnR.ne']
      ring
    rw [he] at hlog
    exact hlog.trans (neg_le_abs _)

theorem coeff_term_norm_le {q : ℕ} (χ : DirichletCharacter ℂ q)
    (c : ℝ) (n : ℕ) :
    ‖LSeries.term (coeff χ) (c:ℂ) n‖ ≤
      ‖LSeries.term (fun k => (Λ k:ℂ)) (c:ℂ) n‖ := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term_zero]
  · rw [LSeries.term_of_ne_zero hn,LSeries.term_of_ne_zero hn,
      norm_div,norm_div,coeff,norm_mul]
    apply div_le_div_of_nonneg_right _ (norm_nonneg _)
    simpa using mul_le_mul_of_nonneg_right
      (DirichletCharacter.norm_le_one χ (n:ZMod q))
      (norm_nonneg (Λ n:ℂ))

theorem far_error_le {q : ℕ} (χ : DirichletCharacter ℂ q)
    {x : ℕ} (hx : 0<x) {c T : ℝ} (hT : 0<T) (n : ℕ)
    (hf : farRegion x n) :
    errorCap χ x c T n ≤
      ((x:ℝ)^c/(T*Real.log (5/4))) *
        ‖LSeries.term (fun k => (Λ k:ℂ)) (c:ℂ) n‖ := by
  have hxR : (0:ℝ)<x := by exact_mod_cast hx
  by_cases hn : n=0
  · simp [hn,errorCap,LSeries.term_zero]
  have hnR : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have he : n≠x := by
    intro h; subst n
    rcases hf with h | h <;> linarith
  have hd : 0<Real.log (5/4) := Real.log_pos (by norm_num)
  have hsep := far_log_separation hx (Nat.pos_of_ne_zero hn) hf
  have hmin : min 1 (1/(T*|Real.log ((x:ℝ)/(n:ℝ))|)) ≤
      1/(T*Real.log (5/4)) := by
    apply (min_le_right _ _).trans
    exact div_le_div_of_nonneg_left (by norm_num)
      (mul_pos hT hd) (mul_le_mul_of_nonneg_left hsep hT.le)
  have hterm : ‖coeff χ n‖*Real.exp (Real.log ((x:ℝ)/(n:ℝ))*c) =
      (x:ℝ)^c*‖LSeries.term (coeff χ) (c:ℂ) n‖ := by
    rw [exp_ratio hxR hnR,LSeries.norm_term_eq,if_neg hn,Complex.ofReal_re]
    ring
  rw [errorCap,if_neg hn,if_neg he,hterm]
  calc
    _ ≤ ((x:ℝ)^c*‖LSeries.term (coeff χ) (c:ℂ) n‖)*
        (1/(T*Real.log (5/4))) :=
      mul_le_mul_of_nonneg_left hmin (by positivity)
    _ = ((x:ℝ)^c/(T*Real.log (5/4)))*
        ‖LSeries.term (coeff χ) (c:ℂ) n‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (coeff_term_norm_le χ c n) (by positivity)

theorem far_error_tsum_le {q : ℕ} (χ : DirichletCharacter ℂ q)
    {x : ℕ} (hx : 0<x) {c T : ℝ} (hc : 1<c) (hT : 0<T) :
    (∑' n : ℕ, if farRegion x n then errorCap χ x c T n else 0) ≤
      ((x:ℝ)^c/(T*Real.log (5/4)))*(1/(c-1)) := by
  classical
  let K := (x:ℝ)^c/(T*Real.log (5/4))
  have hd : 0<Real.log (5/4) := Real.log_pos (by norm_num)
  have hK : 0≤K := by dsimp [K]; positivity
  have hm : LSeriesSummable (fun n => (Λ n:ℂ)) (c:ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using hc)
  have hsum : Summable (fun n : ℕ => K*‖LSeries.term
      (fun k => (Λ k:ℂ)) (c:ℂ) n‖) := hm.norm.mul_left _
  have hle : ∀ n : ℕ, (if farRegion x n then errorCap χ x c T n else 0) ≤
      K*‖LSeries.term (fun k => (Λ k:ℂ)) (c:ℂ) n‖ := by
    intro n
    split_ifs with h
    · exact far_error_le χ hx hT n h
    · positivity
  have hn : ∀ n : ℕ, 0≤(if farRegion x n then errorCap χ x c T n else 0) := by
    intro n
    split_ifs
    · exact errorCap_nonneg χ x (by linarith) hT n
    · exact le_rfl
  have hs := Summable.of_nonneg_of_le hn hle hsum
  calc
    _ ≤ ∑' n : ℕ, K*‖LSeries.term (fun k => (Λ k:ℂ)) (c:ℂ) n‖ :=
      Summable.tsum_le_tsum hle hs hsum
    _ = K*(∑' n : ℕ, ‖LSeries.term (fun k => (Λ k:ℂ)) (c:ℂ) n‖) :=
      tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Dashi.GRHEPShiftedWidthMassExact.mangoldt_norm_sharp hc) hK

theorem far_error_original_line {q : ℕ} (χ : DirichletCharacter ℂ q)
    {x : ℕ} (hx : 2≤x) {T : ℝ} (hT : 0<T) :
    (∑' n : ℕ, if farRegion x n then
      errorCap χ x (1+1/Real.log x) T n else 0) ≤
      Real.exp 1*(x:ℝ)*Real.log x/(T*Real.log (5/4)) := by
  have hxR : (1:ℝ)<x := by exact_mod_cast (show 1<x by omega)
  have hl : 0<Real.log (x:ℝ) := Real.log_pos hxR
  have hc : 1<1+1/Real.log (x:ℝ) := by positivity
  have H := far_error_tsum_le χ (show 0<x by omega) hc hT
  have hp : (x:ℝ)^(1+1/Real.log (x:ℝ)) = Real.exp 1*(x:ℝ) := by
    rw [Real.rpow_def_of_pos (by linarith : 0<(x:ℝ))]
    have he : Real.log (x:ℝ)*(1+1/Real.log (x:ℝ)) =
        1+Real.log (x:ℝ) := by field_simp [hl.ne'] <;> ring
    rw [he,Real.exp_add,Real.exp_log (by linarith : 0<(x:ℝ))]
  rw [hp] at H
  have he : 1+1/Real.log (x:ℝ)-1=1/Real.log (x:ℝ) := by ring
  rw [he,one_div_one_div] at H
  convert H using 1 <;> ring

#print axioms far_error_original_line


-- The literal integer cutoff has five mutually exclusive pieces:
-- far, diagonal, central off-diagonal, upper shoulder, lower shoulder.
-- Keep the original EP endpoints; no enlargement or shifted cutoff.
def centralRegion (x n : ℕ) : Prop :=
  ¬farRegion x n ∧ n≠x ∧
    (x:ℝ)-Real.sqrt x/5 < (n:ℝ) ∧ (n:ℝ)<(x:ℝ)+Real.sqrt x/4

def upperRegion (x n : ℕ) : Prop :=
  ¬farRegion x n ∧ (x:ℝ)+Real.sqrt x/4 ≤ (n:ℝ)

def lowerRegion (x n : ℕ) : Prop :=
  ¬farRegion x n ∧ (n:ℝ) ≤ (x:ℝ)-Real.sqrt x/5

noncomputable instance (x n : ℕ) : Decidable (centralRegion x n) :=
  Classical.propDecidable _
noncomputable instance (x n : ℕ) : Decidable (upperRegion x n) :=
  Classical.propDecidable _
noncomputable instance (x n : ℕ) : Decidable (lowerRegion x n) :=
  Classical.propDecidable _

theorem diagonal_not_far {x : ℕ} (hx : 0<x) : ¬farRegion x x := by
  have hxR : (0:ℝ)<x := by exact_mod_cast hx
  intro h
  rcases h with h | h <;> linarith

theorem region_partition {x : ℕ} (hx : 0<x) (n : ℕ) :
    (if farRegion x n then (1:ℕ) else 0) +
    (if n=x then 1 else 0) +
    (if centralRegion x n then 1 else 0) +
    (if upperRegion x n then 1 else 0) +
    (if lowerRegion x n then 1 else 0) = 1 := by
  classical
  have hxR : (0:ℝ)<x := by exact_mod_cast hx
  have hs := Real.sqrt_pos.2 hxR
  by_cases hf : farRegion x n
  · have hne : n≠x := by
      intro h; subst n
      exact diagonal_not_far hx hf
    simp [hf,hne,centralRegion,upperRegion,lowerRegion]
  by_cases hd : n=x
  · subst n
    have hu : ¬(x:ℝ)+Real.sqrt x/4 ≤ (x:ℝ) := by linarith
    have hl : ¬(x:ℝ) ≤ (x:ℝ)-Real.sqrt x/5 := by linarith
    simp [hf,centralRegion,upperRegion,lowerRegion,hu,hl]
  by_cases hu : (x:ℝ)+Real.sqrt x/4 ≤ (n:ℝ)
  · have hl : ¬(n:ℝ) ≤ (x:ℝ)-Real.sqrt x/5 := by linarith
    simp [hf,hd,centralRegion,upperRegion,lowerRegion,hu,hl,not_lt.mpr hu]
  by_cases hl : (n:ℝ) ≤ (x:ℝ)-Real.sqrt x/5
  · simp [hf,hd,centralRegion,upperRegion,lowerRegion,hu,hl,not_lt.mpr hl]
  · simp [hf,hd,centralRegion,upperRegion,lowerRegion,hu,hl,
      lt_of_not_ge hu,lt_of_not_ge hl]

theorem coeff_norm_le_log {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖coeff χ n‖ ≤ Real.log (n:ℝ) := by
  rw [coeff,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  calc
    _ ≤ 1*Λ n := mul_le_mul_of_nonneg_right
      (DirichletCharacter.norm_le_one χ (n:ZMod q))
      ArithmeticFunction.vonMangoldt_nonneg
    _ ≤ _ := by simpa using (ArithmeticFunction.vonMangoldt_le_log (n:=n))

-- Convert the original exponential address without losing the x/n base.
theorem error_off_diagonal {q : ℕ} (χ : DirichletCharacter ℂ q)
    {x n : ℕ} (hx : 0<x) (hn : 0<n) (hne : n≠x) (c T : ℝ) :
    errorCap χ x c T n =
      ‖coeff χ n‖*((x:ℝ)/(n:ℝ))^c*
        min 1 (1/(T*|Real.log ((x:ℝ)/(n:ℝ))|)) := by
  have hxR : (0:ℝ)<x := by exact_mod_cast hx
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  rw [errorCap,if_neg hn.ne',if_neg hne,
    Real.rpow_def_of_pos (div_pos hxR hnR)]

-- Two directions of the same elementary logarithmic tangent bound.
theorem upper_log_distance {x n : ℝ} (hx : 0<x) (hn : x<n) :
    (n-x)/n ≤ |Real.log (x/n)| := by
  have hn0 : 0<n := hx.trans hn
  have h := Real.log_le_sub_one_of_pos (div_pos hx hn0)
  have he : (n-x)/n=1-x/n := by ring
  rw [he]
  exact (show 1-x/n ≤ -Real.log (x/n) by linarith).trans (neg_le_abs _)

theorem lower_log_distance {x n : ℝ} (hn : 0<n) (hx : n<x) :
    (x-n)/x ≤ |Real.log (x/n)| := by
  have hx0 : 0<x := hn.trans hx
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hx0 hn)
  rw [inv_div] at h
  have he : (x-n)/x=1-n/x := by ring
  rw [he]
  exact h.trans (le_abs_self _)

private theorem reciprocal_min_le {T d l : ℝ} (hT : 0<T)
    (hd : 0<d) (h : d≤l) :
    min 1 (1/(T*l)) ≤ 1/(T*d) :=
  (min_le_right _ _).trans (div_le_div_of_nonneg_left (by norm_num)
    (mul_pos hT hd) (mul_le_mul_of_nonneg_left h hT.le))

theorem upper_error_point {q : ℕ} (χ : DirichletCharacter ℂ q)
    {x n : ℕ} (hx : 0<x) {c T : ℝ} (hc : 1≤c) (hT : 0<T)
    (hr : upperRegion x n) :
    errorCap χ x c T n ≤
      (x:ℝ)*Real.log (5*(x:ℝ)/4)/(T*((n:ℝ)-(x:ℝ))) := by
  have hxR : (0:ℝ)<x := by exact_mod_cast hx
  have hs := Real.sqrt_pos.2 hxR
  have hxn : (x:ℝ)<n := by have h := hr.2; linarith
  have hnR : (0:ℝ)<n := hxR.trans hxn
  have hn : 0<n := by exact_mod_cast hnR
  have hne : n≠x := by intro h; subst n; exact (lt_irrefl _ hxn)
  have hfar : (n:ℝ)<5*(x:ℝ)/4 := by
    exact lt_of_not_ge (fun h => hr.1 (Or.inr h))
  have hlog := Real.log_le_log hnR hfar.le
  have hcoef := (coeff_norm_le_log χ n).trans hlog
  have hbase : (x:ℝ)/(n:ℝ)≤1 := (div_le_one hnR).2 hxn.le
  have hp := Real.rpow_le_self_of_le_one (div_nonneg hxR.le hnR.le) hbase hc
  have hgap : 0<(n:ℝ)-(x:ℝ) := sub_pos.mpr hxn
  have hmin := reciprocal_min_le hT (div_pos hgap hnR)
    (upper_log_distance hxR hxn)
  have hmin0 : 0≤min 1 (1/(T*|Real.log ((x:ℝ)/(n:ℝ))|)) := by positivity
  rw [error_off_diagonal χ hx hn hne]
  calc
    _ ≤ (Real.log (5*(x:ℝ)/4)*((x:ℝ)/(n:ℝ)))*
          min 1 (1/(T*|Real.log ((x:ℝ)/(n:ℝ))|)) := by
      apply mul_le_mul_of_nonneg_right _ hmin0
      exact mul_le_mul hcoef hp (by positivity) ((norm_nonneg _).trans hcoef)
    _ ≤ (Real.log (5*(x:ℝ)/4)*((x:ℝ)/(n:ℝ)))*
          (1/(T*(((n:ℝ)-(x:ℝ))/(n:ℝ)))) :=
      mul_le_mul_of_nonneg_left hmin (mul_nonneg ((norm_nonneg _).trans hcoef) (by positivity))
    _ = _ := by field_simp [hnR.ne',hT.ne',hgap.ne'] <;> ring

theorem lower_error_point {q : ℕ} (χ : DirichletCharacter ℂ q)
    {x n : ℕ} (hx : 0<x) {c T : ℝ} (hc : 1≤c) (hT : 0<T)
    (hr : lowerRegion x n) :
    errorCap χ x c T n ≤
      (5/4:ℝ)^c*(x:ℝ)*Real.log (x:ℝ)/(T*((x:ℝ)-(n:ℝ))) := by
  have hxR : (0:ℝ)<x := by exact_mod_cast hx
  have hs := Real.sqrt_pos.2 hxR
  have hnx : (n:ℝ)<x := by have h := hr.2; linarith
  have hfar : 4*(x:ℝ)/5 < (n:ℝ) := lt_of_not_ge (fun h => hr.1 (Or.inl h))
  have hnR : (0:ℝ)<n := by linarith
  have hn : 0<n := by exact_mod_cast hnR
  have hne : n≠x := by intro h; subst n; exact (lt_irrefl _ hnx)
  have hcoef := (coeff_norm_le_log χ n).trans (Real.log_le_log hnR hnx.le)
  have hbase : (x:ℝ)/(n:ℝ)≤5/4 := (div_le_iff₀ hnR).2 (by linarith)
  have hp := Real.rpow_le_rpow (div_nonneg hxR.le hnR.le) hbase (by linarith : 0≤c)
  have hgap : 0<(x:ℝ)-(n:ℝ) := sub_pos.mpr hnx
  have hmin := reciprocal_min_le hT (div_pos hgap hxR)
    (lower_log_distance hnR hnx)
  have hmin0 : 0≤min 1 (1/(T*|Real.log ((x:ℝ)/(n:ℝ))|)) := by positivity
  rw [error_off_diagonal χ hx hn hne]
  calc
    _ ≤ (Real.log (x:ℝ)*(5/4:ℝ)^c)*
          min 1 (1/(T*|Real.log ((x:ℝ)/(n:ℝ))|)) := by
      apply mul_le_mul_of_nonneg_right _ hmin0
      exact mul_le_mul hcoef hp (by positivity) ((norm_nonneg _).trans hcoef)
    _ ≤ (Real.log (x:ℝ)*(5/4:ℝ)^c)*
          (1/(T*(((x:ℝ)-(n:ℝ))/(x:ℝ)))) :=
      mul_le_mul_of_nonneg_left hmin (mul_nonneg ((norm_nonneg _).trans hcoef) (by positivity))
    _ = _ := by field_simp [hxR.ne',hT.ne',hgap.ne'] <;> ring

theorem central_error_point {q : ℕ} (χ : DirichletCharacter ℂ q)
    {x n : ℕ} (hx : 0<x) {c T : ℝ} (hc : 1≤c)
    (hr : centralRegion x n) :
    errorCap χ x c T n ≤
      Real.log ((x:ℝ)+Real.sqrt x/4)*
        ((x:ℝ)/((x:ℝ)-Real.sqrt x/5))^c := by
  have hxR : (0:ℝ)<x := by exact_mod_cast hx
  have hx1 : (1:ℝ)≤x := by exact_mod_cast hx
  have hsq := Real.sq_sqrt hxR.le
  have hs := Real.sqrt_nonneg (x:ℝ)
  have hsx : Real.sqrt x≤(x:ℝ) := by nlinarith
  have hd : 0<(x:ℝ)-Real.sqrt x/5 := by linarith
  have hnR : (0:ℝ)<n := hd.trans hr.2.2.1
  have hn : 0<n := by exact_mod_cast hnR
  have hcoef := (coeff_norm_le_log χ n).trans
    (Real.log_le_log hnR hr.2.2.2.le)
  have hp : ((x:ℝ)/(n:ℝ))^c ≤ ((x:ℝ)/((x:ℝ)-Real.sqrt x/5))^c :=
    Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_left hxR.le hd hr.2.2.1.le) (by linarith)
  have hA : 0≤Real.log ((x:ℝ)+Real.sqrt x/4) := (norm_nonneg _).trans hcoef
  rw [error_off_diagonal χ hx hn hr.2.1]
  calc
    _ ≤ ‖coeff χ n‖*((x:ℝ)/(n:ℝ))^c*1 :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
    _ ≤ _ := by
      rw [mul_one]
      exact mul_le_mul hcoef hp (by positivity) hA

theorem diagonal_error_original_line {q : ℕ} (χ : DirichletCharacter ℂ q)
    {x : ℕ} (hx : 2≤x) {T : ℝ} (hT : 0<T) :
    errorCap χ x (1+1/Real.log x) T x ≤ (Real.log x+1)/T := by
  have hx0 : x≠0 := by omega
  have hxR : (1:ℝ)<x := by exact_mod_cast (show 1<x by omega)
  have hl : 0<Real.log (x:ℝ) := Real.log_pos hxR
  rw [errorCap,if_neg hx0,if_pos rfl]
  calc
    _ ≤ Real.log (x:ℝ)*((1+1/Real.log (x:ℝ))/T) :=
      mul_le_mul_of_nonneg_right (coeff_norm_le_log χ x) (by positivity)
    _ = _ := by field_simp [hl.ne',hT.ne'] <;> ring

-- Discrete harmonic telescope for the actual integer shoulder distances.
-- Sum 1/(m+j+1) <= log((m+N)/m), m>0. The first included
-- reciprocal is treated separately, as in the original EP proof.
theorem harmonic_tail_log (m N : ℕ) (hm : 0<m) :
    (∑ j ∈ Finset.range N, 1/((m:ℝ)+j+1)) ≤
      Real.log ((m:ℝ)+N)-Real.log (m:ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hmR : (0:ℝ)<m := by exact_mod_cast hm
    let u : ℝ := (m:ℝ)+N
    have hu : 0<u := by dsimp [u]; positivity
    have h := Real.one_sub_inv_le_log_of_pos (div_pos (show 0<u+1 by linarith) hu)
    rw [inv_div,Real.log_div (by linarith : u+1≠0) hu.ne'] at h
    have he : 1-u/(u+1)=1/(u+1) := by
      field_simp [show u+1≠0 by linarith] <;> ring
    rw [he] at h
    push_cast
    change (∑ j ∈ Finset.range N, 1/((m:ℝ)+j+1))+1/(u+1) ≤
      Real.log (u+1)-Real.log (m:ℝ)
    change (∑ j ∈ Finset.range N, 1/((m:ℝ)+j+1))≤
      Real.log u-Real.log (m:ℝ) at ih
    linarith

theorem harmonic_block_log (m N : ℕ) (hm : 0<m) :
    (∑ j ∈ Finset.range (N+1), 1/((m:ℝ)+j)) ≤
      1/(m:ℝ)+Real.log ((m:ℝ)+N)-Real.log (m:ℝ) := by
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero,add_zero,Nat.cast_succ]
  have h := harmonic_tail_log m N hm
  simp only [add_assoc] at h ⊢
  linarith

#print axioms region_partition
#print axioms upper_error_point
#print axioms lower_error_point
#print axioms central_error_point
#print axioms diagonal_error_original_line
#print axioms harmonic_block_log


-- Same harmonic bound for an arbitrary nonempty finite subset of a
-- real window. Integer distances are obtained by the literal n-x or
-- x-n reindexing; no assumption of aligned real endpoints.
theorem harmonic_window_log (S : Finset ℕ) {u v : ℝ}
    (hu : 0<u) (huv : u≤v)
    (hS : ∀ k ∈ S, u≤(k:ℝ) ∧ (k:ℝ)≤v) :
    (∑ k ∈ S, 1/(k:ℝ)) ≤ 1/u+Real.log (v/u) := by
  classical
  by_cases hne : S.Nonempty
  · let m := S.min' hne
    let M := S.max' hne
    have hmS : m∈S := Finset.min'_mem _ _
    have hMS : M∈S := Finset.max'_mem _ _
    have hmM : m≤M := Finset.min'_le S M hMS
    have hmR : 0<(m:ℝ) := hu.trans_le (hS m hmS).1
    have hm : 0<m := by exact_mod_cast hmR
    have hMR : 0<(M:ℝ) := hmR.trans_le (by exact_mod_cast hmM)
    have hsub : S ⊆ Finset.Ico m (M+1) := by
      intro k hk
      exact Finset.mem_Ico.mpr ⟨Finset.min'_le S k hk,
        Nat.lt_succ_of_le (Finset.le_max' S k hk)⟩
    have hsum : (∑ k∈S, 1/(k:ℝ)) ≤ ∑ k∈Finset.Ico m (M+1), 1/(k:ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => by positivity)
    have hblock := harmonic_block_log m (M-m) hm
    have hN : M+1-m = M-m+1 := by omega
    have hcast : (m:ℝ)+(↑(M-m):ℝ) = (M:ℝ) := by
      rw [Nat.cast_sub hmM]; ring
    rw [Finset.sum_Ico_eq_sum_range,hN] at hsum
    push_cast at hsum
    rw [hcast] at hblock
    have hlo := Real.log_le_log hu (hS m hmS).1
    have hhi := Real.log_le_log hMR (hS M hMS).2
    have hrec := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤1) hu (hS m hmS).1
    rw [Real.log_div (hu.trans_le huv).ne' hu.ne']
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne,Finset.sum_empty]
    have hlog : 0≤Real.log (v/u) := Real.log_nonneg ((le_div_iff₀ hu).2 (by simpa using huv))
    positivity

-- Central cardinality bound on the actual finite set of integer points.
theorem integer_window_card (S : Finset ℕ) {l r : ℝ} (hlr : l≤r)
    (hS : ∀ k ∈ S, l≤(k:ℝ) ∧ (k:ℝ)≤r) :
    (S.card:ℝ)≤r-l+1 := by
  classical
  by_cases hne : S.Nonempty
  · let m := S.min' hne
    let M := S.max' hne
    have hmS : m∈S := Finset.min'_mem _ _
    have hMS : M∈S := Finset.max'_mem _ _
    have hmM : m≤M := Finset.min'_le S M hMS
    have hs : S ⊆ Finset.Icc m M := by
      intro k hk
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le S k hk,Finset.le_max' S k hk⟩
    have hcard := Finset.card_le_card hs
    rw [Nat.card_Icc] at hcard
    have hR : (S.card:ℝ)≤(M:ℝ)+1-(m:ℝ) := by
      have h := (show (S.card:ℝ)≤(↑(M+1-m):ℝ) by exact_mod_cast hcard)
      rw [Nat.cast_sub (by omega : m≤M+1),Nat.cast_add,Nat.cast_one] at h
      exact h
    linarith [(hS m hmS).1,(hS M hMS).2]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [hne]
    linarith

-- Finite sum partition is produced on the original natural carrier.
theorem error_partition_point {q : ℕ} (χ : DirichletCharacter ℂ q)
    {x : ℕ} (hx : 0<x) (c T : ℝ) (n : ℕ) :
    errorCap χ x c T n =
      (if farRegion x n then errorCap χ x c T n else 0)+
      (if n=x then errorCap χ x c T n else 0)+
      (if centralRegion x n then errorCap χ x c T n else 0)+
      (if upperRegion x n then errorCap χ x c T n else 0)+
      (if lowerRegion x n then errorCap χ x c T n else 0) := by
  have h := region_partition hx n
  split_ifs at h ⊢ <;> simp_all

-- No change of residue coefficient or character; only remove the
-- double-pole principal part at zero.
def originCorrected {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (x : ℝ) (m : ℕ) (s : ℂ) : ℂ :=
  actualIntegrand χ x s+(m:ℂ)/s^2

theorem originCorrected_eq_local {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (x : ℝ) (m : ℕ)
    (s b R : ℂ) (hs : s≠0)
    (hF : logDeriv χ.LFunction s=(m:ℂ)/s+b+s*R) :
    originCorrected χ x m s =
      -(m:ℂ)*(((x:ℂ)^s-1)/s^2)-
      b*((x:ℂ)^s/s)-R*(x:ℂ)^s := by
  rw [originCorrected,actualIntegrand,hF]
  field_simp [hs] <;> ring

-- Exact subtraction identity after isolating the known first-order
-- Taylor coefficient. The right side is bounded if the ordinary
-- second-order exponential and first-order Laurent remainders are.
theorem originCorrected_remainder {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (x : ℝ) (m : ℕ)
    (s b R L E : ℂ) (hs : s≠0)
    (hF : logDeriv χ.LFunction s=(m:ℂ)/s+b+s*R)
    (hE : (x:ℂ)^s=1+L*s+s^2*E) :
    originCorrected χ x m s-(-(b+(m:ℂ)*L))/s =
      -(m:ℂ)*E-b*(L+s*E)-R*(x:ℂ)^s := by
  rw [originCorrected_eq_local χ x m s b R hs hF]
  rw [hE]
  field_simp [hs] <;> ring

#print axioms harmonic_window_log
#print axioms integer_window_card
#print axioms error_partition_point
#print axioms originCorrected_remainder


-- Original rectangle owner, using the explicit primitive -m/s on
-- each oriented edge. Interior singularity does not invalidate the
-- endpoint telescoping identity.
private theorem originPole_h (m : ℕ) (l r t : ℝ) (ht : t≠0) :
    HIntegral (fun s : ℂ => (m:ℂ)/s^2) l r t =
      -(m:ℂ)/point r t- (-(m:ℂ)/point l t) := by
  have hn (u : ℝ) : point u t≠0 := by
    intro h
    exact ht (by simpa using congrArg Complex.im h)
  have hd (u : ℝ) :
      HasDerivAt (fun v : ℝ => -(m:ℂ)/point v t)
        ((m:ℂ)/(point u t)^2) u := by
    have h0 : HasDerivAt (fun v : ℝ => (v:ℂ)) (1:ℂ) u := by
      simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one] using
        (Complex.ofRealCLM.hasDerivAt (x:=u))
    have h1 := h0.add_const ((t:ℂ)*I)
    have h2 := (hasDerivAt_const u (-(m:ℂ))).div h1 (hn u)
    convert h2 using 1 <;> simp [point] <;> ring
  have hcont : Continuous (fun u : ℝ => (m:ℂ)/(point u t)^2) := by
    apply continuous_const.div (by unfold point; fun_prop)
    intro u
    exact pow_ne_zero _ (hn u)
  unfold HIntegral
  change (∫ u in l..r, (m:ℂ)/(point u t)^2) = _
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => hd u) hcont.intervalIntegrable

private theorem originPole_v (m : ℕ) (c l r : ℝ) (hc : c≠0) :
    VIntegral (fun s : ℂ => (m:ℂ)/s^2) c l r =
      -(m:ℂ)/point c r- (-(m:ℂ)/point c l) := by
  have hn (u : ℝ) : point c u≠0 := by
    intro h
    exact hc (by simpa using congrArg Complex.re h)
  have hd (u : ℝ) :
      HasDerivAt (fun v : ℝ => -(m:ℂ)/point c v)
        (I*((m:ℂ)/(point c u)^2)) u := by
    have h0 : HasDerivAt (fun v : ℝ => (v:ℂ)) (1:ℂ) u := by
      simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one] using
        (Complex.ofRealCLM.hasDerivAt (x:=u))
    have h1 := (h0.mul_const I).const_add (c:ℂ)
    have h2 := (hasDerivAt_const u (-(m:ℂ))).div h1 (hn u)
    convert h2 using 1 <;> simp [point] <;> ring
  have hcont : Continuous (fun u : ℝ => (m:ℂ)/(point c u)^2) := by
    apply continuous_const.div (by unfold point; fun_prop)
    intro u
    exact pow_ne_zero _ (hn u)
  unfold VIntegral
  change I*(∫ u in l..r, (m:ℂ)/(point c u)^2) = _
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => hd u) (continuous_const.mul hcont).intervalIntegrable

theorem originPole_rectangle_zero (m : ℕ) (l r h₁ h₂ : ℝ)
    (hl : l≠0) (hr : r≠0) (h1 : h₁≠0) (h2 : h₂≠0) :
    RectangleIntegral' (fun s : ℂ => (m:ℂ)/s^2)
      (point l h₁) (point r h₂) = 0 := by
  unfold RectangleIntegral'
  rw [RectangleIntegral]
  simp only [point_re,point_im]
  rw [originPole_h m l r h₁ h1,originPole_h m l r h₂ h2,
    originPole_v m r h₁ h₂ hr,originPole_v m l h₁ h₂ hl]
  have h : -(m:ℂ)/point r h₁ - (-(m:ℂ)/point l h₁) -
      (-(m:ℂ)/point r h₂ - (-(m:ℂ)/point l h₂)) +
      (-(m:ℂ)/point r h₂ - (-(m:ℂ)/point r h₁)) -
      (-(m:ℂ)/point l h₂ - (-(m:ℂ)/point l h₁)) = 0 := by ring
  rw [h,smul_zero]

theorem originPole_border_integrable (m : ℕ) (l r h₁ h₂ : ℝ)
    (hl : l≠0) (hr : r≠0) (h1 : h₁≠0) (h2 : h₂≠0) :
    RectangleBorderIntegrable (fun s : ℂ => (m:ℂ)/s^2)
      (point l h₁) (point r h₂) := by
  have hH (t : ℝ) (ht : t≠0) :
      Continuous (fun u : ℝ => (m:ℂ)/(point u t)^2) := by
    apply continuous_const.div (by unfold point; fun_prop)
    intro u
    apply pow_ne_zero
    intro h
    exact ht (by simpa using congrArg Complex.im h)
  have hV (c : ℝ) (hc : c≠0) :
      Continuous (fun u : ℝ => (m:ℂ)/(point c u)^2) := by
    apply continuous_const.div (by unfold point; fun_prop)
    intro u
    apply pow_ne_zero
    intro h
    exact hc (by simpa using congrArg Complex.re h)
  unfold RectangleBorderIntegrable
  simp only [point_re,point_im]
  exact ⟨(hH h₁ h1).intervalIntegrable,(hH h₂ h2).intervalIntegrable,
    (hV r hr).intervalIntegrable,(hV l hl).intervalIntegrable⟩

theorem originCorrected_rectangle_eq {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (x : ℝ) (m : ℕ) (l r h₁ h₂ : ℝ)
    (hl : l≠0) (hr : r≠0) (h1 : h₁≠0) (h2 : h₂≠0)
    (hG : RectangleBorderIntegrable (actualIntegrand χ x)
      (point l h₁) (point r h₂)) :
    RectangleIntegral' (originCorrected χ x m) (point l h₁) (point r h₂) =
      RectangleIntegral' (actualIntegrand χ x) (point l h₁) (point r h₂) := by
  have hI := originPole_border_integrable m l r h₁ h₂ hl hr h1 h2
  have hz := originPole_rectangle_zero m l r h₁ h₂ hl hr h1 h2
  have h := hG.add hI
  unfold RectangleIntegral' at hz ⊢
  change (1/(2*(Real.pi:ℂ)*I)) •
      RectangleIntegral (actualIntegrand χ x + (fun s : ℂ => (m:ℂ)/s^2))
        (point l h₁) (point r h₂) = _
  rw [h,smul_add,hz,add_zero]

-- Specialize the existing zeta23 finite simple-pole receiver. Local
-- bounded remainders are still hypotheses here: the next attachment
-- is the actual L-function zero-order and origin Taylor producers,
-- not a second residue theorem.
theorem actual_rectangle_residues {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (x : ℝ) (m : ℕ) (l r h₁ h₂ : ℝ)
    (hl : l≠0) (hr : r≠0) (h1 : h₁≠0) (h2 : h₂≠0)
    (hlr : l≤r) (hh : h₁≤h₂)
    (S : Finset ℂ) (A : ℂ → ℂ)
    (hG : RectangleBorderIntegrable (actualIntegrand χ x)
      (point l h₁) (point r h₂))
    (hint : ∀ p∈S, Rectangle (point l h₁) (point r h₂) ∈ 𝓝 p)
    (hholo : HolomorphicOn (originCorrected χ x m)
      (Rectangle (point l h₁) (point r h₂) \ (S:Set ℂ)))
    (hnear : ∀ p∈S, (originCorrected χ x m - fun s => A p/(s-p))
      =O[𝓝[≠] p] (1:ℂ → ℂ)) :
    RectangleIntegral' (actualIntegrand χ x) (point l h₁) (point r h₂) =
      ∑ p ∈ S, A p := by
  rw [← originCorrected_rectangle_eq χ x m l r h₁ h₂ hl hr h1 h2 hG]
  exact Zeta23.Analytic.residueTheorem_finset
    (by simpa using hlr) (by simpa using hh) S A hint hholo hnear

#print axioms originPole_rectangle_zero
#print axioms originCorrected_rectangle_eq
#print axioms actual_rectangle_residues


-- Finite source support for each of the three non-far, non-diagonal
-- pieces. Restriction is on the same original natural cutoff.
def regionSet (x : ℕ) (P : ℕ → Prop) [DecidablePred P] : Finset ℕ :=
  (Finset.range (2*x)).filter P

theorem not_far_support {x n : ℕ} (hx : 0<x)
    (h : ¬farRegion x n) : n<2*x := by
  have hxR : (0:ℝ)<x := by exact_mod_cast hx
  have hn : (n:ℝ)<5*(x:ℝ)/4 := lt_of_not_ge (fun hn => h (Or.inr hn))
  have hn' : (n:ℝ)<2*(x:ℝ) := by linarith
  exact_mod_cast hn'

theorem region_tsum_eq_finite {q : ℕ} (χ : DirichletCharacter ℂ q)
    {x : ℕ} (hx : 0<x) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ n, P n → ¬farRegion x n) (c T : ℝ) :
    (∑' n : ℕ, if P n then errorCap χ x c T n else 0) =
      ∑ n ∈ regionSet x P, errorCap χ x c T n := by
  classical
  have hz : ∀ n ∉ regionSet x P,
      (if P n then errorCap χ x c T n else 0)=0 := by
    intro n hn
    have h : ¬P n := by
      intro hp
      apply hn
      simp [regionSet,not_far_support hx (hP n hp),hp]
    simp [h]
  have H := hasSum_sum_of_ne_finset_zero hz
  have he : (∑ n ∈ regionSet x P,
      if P n then errorCap χ x c T n else 0) =
      ∑ n ∈ regionSet x P, errorCap χ x c T n := by
    apply Finset.sum_congr rfl
    intro n hn
    have hp : P n := (Finset.mem_filter.mp hn).2
    simp [hp]
  exact H.tsum_eq.trans he

theorem central_finite_budget {q : ℕ} (χ : DirichletCharacter ℂ q)
    {x : ℕ} (hx : 0<x) {c T : ℝ} (hc : 1≤c) :
    (∑' n : ℕ, if centralRegion x n then errorCap χ x c T n else 0) ≤
      (9/20*Real.sqrt x+1)*Real.log ((x:ℝ)+Real.sqrt x/4)*
        ((x:ℝ)/((x:ℝ)-Real.sqrt x/5))^c := by
  classical
  let S := regionSet x (centralRegion x)
  rw [region_tsum_eq_finite χ hx (centralRegion x) (fun n h => h.1)]
  change (∑ n ∈ S, errorCap χ x c T n) ≤ _
  have hmem : ∀ n∈S, centralRegion x n :=
    fun n hn => (Finset.mem_filter.mp hn).2
  have hs := Real.sqrt_nonneg (x:ℝ)
  have hcard := integer_window_card S
    (l:=(x:ℝ)-Real.sqrt x/5) (r:=(x:ℝ)+Real.sqrt x/4)
    (by linarith) (fun n hn => ⟨(hmem n hn).2.2.1.le,(hmem n hn).2.2.2.le⟩)
  let K := Real.log ((x:ℝ)+Real.sqrt x/4)*
        ((x:ℝ)/((x:ℝ)-Real.sqrt x/5))^c
  have hx1 : (1:ℝ)≤x := by exact_mod_cast hx
  have hK : 0≤K := by
    apply mul_nonneg (Real.log_nonneg (by linarith)) (Real.rpow_nonneg _ _)
  calc
    _ ≤ ∑ n ∈ S, K := Finset.sum_le_sum
      (fun n hn => central_error_point χ hx hc (hmem n hn))
    _ = (S.card:ℝ)*K := by simp
    _ ≤ (9/20*Real.sqrt x+1)*K :=
      mul_le_mul_of_nonneg_right (by linarith) hK
    _ = _ := by dsimp [K]; ring

-- Both shoulders use the same actual finite harmonic receiver,
-- with opposite distance maps. No approximate lattice cardinality.
private theorem shoulder_upper_harmonic (x : ℕ) (hx : 0<x) :
    (∑ n ∈ regionSet x (upperRegion x), 1/((n:ℝ)-(x:ℝ))) ≤
      4/Real.sqrt x+Real.log x/2 := by
  classical
  let S := regionSet x (upperRegion x)
  let D := S.image (fun n => n-x)
  have hxR : (0:ℝ)<x := by exact_mod_cast hx
  have hx1 : (1:ℝ)≤x := by exact_mod_cast hx
  have hs := Real.sqrt_pos.2 hxR
  have hsq := Real.sq_sqrt hxR.le
  have hs1 : 1≤Real.sqrt (x:ℝ) := by
    simpa using Real.sqrt_le_sqrt hx1
  have hsx : Real.sqrt x≤(x:ℝ) := by nlinarith
  have hmem : ∀ n∈S, upperRegion x n :=
    fun n hn => (Finset.mem_filter.mp hn).2
  have hnle : ∀ n∈S, x≤n := by
    intro n hn
    have h := (hmem n hn).2
    exact_mod_cast (show (x:ℝ)≤n by linarith)
  have hD : ∀ k∈D, Real.sqrt x/4≤(k:ℝ) ∧ (k:ℝ)≤(x:ℝ)/4 := by
    intro k hk
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hk
    rw [Nat.cast_sub (hnle n hn)]
    have hu := (hmem n hn).2
    have hv : (n:ℝ)<5*(x:ℝ)/4 :=
      lt_of_not_ge (fun h => (hmem n hn).1 (Or.inr h))
    constructor <;> linarith
  have H := harmonic_window_log D (show 0<Real.sqrt x/4 by positivity)
    (show Real.sqrt x/4≤(x:ℝ)/4 by linarith) hD
  have hinj : ∀ a∈S, ∀ d∈S, a-x=d-x → a=d := by
    intro a ha d hd he
    have h1 := hnle a ha
    have h2 := hnle d hd
    omega
  have he : (∑ k∈D, 1/(k:ℝ)) =
      ∑ n∈S, 1/((n:ℝ)-(x:ℝ)) := by
    dsimp [D]
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro n hn
    rw [Nat.cast_sub (hnle n hn)]
  rw [he] at H
  have hratio : ((x:ℝ)/4)/(Real.sqrt x/4)=Real.sqrt x := by
    field_simp [hs.ne'] <;> nlinarith
  rw [hratio,Real.log_sqrt hxR.le] at H
  change (∑ n∈S, 1/((n:ℝ)-(x:ℝ))) ≤ _
  convert H using 1 <;> ring

private theorem shoulder_lower_harmonic (x : ℕ) (hx : 0<x) :
    (∑ n ∈ regionSet x (lowerRegion x), 1/((x:ℝ)-(n:ℝ))) ≤
      5/Real.sqrt x+Real.log x/2 := by
  classical
  let S := regionSet x (lowerRegion x)
  let D := S.image (fun n => x-n)
  have hxR : (0:ℝ)<x := by exact_mod_cast hx
  have hx1 : (1:ℝ)≤x := by exact_mod_cast hx
  have hs := Real.sqrt_pos.2 hxR
  have hsq := Real.sq_sqrt hxR.le
  have hs1 : 1≤Real.sqrt (x:ℝ) := by
    simpa using Real.sqrt_le_sqrt hx1
  have hsx : Real.sqrt x≤(x:ℝ) := by nlinarith
  have hmem : ∀ n∈S, lowerRegion x n :=
    fun n hn => (Finset.mem_filter.mp hn).2
  have hnle : ∀ n∈S, n≤x := by
    intro n hn
    have h := (hmem n hn).2
    exact_mod_cast (show (n:ℝ)≤x by linarith)
  have hD : ∀ k∈D, Real.sqrt x/5≤(k:ℝ) ∧ (k:ℝ)≤(x:ℝ)/5 := by
    intro k hk
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hk
    rw [Nat.cast_sub (hnle n hn)]
    have hl := (hmem n hn).2
    have hv : 4*(x:ℝ)/5<(n:ℝ) :=
      lt_of_not_ge (fun h => (hmem n hn).1 (Or.inl h))
    constructor <;> linarith
  have H := harmonic_window_log D (show 0<Real.sqrt x/5 by positivity)
    (show Real.sqrt x/5≤(x:ℝ)/5 by linarith) hD
  have hinj : ∀ a∈S, ∀ d∈S, x-a=x-d → a=d := by
    intro a ha d hd he
    have h1 := hnle a ha
    have h2 := hnle d hd
    omega
  have he : (∑ k∈D, 1/(k:ℝ)) =
      ∑ n∈S, 1/((x:ℝ)-(n:ℝ)) := by
    dsimp [D]
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro n hn
    rw [Nat.cast_sub (hnle n hn)]
  rw [he] at H
  have hratio : ((x:ℝ)/5)/(Real.sqrt x/5)=Real.sqrt x := by
    field_simp [hs.ne'] <;> nlinarith
  rw [hratio,Real.log_sqrt hxR.le] at H
  change (∑ n∈S, 1/((x:ℝ)-(n:ℝ))) ≤ _
  convert H using 1 <;> ring

theorem upper_finite_budget {q : ℕ} (χ : DirichletCharacter ℂ q)
    {x : ℕ} (hx : 0<x) {c T : ℝ} (hc : 1≤c) (hT : 0<T) :
    (∑' n : ℕ, if upperRegion x n then errorCap χ x c T n else 0) ≤
      ((x:ℝ)*Real.log (5*(x:ℝ)/4)/T)*(4/Real.sqrt x+Real.log x/2) := by
  classical
  rw [region_tsum_eq_finite χ hx (upperRegion x) (fun n h => h.1)]
  let S := regionSet x (upperRegion x)
  let K := (x:ℝ)*Real.log (5*(x:ℝ)/4)/T
  have hx1 : (1:ℝ)≤x := by exact_mod_cast hx
  have hK : 0≤K := by dsimp [K]; exact div_nonneg
    (mul_nonneg (by positivity) (Real.log_nonneg (by linarith))) hT.le
  change (∑ n∈S, errorCap χ x c T n) ≤ _
  calc
    _ ≤ ∑ n∈S, K*(1/((n:ℝ)-(x:ℝ))) := by
      apply Finset.sum_le_sum
      intro n hn
      have H := upper_error_point χ hx hc hT (Finset.mem_filter.mp hn).2
      convert H using 1 <;> dsimp [K] <;> ring
    _ = K*(∑ n∈S, 1/((n:ℝ)-(x:ℝ))) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (shoulder_upper_harmonic x hx) hK

theorem lower_finite_budget {q : ℕ} (χ : DirichletCharacter ℂ q)
    {x : ℕ} (hx : 0<x) {c T : ℝ} (hc : 1≤c) (hT : 0<T) :
    (∑' n : ℕ, if lowerRegion x n then errorCap χ x c T n else 0) ≤
      ((5/4:ℝ)^c*(x:ℝ)*Real.log (x:ℝ)/T)*(5/Real.sqrt x+Real.log x/2) := by
  classical
  rw [region_tsum_eq_finite χ hx (lowerRegion x) (fun n h => h.1)]
  let S := regionSet x (lowerRegion x)
  let K := (5/4:ℝ)^c*(x:ℝ)*Real.log (x:ℝ)/T
  have hx1 : (1:ℝ)≤x := by exact_mod_cast hx
  have hK : 0≤K := by
    dsimp [K]
    exact div_nonneg (mul_nonneg (by positivity) (Real.log_nonneg hx1)) hT.le
  change (∑ n∈S, errorCap χ x c T n) ≤ _
  calc
    _ ≤ ∑ n∈S, K*(1/((x:ℝ)-(n:ℝ))) := by
      apply Finset.sum_le_sum
      intro n hn
      have H := lower_error_point χ hx hc hT (Finset.mem_filter.mp hn).2
      convert H using 1 <;> dsimp [K] <;> ring
    _ = K*(∑ n∈S, 1/((x:ℝ)-(n:ℝ))) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (shoulder_lower_harmonic x hx) hK

private theorem error_indicator_summable {q : ℕ} (χ : DirichletCharacter ℂ q)
    {x : ℕ} (hx : 0<x) {c T : ℝ} (hc : 1<c) (hT : 0<T)
    (P : ℕ → Prop) [DecidablePred P] :
    Summable (fun n : ℕ => if P n then errorCap χ x c T n else 0) := by
  apply Summable.of_nonneg_of_le
    (g:=errorCap χ x c T) _ _ (errorCap_summable χ hx hc hT)
  · intro n
    split_ifs
    · exact errorCap_nonneg χ x (by linarith) hT n
    · exact le_rfl
  · intro n
    split_ifs
    · exact le_rfl
    · exact errorCap_nonneg χ x (by linarith) hT n

theorem error_tsum_partition {q : ℕ} (χ : DirichletCharacter ℂ q)
    {x : ℕ} (hx : 0<x) {c T : ℝ} (hc : 1<c) (hT : 0<T) :
    (∑' n, errorCap χ x c T n) =
      (∑' n, if farRegion x n then errorCap χ x c T n else 0)+
      errorCap χ x c T x+
      (∑' n, if centralRegion x n then errorCap χ x c T n else 0)+
      (∑' n, if upperRegion x n then errorCap χ x c T n else 0)+
      (∑' n, if lowerRegion x n then errorCap χ x c T n else 0) := by
  classical
  let F := fun n : ℕ => if farRegion x n then errorCap χ x c T n else 0
  let D := fun n : ℕ => if n=x then errorCap χ x c T n else 0
  let C := fun n : ℕ => if centralRegion x n then errorCap χ x c T n else 0
  let U := fun n : ℕ => if upperRegion x n then errorCap χ x c T n else 0
  let L := fun n : ℕ => if lowerRegion x n then errorCap χ x c T n else 0
  have hF : Summable F := error_indicator_summable χ hx hc hT _
  have hD : Summable D := error_indicator_summable χ hx hc hT _
  have hC : Summable C := error_indicator_summable χ hx hc hT _
  have hU : Summable U := error_indicator_summable χ hx hc hT _
  have hL : Summable L := error_indicator_summable χ hx hc hT _
  have he : (∑' n, errorCap χ x c T n) =
      ∑' n, F n+D n+C n+U n+L n := by
    apply tsum_congr
    exact error_partition_point χ hx c T
  have hd : (∑' n,D n)=errorCap χ x c T x := by
    have H := hasSum_sum_of_ne_finset_zero (s:={x}) (f:=D)
      (by intro n hn; simp [D,show n≠x by simpa using hn])
    simpa [D] using H.tsum_eq
  rw [he,(((hF.add hD).add hC).add hU).tsum_add hL,
    ((hF.add hD).add hC).tsum_add hU,(hF.add hD).tsum_add hC,
    hF.tsum_add hD,hd]
  rfl

-- Whole literal Lemma28 pre-rounding budget, no regional estimate
-- supplied as a premise. Remaining task is scalar monotonicity and
-- directed rational rounding to the published constants.
theorem actual_half_error_raw_budget {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1<q) (hp : χ.IsPrimitive)
    {x : ℕ} (hx : 2≤x) {T : ℝ} (hT : 0<T) :
    let c := 1+1/Real.log (x:ℝ)
    ‖actualPerron χ x c T-charPsiHalf χ x‖ ≤
      Real.exp 1*(x:ℝ)*Real.log x/(T*Real.log (5/4))+
      (Real.log x+1)/T+
      (9/20*Real.sqrt x+1)*Real.log ((x:ℝ)+Real.sqrt x/4)*
        ((x:ℝ)/((x:ℝ)-Real.sqrt x/5))^c+
      ((x:ℝ)*Real.log (5*(x:ℝ)/4)/T)*(4/Real.sqrt x+Real.log x/2)+
      ((5/4:ℝ)^c*(x:ℝ)*Real.log (x:ℝ)/T)*(5/Real.sqrt x+Real.log x/2) := by
  dsimp
  let c := 1+1/Real.log (x:ℝ)
  have hx0 : 0<x := by omega
  have hx1 : (1:ℝ)<x := by exact_mod_cast (show 1<x by omega)
  have hc : 1<c := by dsimp [c]; positivity
  have H := actual_half_error_le χ hq hp hx0 hc hT
  rw [error_tsum_partition χ hx0 hc hT] at H
  have hF := far_error_original_line χ hx hT
  have hD := diagonal_error_original_line χ hx hT
  have hC := central_finite_budget χ hx0 (T:=T) hc.le
  have hU := upper_finite_budget χ hx0 hc.le hT
  have hL := lower_finite_budget χ hx0 hc.le hT
  change ‖actualPerron χ x c T-charPsiHalf χ x‖ ≤ _
  linarith

#print axioms actual_half_error_raw_budget


-- Integer EP cutoff: the narrow central window is empty up to 16.
-- Above 16 its cardinality and base ratio admit simpler uniform
-- rational majorants than the original real-cutoff endpoint C(2).
theorem central_empty_small {x n : ℕ} (hx : x≤16) :
    ¬centralRegion x n := by
  intro h
  have hxR : (x:ℝ)≤16 := by exact_mod_cast hx
  have hs : Real.sqrt (x:ℝ)≤4 := by
    have H := Real.sqrt_le_sqrt hxR
    norm_num at H ⊢
    exact H
  rcases lt_or_gt_of_ne h.2.1 with hn | hn
  · have hi : (n:ℝ)+1≤(x:ℝ) := by exact_mod_cast (show n+1≤x by omega)
    linarith [h.2.2.1]
  · have hi : (x:ℝ)+1≤(n:ℝ) := by exact_mod_cast (show x+1≤n by omega)
    linarith [h.2.2.2]

open Dashi.GRHEPScalarIntervalExact

private theorem ep_round_exp_l2lo : IB (Real.exp 0.69314718) 1.9999999988 1.9999999989 := by
  apply exp_point32 (p:=1.02189714863623522463) (q:=1.02189714863623522464)
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem ep_round_exp_l2hi : IB (Real.exp 0.69314719) 2.0000000188 2.0000000189 := by
  apply exp_point32 (p:=1.02189714895557808363) (q:=1.02189714895557808364)
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem ep_round_exp_dlo : IB (Real.exp 0.22314355) 1.2499999983 1.2499999984 := by
  apply exp_point32 (p:=1.00699760555932903156) (q:=1.00699760555932903157)
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem ep_round_exp_dhi : IB (Real.exp 0.22314356) 1.2500000108 1.2500000109 := by
  apply exp_point32 (p:=1.00699760587401578334) (q:=1.00699760587401578335)
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem ep_round_exp_A : IB (Real.exp 0.54508) 1.7247463565 1.7247463566 := by
  apply exp_point32 (p:=1.01717965155917178852) (q:=1.01717965155917178853)
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

private theorem ep_round_exp_one : IB (Real.exp 1) 2.7182818284 2.7182818285 := by
  apply exp_point32 (p:=1.03174340749910267093) (q:=1.03174340749910267094)
  all_goals norm_num [expSum16,expErr16,Finset.sum_range_succ,Nat.factorial]

theorem ep_round_log_two : IB (Real.log 2) 0.69314718 0.69314719 := by
  apply ib_log (ib_point (2:ℝ)) (by norm_num)
  · exact ep_round_exp_l2lo.2.trans (by norm_num)
  · exact (by norm_num : (2:ℝ)≤2.0000000188).trans ep_round_exp_l2hi.1

theorem ep_round_log_five_four : IB (Real.log (5/4)) 0.22314355 0.22314356 := by
  apply ib_log (ib_point (5/4:ℝ)) (by norm_num)
  · exact ep_round_exp_dlo.2.trans (by norm_num)
  · exact (by norm_num : (5/4:ℝ)≤1.2500000108).trans ep_round_exp_dhi.1

theorem ep_round_A {x : ℕ} (hx : 2≤x) :
    (5/4:ℝ)^(1+1/Real.log (x:ℝ))≤1.7248 := by
  have hxR : (2:ℝ)≤x := by exact_mod_cast hx
  have hL : 0.69314718≤Real.log (x:ℝ) :=
    ep_round_log_two.1.trans (Real.log_le_log (by norm_num) hxR)
  have hL0 : 0<Real.log (x:ℝ) := by linarith
  have hc : 1+1/Real.log (x:ℝ)≤1+1/(0.69314718:ℝ) := by
    have h := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤1)
      (by norm_num : (0:ℝ)<0.69314718) hL
    linarith
  have hd0 : 0≤Real.log (5/4:ℝ) := by linarith [ep_round_log_five_four.1]
  have h := mul_le_mul ep_round_log_five_four.2 hc
    (by positivity : 0≤1+1/Real.log (x:ℝ)) (by norm_num : (0:ℝ)≤0.22314356)
  have h' : Real.log (5/4:ℝ)*(1+1/Real.log (x:ℝ))≤0.54508 :=
    h.trans (by norm_num)
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<5/4)]
  exact (Real.exp_le_exp.mpr h').trans (ep_round_exp_A.2.trans (by norm_num))

theorem ep_round_far_coeff :
    Real.exp 1/Real.log (5/4)+Real.log (5/4)/2≤12.294 := by
  have hd : 0<Real.log (5/4:ℝ) := by linarith [ep_round_log_five_four.1]
  have h1 : Real.exp 1/Real.log (5/4)≤2.718282/0.22314355 := by
    calc
      _ ≤ 2.718282/Real.log (5/4) :=
        div_le_div_of_nonneg_right (ep_round_exp_one.2.trans (by norm_num)) hd.le
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num)
        (by norm_num) ep_round_log_five_four.1
  have h2 := ep_round_log_five_four.2
  norm_num at h1 ⊢
  linarith

theorem ep_round_central_integer {q : ℕ} (χ : DirichletCharacter ℂ q)
    {x : ℕ} (hx : 2≤x) (T : ℝ) :
    (∑' n : ℕ, if centralRegion x n then
      errorCap χ x (1+1/Real.log x) T n else 0) ≤
      (4/5:ℝ)*Real.sqrt x*Real.log x := by
  classical
  have hx0 : 0<x := by omega
  have hxR : (2:ℝ)≤x := by exact_mod_cast hx
  have hL : 0<Real.log (x:ℝ) := Real.log_pos (by linarith)
  by_cases hxsmall : x≤16
  · simp only [central_empty_small hxsmall,if_false,tsum_zero]
    positivity
  have hx16 : (16:ℝ)≤x := by exact_mod_cast (show 16≤x by omega)
  let S := Real.sqrt (x:ℝ)
  let L := Real.log (x:ℝ)
  let c := 1+1/L
  have hS : 4≤S := by
    have H := Real.sqrt_le_sqrt hx16
    norm_num at H
    exact H
  have hS0 : 0<S := by linarith
  have hSq : S^2=(x:ℝ) := Real.sq_sqrt (by positivity)
  have hlog16 : Real.log (16:ℝ)=4*Real.log 2 := by
    rw [show (16:ℝ)=2^4 by norm_num,Real.log_pow]
    norm_num
  have hL2 : 2≤L := by
    have H := Real.log_le_log (by norm_num : (0:ℝ)<16) hx16
    rw [hlog16] at H
    dsimp [L]
    linarith [ep_round_log_two.1]
  have hc1 : 1≤c := by dsimp [c]; positivity
  have hc2 : c≤2 := by
    dsimp [c]
    have h := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤1)
      (by norm_num : (0:ℝ)<2) hL2
    norm_num at h
    linarith
  have hxS : 4*S≤(x:ℝ) := by nlinarith
  have hden : 0<(x:ℝ)-S/5 := by linarith
  have hbase1 : 1≤(x:ℝ)/((x:ℝ)-S/5) := (le_div_iff₀ hden).2 (by linarith)
  have hbase2 : (x:ℝ)/((x:ℝ)-S/5)≤20/19 := by
    apply (div_le_iff₀ hden).2
    linarith
  have hpow : ((x:ℝ)/((x:ℝ)-S/5))^c≤(20/19:ℝ)^2 := by
    calc
      _ ≤ ((x:ℝ)/((x:ℝ)-S/5))^(2:ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hbase1 hc2
      _ ≤ _ := by
        rw [Real.rpow_two]
        exact pow_le_pow_left₀ (by positivity) hbase2 2
  have hratio : ((x:ℝ)+S/4)/(x:ℝ)=1+1/(4*S) := by
    field_simp [hS0.ne',show (x:ℝ)≠0 by positivity] <;> nlinarith
  have hlog := Real.log_le_sub_one_of_pos
    (show 0<((x:ℝ)+S/4)/(x:ℝ) by positivity)
  rw [Real.log_div (by positivity : (x:ℝ)+S/4≠0)
    (by positivity : (x:ℝ)≠0),hratio] at hlog
  have hinv : 1/(4*S)≤1/16 := div_le_div_of_nonneg_left
    (by norm_num) (by norm_num) (by linarith)
  have hlogcap : Real.log ((x:ℝ)+S/4)≤(33/32:ℝ)*L := by
    change Real.log ((x:ℝ)+S/4)-L≤1+1/(4*S)-1 at hlog
    linarith
  have hcard : (9/20:ℝ)*S+1≤(7/10:ℝ)*S := by linarith
  have hraw := central_finite_budget χ hx0 (c:=c) (T:=T) hc1
  change (∑' n : ℕ, if centralRegion x n then errorCap χ x c T n else 0)≤_ 
  apply hraw.trans
  change ((9/20:ℝ)*S+1)*Real.log ((x:ℝ)+S/4)*
    ((x:ℝ)/((x:ℝ)-S/5))^c≤(4/5:ℝ)*S*L
  have hlog0 : 0≤Real.log ((x:ℝ)+S/4) := Real.log_nonneg (by linarith)
  have hp0 : 0≤((x:ℝ)/((x:ℝ)-S/5))^c := Real.rpow_nonneg _ _
  have hprod := mul_le_mul (mul_le_mul hcard hlogcap hlog0 (by positivity))
    hpow hp0 (by positivity)
  apply hprod.trans
  have hconst : (7/10:ℝ)*(33/32)*(20/19)^2≤4/5 := by norm_num
  calc
    _ = ((7/10:ℝ)*(33/32)*(20/19)^2)*(S*L) := by ring
    _ ≤ (4/5:ℝ)*(S*L) := mul_le_mul_of_nonneg_right hconst (by positivity)
    _ = _ := by ring

#print axioms ep_round_A
#print axioms ep_round_central_integer


-- Rounded original integer Lemma28 with the stronger far and central
-- charges. The two unused published Euler-constant terms can be added
-- by nonnegativity; no extra analytic premise.
theorem actual_half_error_integer_rounded {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1<q) (hp : χ.IsPrimitive)
    {x : ℕ} (hx : 2≤x) {T : ℝ} (hT : 0<T) :
    let L := Real.log (x:ℝ)
    let c := 1+1/L
    ‖actualPerron χ x c T-charPsiHalf χ x‖ ≤
      0.8*Real.sqrt x*L+
      (1.363*(x:ℝ)*L^2+12.294*(x:ℝ)*L+
        12.624*Real.sqrt x*L+0.893*Real.sqrt x+L+1)/T := by
  dsimp
  let L := Real.log (x:ℝ)
  let S := Real.sqrt (x:ℝ)
  let c := 1+1/L
  let A := (5/4:ℝ)^c
  let d := Real.log (5/4:ℝ)
  have hx0 : 0<x := by omega
  have hxR : (2:ℝ)≤x := by exact_mod_cast hx
  have hL : 0<L := Real.log_pos (by linarith)
  have hS : 0<S := Real.sqrt_pos.2 (by positivity)
  have hsq : S^2=(x:ℝ) := Real.sq_sqrt (by positivity)
  have hc : 1<c := by dsimp [c]; positivity
  have hd : 0<d := Real.log_pos (by norm_num)
  have hA : A≤1.7248 := ep_round_A hx
  have hcoef1 : (1+A)/2≤1.363 := by linarith
  have hcoef2 : Real.exp 1/d+d/2≤12.294 := ep_round_far_coeff
  have hcoef3 : 4+5*A≤12.624 := by linarith
  have hcoef4 : 4*d≤0.893 := by
    dsimp [d]; linarith [ep_round_log_five_four.2]
  have H := actual_half_error_le χ hq hp hx0 hc hT
  rw [error_tsum_partition χ hx0 hc hT] at H
  have hF := far_error_original_line χ hx hT
  have hD := diagonal_error_original_line χ hx hT
  have hC := ep_round_central_integer χ hx T
  have hU := upper_finite_budget χ hx0 (c:=c) hc.le hT
  have hB := lower_finite_budget χ hx0 (c:=c) hc.le hT
  have hlog : Real.log (5*(x:ℝ)/4)=L+d := by
    rw [show 5*(x:ℝ)/4=(5/4:ℝ)*(x:ℝ) by ring,
      Real.log_mul (by norm_num) (by positivity)]
    dsimp [L,d]; ring
  rw [hlog] at hU
  change ‖actualPerron χ x c T-charPsiHalf χ x‖ ≤ _
  have hraw : ‖actualPerron χ x c T-charPsiHalf χ x‖ ≤
      Real.exp 1*(x:ℝ)*L/(T*d)+(L+1)/T+
      (4/5:ℝ)*S*L+
      ((x:ℝ)*(L+d)/T)*(4/S+L/2)+
      (A*(x:ℝ)*L/T)*(5/S+L/2) := by
    change (∑' n, if farRegion x n then errorCap χ x c T n else 0)≤_ at hF
    change errorCap χ x c T x≤_ at hD
    change (∑' n, if centralRegion x n then errorCap χ x c T n else 0)≤_ at hC
    dsimp [A] at *
    linarith
  have heq : Real.exp 1*(x:ℝ)*L/(T*d)+(L+1)/T+
      (4/5:ℝ)*S*L+
      ((x:ℝ)*(L+d)/T)*(4/S+L/2)+
      (A*(x:ℝ)*L/T)*(5/S+L/2) =
      (4/5:ℝ)*S*L+
      (((1+A)/2)*(x:ℝ)*L^2+(Real.exp 1/d+d/2)*(x:ℝ)*L+
        (4+5*A)*S*L+4*d*S+L+1)/T := by
    have hxS : (x:ℝ)=S*S := by nlinarith
    rw [hxS]
    field_simp [hT.ne',hd.ne',hS.ne'] <;> ring
  rw [heq] at hraw
  apply hraw.trans
  apply add_le_add_left
  apply div_le_div_of_nonneg_right _ hT.le
  have h1 := mul_le_mul_of_nonneg_right hcoef1
    (show 0≤(x:ℝ)*L^2 by positivity)
  have h2 := mul_le_mul_of_nonneg_right hcoef2
    (show 0≤(x:ℝ)*L by positivity)
  have h3 := mul_le_mul_of_nonneg_right hcoef3
    (show 0≤S*L by positivity)
  have h4 := mul_le_mul_of_nonneg_right hcoef4 hS.le
  nlinarith only [h1,h2,h3,h4]

#print axioms actual_half_error_integer_rounded


-- Specialize the same local analytic factorization used by zeta23
-- RectangleLogDeriv to the actual entire primitive nonprincipal L.
-- Mathlib Analytic/Order and zeta23 Apache-2.0 attribution retained.
theorem actual_L_order_finite {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1<q) (hp : χ.IsPrimitive)
    (p : ℂ) : analyticOrderAt χ.LFunction p ≠ ⊤ := by
  have hn := ne_one_of_primitive hq hp
  have hd := DirichletCharacter.differentiable_LFunction hn
  have ha : ∀ z, AnalyticAt ℂ χ.LFunction z := fun z => hd.analyticAt z
  intro ht
  have he := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero p ha).mp ht
  have h2 := DirichletCharacter.LFunction_ne_zero_of_one_le_re χ
    (Or.inl hn) (s:=(2:ℂ)) (by norm_num)
  apply h2
  rw [he]
  rfl

-- The analytic nonvanishing factor comes from actual L, not a
-- supplied Laurent function. Its logarithmic derivative is analytic
-- at p, so the difference quotient has an actual finite limit.
theorem actual_L_local_logDeriv {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1<q) (hp : χ.IsPrimitive)
    (p : ℂ) :
    ∃ b : ℂ, ∃ R : ℂ → ℂ, ∃ d : ℂ,
      Tendsto R (𝓝[≠] p) (𝓝 d) ∧
      ∀ᶠ s in 𝓝[≠] p,
        logDeriv χ.LFunction s =
          (analyticOrderNatAt χ.LFunction p:ℂ)/(s-p)+b+(s-p)*R s := by
  have hd := DirichletCharacter.differentiable_LFunction (ne_one_of_primitive hq hp)
  have ha := hd.analyticAt p
  obtain ⟨g,hg,hg0,hfg⟩ := ha.analyticOrderAt_ne_top.mp
    (actual_L_order_finite χ hq hp p)
  let m := analyticOrderNatAt χ.LFunction p
  let B : ℂ → ℂ := logDeriv g
  have hB : AnalyticAt ℂ B p := by
    change AnalyticAt ℂ (fun z => deriv g z / g z) p
    exact hg.deriv.div hg hg0
  let R : ℂ → ℂ := fun s => (B s-B p)/(s-p)
  have hlim : Tendsto R (𝓝[≠] p) (𝓝 (deriv B p)) := by
    simpa [R,slope_fun_def_field] using
      (hasDerivAt_iff_tendsto_slope.mp hB.differentiableAt.hasDerivAt)
  refine ⟨B p,R,deriv B p,hlim,?_⟩
  have hgn : ∀ᶠ s in 𝓝 p, g s≠0 := hg.continuousAt.eventually_ne hg0
  have hga : ∀ᶠ s in 𝓝 p, AnalyticAt ℂ g s := hg.eventually_analyticAt
  have hge : ∀ᶠ s in 𝓝 p,
      χ.LFunction =ᶠ[𝓝 s] (fun z => (z-p)^m • g z) :=
    hfg.eventually_nhds
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hgn,
    mem_nhdsWithin_of_mem_nhds hga,mem_nhdsWithin_of_mem_nhds hge]
    with s hs hgs hgas hfs
  have hsp : s-p≠0 := sub_ne_zero.mpr (by simpa using hs)
  have hld : logDeriv χ.LFunction s = (m:ℂ)/(s-p)+logDeriv g s := by
    have e1 : logDeriv χ.LFunction s =
        logDeriv (fun z : ℂ => (z-p)^m * g z) s := by
      simp only [logDeriv_apply,hfs.deriv_eq,hfs.self_of_nhds,smul_eq_mul]
    rw [e1,logDeriv_mul (f:=fun z : ℂ => (z-p)^m) (g:=g) s
      (pow_ne_zero _ hsp) hgs (by fun_prop) hgas.differentiableAt]
    have e2 : logDeriv (fun z : ℂ => (z-p)^m) s=(m:ℂ)/(s-p) := by
      rw [show (fun z : ℂ => (z-p)^m) =
          (fun z : ℂ => z^m) ∘ (fun z => z-p) from rfl,
        logDeriv_comp (by fun_prop) (by fun_prop),logDeriv_pow]
      simp
    rw [e2]
  change logDeriv χ.LFunction s=(m:ℂ)/(s-p)+B p+(s-p)*R s
  rw [hld]
  dsimp [R,B]
  field_simp [hsp] <;> ring

-- The second-order coefficient of the actual sharp cutoff kernel is
-- locally bounded by the existing complex exponential Taylor bound.
def originExpRemainder (x : ℝ) (s : ℂ) : ℂ :=
    ((x:ℂ)^s-1-(Real.log x:ℂ)*s)/s^2

theorem originExpRemainder_identity (x : ℝ) (s : ℂ) (hs : s≠0) :
    (x:ℂ)^s=1+(Real.log x:ℂ)*s+s^2*originExpRemainder x s := by
  unfold originExpRemainder
  field_simp [hs] <;> ring

theorem originExpRemainder_bound {x : ℝ} (hx : 0<x)
    {s : ℂ} (hs : s≠0) (hsmall : ‖(Real.log x:ℂ)*s‖≤1) :
    ‖originExpRemainder x s‖≤‖(Real.log x:ℂ)‖^2 := by
  have h := Complex.norm_exp_sub_one_sub_id_le hsmall
  have he : (x:ℂ)^s=Complex.exp ((Real.log x:ℂ)*s) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'),
      ← Complex.ofReal_log hx.le]
    congr 1 <;> ring
  rw [originExpRemainder,he,norm_div,norm_pow]
  apply (div_le_iff₀ (pow_pos (norm_pos_iff.mpr hs) 2)).2
  rw [norm_mul,mul_pow] at h
  exact h

#print axioms actual_L_order_finite
#print axioms actual_L_local_logDeriv
#print axioms originExpRemainder_bound


-- Actual local BigO receiver, with the original weight x^s/s at
-- nonzero p and the already-corrected double pole at zero.
open Dashi.GRHEPFarLeftExact

private theorem actual_weight_analytic {x : ℝ} (hx : 0<x) {p : ℂ} (hp : p≠0) :
    AnalyticAt ℂ (fun s : ℂ => -((x:ℂ)^s/s)) p := by
  have hx0 : (x:ℂ)≠0 := by exact_mod_cast hx.ne'
  have H : Differentiable ℂ (fun s : ℂ => (x:ℂ)^s) :=
    fun s => DifferentiableAt.const_cpow (by fun_prop) (Or.inl hx0)
  exact ((H.analyticAt p).div analyticAt_id hp).neg

theorem actual_nonzero_residue_bigO {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1<q) (hp : χ.IsPrimitive)
    {x : ℝ} (hx : 0<x) (m₀ : ℕ) {p : ℂ} (hp0 : p≠0) :
    (originCorrected χ x m₀ -
      fun s => (-(analyticOrderNatAt χ.LFunction p:ℂ)*((x:ℂ)^p/p))/(s-p))
      =O[𝓝[≠] p] (1:ℂ → ℂ) := by
  obtain ⟨b,R,d,hR,hF⟩ := actual_L_local_logDeriv χ hq hp p
  let m := analyticOrderNatAt χ.LFunction p
  let W : ℂ → ℂ := fun s => -((x:ℂ)^s/s)
  have hW : AnalyticAt ℂ W p := actual_weight_analytic hx hp0
  have hSlope : Tendsto (fun s => (W s-W p)/(s-p)) (𝓝[≠] p) (𝓝 (deriv W p)) := by
    simpa only [slope_fun_def_field] using
      (hasDerivAt_iff_tendsto_slope.mp hW.differentiableAt.hasDerivAt)
  have hP : Tendsto (fun s : ℂ => s-p) (𝓝[≠] p) (𝓝 0) := by
    have H : ContinuousAt (fun s : ℂ => s-p) p := by fun_prop
    simpa using H.tendsto.mono_left nhdsWithin_le_nhds
  have hB : Tendsto (fun s => b+(s-p)*R s) (𝓝[≠] p) (𝓝 b) := by
    simpa using (hP.mul hR).const_add b
  have hWt := hW.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hC : ContinuousAt (fun s : ℂ => (m₀:ℂ)/s^2) p := by
    exact continuousAt_const.div (by fun_prop) (pow_ne_zero _ hp0)
  have hT := ((hSlope.const_mul (m:ℂ)).add (hWt.mul hB)).add
    (hC.tendsto.mono_left nhdsWithin_le_nhds)
  refine (hT.isBigO_one ℂ).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin,hF] with s hs he
  have hs0 : s-p≠0 := sub_ne_zero.mpr (by simpa using hs)
  change (m:ℂ)*((W s-W p)/(s-p))+W s*(b+(s-p)*R s)+(m₀:ℂ)/s^2 = _
  simp only [originCorrected,actualIntegrand,Pi.sub_apply,he]
  dsimp [W,m]
  field_simp [hs0] <;> ring


-- The Laurent coefficient belongs to the character, not to the
-- cutoff x, rectangle or contour height. Fix it once from the actual
-- local analytic producer, so all expanding rectangles share it.
def originLaurentConstant {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1<q) (hp : χ.IsPrimitive) : ℂ :=
  Classical.choose (actual_L_local_logDeriv χ hq hp (0:ℂ))

theorem originLaurentConstant_spec {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1<q) (hp : χ.IsPrimitive) :
    ∃ R : ℂ → ℂ, ∃ d : ℂ,
      Tendsto R (𝓝[≠] (0:ℂ)) (𝓝 d) ∧
      ∀ᶠ s in 𝓝[≠] (0:ℂ), logDeriv χ.LFunction s =
        ((1-parity χ:ℕ):ℂ)/s+originLaurentConstant χ hq hp+s*R s := by
  obtain ⟨R,d,hR,hF⟩ := Classical.choose_spec
    (actual_L_local_logDeriv χ hq hp (0:ℂ))
  refine ⟨R,d,hR,?_⟩
  rw [actual_origin_order χ hq hp] at hF
  simpa [originLaurentConstant] using hF

-- Specialize the actual origin Laurent order to the parity value.
-- The only bounded term without a supplied limit is the Taylor
-- remainder E, whose direct norm estimate was already written.
theorem actual_origin_residue_bigO {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1<q) (hp : χ.IsPrimitive)
    {x : ℝ} (hx : 0<x) :
    (originCorrected χ x (1-parity χ) -
      fun s => (-(originLaurentConstant χ hq hp+((1-parity χ:ℕ):ℂ)*(Real.log x:ℂ)))/s)
      =O[𝓝[≠] (0:ℂ)] (1:ℂ → ℂ) := by
  let b := originLaurentConstant χ hq hp
  obtain ⟨R,d,hR,hF⟩ := originLaurentConstant_spec χ hq hp
  let m : ℕ := 1-parity χ
  let L : ℂ := (Real.log x:ℂ)
  let E := originExpRemainder x
  let P : ℂ → ℂ := fun s => (x:ℂ)^s
  have hP : ContinuousAt P 0 := by
    have H : Differentiable ℂ P := by
      intro s
      exact DifferentiableAt.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast hx.ne'))
    exact (H 0).continuousAt
  have hP' : P =O[𝓝[≠] (0:ℂ)] (1:ℂ → ℂ) :=
    (hP.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℂ
  have hR' : R =O[𝓝[≠] (0:ℂ)] (1:ℂ → ℂ) := hR.isBigO_one ℂ
  have hId : (fun s : ℂ => s) =O[𝓝[≠] (0:ℂ)] (1:ℂ → ℂ) :=
    ((continuousAt_id (x:=(0:ℂ))).tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℂ
  have hSmall : ∀ᶠ s : ℂ in 𝓝 (0:ℂ), ‖L*s‖<1 := by
    have H : ContinuousAt (fun s : ℂ => ‖L*s‖) 0 := by fun_prop
    exact H.eventually_lt (continuousAt_const (c:=(1:ℝ))) (by simp)
  have hE : E =O[𝓝[≠] (0:ℂ)] (1:ℂ → ℂ) := by
    apply IsBigO.of_bound (‖L‖^2)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hSmall] with s hs hsm
    simpa using originExpRemainder_bound hx (by simpa using hs) hsm.le
  have hconst (a : ℂ) : (fun _ : ℂ => a) =O[𝓝[≠] (0:ℂ)] (1:ℂ → ℂ) :=
    (tendsto_const_nhds : Tendsto (fun _ : ℂ => a) (𝓝[≠] (0:ℂ)) (𝓝 a)).isBigO_one ℂ
  have hSE : (fun s : ℂ => s*E s) =O[𝓝[≠] (0:ℂ)] (1:ℂ → ℂ) := by
    simpa using hId.mul hE
  have hRP : (fun s : ℂ => R s*P s) =O[𝓝[≠] (0:ℂ)] (1:ℂ → ℂ) := by
    simpa using hR'.mul hP'
  have hA : (fun s : ℂ => -(m:ℂ)*E s) =O[𝓝[≠] (0:ℂ)] (1:ℂ → ℂ) := by
    simpa using (hconst (-(m:ℂ))).mul hE
  have hB : (fun s : ℂ => -b*(L+s*E s)) =O[𝓝[≠] (0:ℂ)] (1:ℂ → ℂ) := by
    have H : (fun s : ℂ => L+s*E s) =O[𝓝[≠] (0:ℂ)] (1:ℂ → ℂ) :=
      (hconst L).add hSE
    simpa using (hconst (-b)).mul H
  refine ((hA.add hB).sub hRP).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin,hF] with s hs he
  have hs0 : s≠0 := by simpa using hs
  have hF' : logDeriv χ.LFunction s = (m:ℂ)/s+b+s*R s := by
    simpa [m] using he
  have hE' := originExpRemainder_identity x s hs0
  have H := originCorrected_remainder χ x m s b (R s) L (E s) hs0 hF' hE'
  simpa [Pi.sub_apply,m,L,E,P,sub_eq_add_neg] using H.symm

#print axioms actual_nonzero_residue_bigO
#print axioms actual_origin_residue_bigO


-- Actual rectangle carrier. The finite set is manufactured by the
-- original analytic finiteness theorem; no caller-supplied pole list,
-- multiplicities, local BigO, holomorphy or integrability.
private theorem actual_integrand_diff {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1<q) (hp : χ.IsPrimitive)
    {x : ℝ} (hx : 0<x) {s : ℂ} (hs : s≠0) (hL : χ.LFunction s≠0) :
    DifferentiableAt ℂ (actualIntegrand χ x) s := by
  have h := (DirichletCharacter.differentiable_LFunction
    (ne_one_of_primitive hq hp)).analyticAt s
  have hF : DifferentiableAt ℂ (logDeriv χ.LFunction) s := by
    change DifferentiableAt ℂ (fun z => deriv χ.LFunction z / χ.LFunction z) s
    exact h.deriv.differentiableAt.div h.differentiableAt hL
  have hw := (actual_weight_analytic hx hs).differentiableAt
  have he : actualIntegrand χ x =
      fun z => logDeriv χ.LFunction z * (-((x:ℂ)^z/z)) := by
    funext z; unfold actualIntegrand; ring
  rw [he]
  exact hF.mul hw

private theorem actual_rectangle_interior {z w p : ℂ}
    (hre : z.re≤w.re) (him : z.im≤w.im)
    (hp : p∈Rectangle z w) (hb : p∉RectangleBorder z w) :
    Rectangle z w ∈ 𝓝 p := by
  obtain ⟨h1,h2⟩ := hp
  have h1' : z.re≤p.re ∧ p.re≤w.re := by simpa [uIcc_of_le hre] using h1
  have h2' : z.im≤p.im ∧ p.im≤w.im := by simpa [uIcc_of_le him] using h2
  simp only [RectangleBorder,mem_union,mem_reProdIm,mem_singleton_iff,not_or] at hb
  obtain ⟨⟨⟨hb1,hb2⟩,hb3⟩,hb4⟩ := hb
  rw [rectangle_mem_nhds_iff,mem_reProdIm,uIoo_of_le hre,uIoo_of_le him]
  exact ⟨⟨lt_of_le_of_ne h1'.1 (fun h => hb2 ⟨h.symm,h2⟩),
    lt_of_le_of_ne h1'.2 (fun h => hb4 ⟨h,h2⟩)⟩,
    ⟨lt_of_le_of_ne h2'.1 (fun h => hb1 ⟨h1,h.symm⟩),
    lt_of_le_of_ne h2'.2 (fun h => hb3 ⟨h1,h⟩)⟩⟩

theorem actual_finite_rectangle_residue_sum {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1<q) (hp : χ.IsPrimitive)
    {x : ℝ} (hx : 0<x) {l r h₁ h₂ : ℝ}
    (hl : l<0) (hr : 1<r) (h1 : h₁<0) (h2 : 0<h₂)
    (hborder : ∀ s∈RectangleBorder (point l h₁) (point r h₂), χ.LFunction s≠0) :
    ∃ Z : Finset ℂ,
      (∀ p, p∈Z ↔ p≠0 ∧ p∈Rectangle (point l h₁) (point r h₂) ∧ χ.LFunction p=0) ∧
      RectangleIntegral' (actualIntegrand χ x) (point l h₁) (point r h₂) =
        -(originLaurentConstant χ hq hp+((1-parity χ:ℕ):ℂ)*(Real.log x:ℂ))+
        ∑ p∈Z, -(analyticOrderNatAt χ.LFunction p:ℂ)*((x:ℂ)^p/p) := by
  classical
  let z := point l h₁
  let w := point r h₂
  have hre : z.re≤w.re := by simp [z,w]; linarith
  have him : z.im≤w.im := by simp [z,w]; linarith
  have hr0 : 0<r := by linarith
  have h0 : Rectangle z w ∈ 𝓝 (0:ℂ) := by
    rw [rectangle_mem_nhds_iff,mem_reProdIm,uIoo_of_le hre,uIoo_of_le him]
    simp [z,w,hl,hr0,h1,h2]
  have h0b : (0:ℂ)∉RectangleBorder z w := by
    simp [RectangleBorder,mem_reProdIm,z,w,hl.ne,Ne.symm hl.ne,hr0.ne',hr0.ne,h1.ne,Ne.symm h1.ne,h2.ne',h2.ne]
  have hDiff := DirichletCharacter.differentiable_LFunction (ne_one_of_primitive hq hp)
  have hAnalytic : AnalyticOnNhd ℂ χ.LFunction (Rectangle z w) :=
    fun s _ => hDiff.analyticAt s
  have hwR : w∈Rectangle z w := by simp [Rectangle,mem_reProdIm]
  have hwL : χ.LFunction w≠0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ
      (Or.inl (ne_one_of_primitive hq hp)) (by simp [w]; linarith)
  have hfin := Zeta23.Analytic.finite_zeros_rectangle hAnalytic hwR hwL
  let Z := hfin.toFinset.erase (0:ℂ)
  have hZ (p : ℂ) : p∈Z ↔ p≠0 ∧ p∈Rectangle z w ∧ χ.LFunction p=0 := by
    simp [Z,Set.mem_inter_iff,Set.mem_preimage]
  have h0Z : (0:ℂ)∉Z := by simp [Z]
  let S := insert (0:ℂ) Z
  let b := originLaurentConstant χ hq hp
  have hOrigin := actual_origin_residue_bigO χ hq hp hx
  let A : ℂ → ℂ := fun p => if p=0 then
    -(b+((1-parity χ:ℕ):ℂ)*(Real.log x:ℂ)) else
    -(analyticOrderNatAt χ.LFunction p:ℂ)*((x:ℂ)^p/p)
  refine ⟨Z,hZ,?_⟩
  have hint : ∀ p∈S, Rectangle z w∈𝓝 p := by
    intro p hpS
    rcases Finset.mem_insert.mp hpS with rfl | hmem
    · exact h0
    · obtain ⟨_,hR,hL⟩ := (hZ p).mp hmem
      exact actual_rectangle_interior hre him hR (fun hb => hborder p hb hL)
  have hG : RectangleBorderIntegrable (actualIntegrand χ x) z w := by
    apply ContinuousOn.rectangleBorder_integrable
    intro p hb
    exact (actual_integrand_diff χ hq hp hx
      (fun h => h0b (h ▸ hb)) (hborder p hb)).continuousAt.continuousWithinAt
  have hholo : HolomorphicOn (originCorrected χ x (1-parity χ))
      (Rectangle z w \ (S:Set ℂ)) := by
    intro p hpR
    have hp0 : p≠0 := by intro h; apply hpR.2; simp [S,h]
    have hpL : χ.LFunction p≠0 := by
      intro h
      apply hpR.2
      exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem ((hZ p).mpr ⟨hp0,hpR.1,h⟩))
    have hC : DifferentiableAt ℂ (fun s : ℂ => ((1-parity χ:ℕ):ℂ)/s^2) p :=
      differentiableAt_const.div (by fun_prop) (pow_ne_zero _ hp0)
    exact ((actual_integrand_diff χ hq hp hx hp0 hpL).add hC).differentiableWithinAt
  have hnear : ∀ p∈S, (originCorrected χ x (1-parity χ) -
      fun s => A p/(s-p)) =O[𝓝[≠] p] (1:ℂ → ℂ) := by
    intro p hpS
    by_cases he : p=0
    · subst p; simpa [A] using hOrigin
    · simpa [A,he] using actual_nonzero_residue_bigO χ hq hp hx (1-parity χ) he
  have H := actual_rectangle_residues χ x (1-parity χ) l r h₁ h₂
    hl.ne (by linarith) h1.ne h2.ne' (by linarith) (by linarith) S A hG hint hholo hnear
  rw [H,show S=insert 0 Z from rfl,Finset.sum_insert h0Z]
  simp only [A,if_pos rfl]
  congr 1
  apply Finset.sum_congr rfl
  intro p hpZ
  simp [A,((hZ p).mp hpZ).1]

#print axioms actual_finite_rectangle_residue_sum


-- The actual left-edge integral is small without a sharp logarithmic
-- asymptotic. The weaker linear growth cancels against the 1/s weight.
theorem actual_left_integral_bound {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1<q) (hp : χ.IsPrimitive)
    {x : ℝ} (hx : 1<x) (n : ℕ) (hn : 2≤n) (a b : ℝ) :
    let U := (n:ℝ)+1/2
    let K := 1+|a|+|b|+|Real.log q-Real.log Real.pi|+Real.pi+4
    ‖VIntegral' (actualIntegrand χ x) (-U) a b‖ ≤
      |b-a|/(2*Real.pi)*K*Real.exp (-U*Real.log x) := by
  dsimp
  let U := (n:ℝ)+1/2
  let M := |a|+|b|+|Real.log q-Real.log Real.pi|+Real.pi+4
  let K := 1+M
  have hU : 1≤U := by
    have H : (2:ℝ)≤n := by exact_mod_cast hn
    dsimp [U]; linarith
  have hU0 : 0<U := by linarith
  have hM : 0≤M := by dsimp [M]; positivity
  have hK : 0≤K := by dsimp [K]; linarith
  have hbound (t : ℝ) (ht : t∈Set.uIcc a b) :
      ‖actualIntegrand χ x (point (-U) t)‖ ≤ K*Real.exp (-U*Real.log x) := by
    let s := point (-U) t
    have hsN : U≤‖s‖ := by
      have h := Complex.abs_re_le_norm s
      simpa [s,abs_of_pos hU0] using h
    have hs0 : 0<‖s‖ := hU0.trans_le hsN
    have ht1 : |t|≤|a|+|b| := by
      rcases le_total a b with hab | hba
      · rw [Set.uIcc_of_le hab] at ht
        rw [abs_le]
        constructor <;> linarith [neg_abs_le a,le_abs_self b,abs_nonneg a,abs_nonneg b,ht.1,ht.2]
      · rw [Set.uIcc_comm,Set.uIcc_of_le hba] at ht
        rw [abs_le]
        constructor <;> linarith [neg_abs_le b,le_abs_self a,abs_nonneg a,abs_nonneg b,ht.1,ht.2]
    have he : s=-(n:ℂ)-1/2+(t:ℂ)*I := by
      dsimp [s,point,U]
      push_cast
      ring
    have hF : ‖logDeriv χ.LFunction s‖≤U+M := by
      rw [he]
      have H := actual_leftEdge_norm χ hq hp n hn t
      dsimp [U,M]
      linarith
    have hx0 : 0<x := by linarith
    have hP : ‖(x:ℂ)^s‖=Real.exp (-U*Real.log x) := by
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx0.ne'),
        ← Complex.ofReal_log hx0.le,Complex.norm_exp]
      congr 1
      simp [Complex.mul_re,s]
      ring
    have hFU : ‖logDeriv χ.LFunction s‖≤K*‖s‖ := by
      have h1 : U+M≤K*U := by dsimp [K]; nlinarith [mul_nonneg hM (show 0≤U-1 by linarith)]
      exact hF.trans (h1.trans (mul_le_mul_of_nonneg_left hsN hK))
    change ‖actualIntegrand χ x s‖≤_
    rw [actualIntegrand,norm_mul,norm_neg,norm_div,hP]
    have hh := mul_le_mul_of_nonneg_right hFU
      (show 0≤Real.exp (-U*Real.log x)/‖s‖ by positivity)
    apply hh.trans
    field_simp [hs0.ne']
    ring
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
    (f:=fun t : ℝ => actualIntegrand χ x (point (-U) t))
    (a:=a) (b:=b) (C:=K*Real.exp (-U*Real.log x)) hbound
  change ‖VIntegral' (actualIntegrand χ x) (-U) a b‖≤_
  unfold VIntegral' VIntegral
  have hf : ‖(1/(2*(Real.pi:ℂ)*I):ℂ)‖=1/(2*Real.pi) := by
    simp [norm_div,norm_mul,Complex.norm_real,abs_of_pos Real.pi_pos]
  rw [norm_smul,norm_smul,hf,Complex.norm_I,one_mul]
  have H := mul_le_mul_of_nonneg_left hnorm (show 0≤1/(2*Real.pi) by positivity)
  dsimp [point] at H
  convert H using 1 <;> ring

theorem actual_left_integral_tendsto_zero {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1<q) (hp : χ.IsPrimitive)
    {x : ℝ} (hx : 1<x) (a b : ℝ) :
    Tendsto (fun n : ℕ => VIntegral' (actualIntegrand χ x)
      (-((n:ℝ)+1/2)) a b) atTop (𝓝 0) := by
  let L := Real.log x
  let K := 1+|a|+|b|+|Real.log q-Real.log Real.pi|+Real.pi+4
  let C := |b-a|/(2*Real.pi)*K*Real.exp (-L/2)
  have hL : 0<L := Real.log_pos hx
  have hbase : Real.exp (-L)<1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-L)).le hbase
  have hlim : Tendsto (fun n : ℕ => C*(Real.exp (-L))^n) atTop (𝓝 0) := by
    simpa using hpow.const_mul C
  apply squeeze_zero_norm' _ hlim
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  have H := actual_left_integral_bound χ hq hp hx n hn a b
  have he : Real.exp (-((n:ℝ)+1/2)*L) =
      Real.exp (-L/2)*(Real.exp (-L))^n := by
    rw [← Real.exp_nat_mul]
    rw [← Real.exp_add]
    congr 1
    ring
  change ‖VIntegral' (actualIntegrand χ x) (-((n:ℝ)+1/2)) a b‖≤
    C*(Real.exp (-L))^n
  dsimp [C]
  rw [← mul_assoc,← he]
  exact H

#print axioms actual_left_integral_bound
#print axioms actual_left_integral_tendsto_zero


-- Replace the all-border nonzero premise by exactly the selected
-- nontrivial-height condition. Left/right and all real Gamma zeros
-- are dealt with by the actual zero partition.
theorem actual_selected_border_nonzero {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1<q) (hp : χ.IsPrimitive)
    (n : ℕ) {r a b : ℝ} (hr : 1<r) (ha : a<0) (hb : 0<b)
    (hclear : ∀ s : ℂ, IsNontrivialZeroL χ s → s.im≠a ∧ s.im≠b) :
    ∀ s∈RectangleBorder (point (-((n:ℝ)+1/2)) a) (point r b), χ.LFunction s≠0 := by
  intro s hs hL
  simp only [RectangleBorder,mem_union,mem_reProdIm,mem_singleton_iff,point_re,point_im] at hs
  rcases hs with ((⟨_,hs⟩ | ⟨hs,_⟩) | ⟨_,hs⟩) | ⟨hs,_⟩
  · rcases (actual_L_zero_iff χ hq hp s).mp hL with hZ | ⟨j,hj⟩
    · exact (hclear s hZ).1 hs
    · have hi := congrArg Complex.im hj
      simp [Complex.mul_im] at hi
      linarith
  · have he : s=-(n:ℂ)-1/2+(s.im:ℂ)*I := by
      apply Complex.ext
      · simp [Complex.mul_re,hs]; ring
      · simp
    rw [he] at hL
    exact actual_leftEdge_nonzero χ hq hp n s.im hL
  · rcases (actual_L_zero_iff χ hq hp s).mp hL with hZ | ⟨j,hj⟩
    · exact (hclear s hZ).2 hs
    · have hi := congrArg Complex.im hj
      simp [Complex.mul_im] at hi
      linarith
  · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ
      (Or.inl (ne_one_of_primitive hq hp)) (by rw [hs]; linarith) hL

theorem actual_selected_rectangle_residue_sum {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1<q) (hp : χ.IsPrimitive)
    {x : ℝ} (hx : 0<x) (n : ℕ) {r a b : ℝ}
    (hr : 1<r) (ha : a<0) (hb : 0<b)
    (hclear : ∀ s : ℂ, IsNontrivialZeroL χ s → s.im≠a ∧ s.im≠b) :
    ∃ Z : Finset ℂ,
      (∀ p, p∈Z ↔ p≠0 ∧
        p∈Rectangle (point (-((n:ℝ)+1/2)) a) (point r b) ∧ χ.LFunction p=0) ∧
      RectangleIntegral' (actualIntegrand χ x)
        (point (-((n:ℝ)+1/2)) a) (point r b) =
        -(originLaurentConstant χ hq hp+((1-parity χ:ℕ):ℂ)*(Real.log x:ℂ))+
        ∑ p∈Z, -(analyticOrderNatAt χ.LFunction p:ℂ)*((x:ℂ)^p/p) := by
  apply actual_finite_rectangle_residue_sum χ hq hp hx (by linarith [Nat.cast_nonneg (α:=ℝ) n]) hr ha hb
  exact actual_selected_border_nonzero χ hq hp n hr ha hb hclear

-- Existing upstream good heights already produce an inhabited
-- symmetric zero-free boundary under GRH. This is not a replacement
-- for the separately required sharp EP signed-band quantitative cap.
theorem existing_good_height_clearance {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1<q) (hp : χ.IsPrimitive)
    (hGRH : ∀ s, IsNontrivialZeroL χ s → s.re=1/2)
    (j : ℕ) (hj : 7≤j) :
    ∃ H : ℝ, (j:ℝ)≤H ∧ H≤(j:ℝ)+1 ∧
      ∀ s : ℂ, IsNontrivialZeroL χ s → s.im≠-H ∧ s.im≠H := by
  obtain ⟨C,hC,h⟩ := perron_good_height χ hq hp
  obtain ⟨H,h1,h2,hH⟩ := h j hj
  refine ⟨H,h1,h2,?_⟩
  intro s hZ
  have hr := hGRH s hZ
  have hsL : χ.LFunction s=0 := hZ.1
  constructor
  · intro hs
    exact (hH s (Or.inr hs) (by rw [hr]) (by rw [hr]; norm_num)).1 hsL
  · intro hs
    exact (hH s (Or.inl hs) (by rw [hr]) (by rw [hr]; norm_num)).1 hsL

#print axioms actual_selected_rectangle_residue_sum
#print axioms existing_good_height_clearance


-- Fixed nontrivial strip uses the original closed-height carrier.
-- Only the negative real trivial prefix changes with the left edge.
open Dashi.GRHEPBoundedHeightExact

def actualStrip {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1<q) (hp : χ.IsPrimitive)
    (a b : ℝ) : Finset ℂ :=
  (closedHeightZeros (LZeros (LSeam_of hq hp)) (|a|+|b|)).filter
    (fun p => a≤p.im ∧ p.im≤b)

theorem mem_actualStrip {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1<q) (hp : χ.IsPrimitive)
    {a b : ℝ} (ha : a<0) (hb : 0<b) (p : ℂ) :
    p∈actualStrip χ hq hp a b ↔ IsNontrivialZeroL χ p ∧ a≤p.im ∧ p.im≤b := by
  classical
  simp only [actualStrip,Finset.mem_filter,mem_closedHeightZeros,LZeros_carrier,Set.mem_setOf_eq]
  constructor
  · rintro ⟨⟨hZ,_⟩,h⟩
    exact ⟨hZ,h⟩
  · rintro ⟨hZ,h1,h2⟩
    refine ⟨⟨hZ,?_⟩,h1,h2⟩
    rw [abs_le]
    constructor <;> linarith [neg_abs_le a,le_abs_self b,abs_nonneg a,abs_nonneg b]

def trivialAddress (k j : ℕ) : ℂ := (k:ℂ)-2*((j:ℂ)+1)
def trivialCount (k N : ℕ) : ℕ := (N+k)/2

theorem trivialAddress_injective (k : ℕ) : Function.Injective (trivialAddress k) := by
  intro i j h
  have hr := congrArg Complex.re h
  simp [trivialAddress,Complex.mul_re] at hr
  have he : (i:ℝ)=(j:ℝ) := by linarith
  exact_mod_cast he

theorem trivialAddress_re_neg {k : ℕ} (hk : k≤1) (j : ℕ) :
    (trivialAddress k j).re<0 := by
  have hk' : (k:ℝ)≤1 := by exact_mod_cast hk
  simp [trivialAddress,Complex.mul_re]
  linarith [Nat.cast_nonneg (α:=ℝ) j]

theorem trivialAddress_in_prefix {k : ℕ} (hk : k≤1) (N j : ℕ) :
    -((N:ℝ)+1/2)≤(trivialAddress k j).re ↔ j<trivialCount k N := by
  have he : (trivialAddress k j).re=(k:ℝ)-2*((j:ℝ)+1) := by
    simp [trivialAddress,Complex.mul_re]
  rw [he]
  constructor
  · intro h
    have hR : (2:ℝ)*((j:ℝ)+1)≤(N:ℝ)+(k:ℝ)+1/2 := by linarith
    have hI : 2*(j+1)≤N+k := by
      by_contra hn
      have hh : N+k+1≤2*(j+1) := by omega
      have hh' : (N:ℝ)+(k:ℝ)+1≤2*((j:ℝ)+1) := by exact_mod_cast hh
      linarith
    dsimp [trivialCount]; omega
  · intro h
    have hI : 2*(j+1)≤N+k := by dsimp [trivialCount] at h; omega
    have hR : (2:ℝ)*((j:ℝ)+1)≤(N:ℝ)+(k:ℝ) := by exact_mod_cast hI
    linarith

def trivialPrefix (k N : ℕ) : Finset ℂ :=
  (Finset.range (trivialCount k N)).image (trivialAddress k)

theorem actual_rectangle_zero_partition {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1<q) (hp : χ.IsPrimitive)
    (N : ℕ) {r a b : ℝ} (hr : 1<r) (ha : a<0) (hb : 0<b)
    (Z : Finset ℂ)
    (hZ : ∀ p, p∈Z ↔ p≠0 ∧
        p∈Rectangle (point (-((N:ℝ)+1/2)) a) (point r b) ∧ χ.LFunction p=0) :
    Z=actualStrip χ hq hp a b ∪ trivialPrefix (parity χ) N := by
  classical
  have hk := parity_le_one' χ
  have hl : -((N:ℝ)+1/2)≤r := by linarith [Nat.cast_nonneg (α:=ℝ) N]
  have hab : a≤b := by linarith
  have rect (p : ℂ) : p∈Rectangle (point (-((N:ℝ)+1/2)) a) (point r b) ↔
      (-((N:ℝ)+1/2)≤p.re ∧ p.re≤r) ∧ (a≤p.im ∧ p.im≤b) := by
    simp [Rectangle,mem_reProdIm,uIcc_of_le hl,uIcc_of_le hab]
  ext p
  rw [hZ,Finset.mem_union,mem_actualStrip χ hq hp ha hb,rect,
    actual_L_zero_iff χ hq hp, trivialPrefix,Finset.mem_image]
  constructor
  · rintro ⟨hp0,⟨hRe,hIm⟩,hZero⟩
    rcases hZero with hnt | ⟨j,hj⟩
    · exact Or.inl ⟨hnt,hIm⟩
    · have hpos : 0<j+parity χ := by
        by_contra h
        have h0 : j=0 ∧ parity χ=0 := by omega
        exact hp0 (by simpa [h0.1,h0.2] using hj)
      let i := j+parity χ-1
      have hei : i+1=j+parity χ := by dsimp [i]; omega
      have he : trivialAddress (parity χ) i=p := by
        rw [hj]
        have hi : (i:ℂ)+1=(j:ℂ)+(parity χ:ℂ) := by exact_mod_cast hei
        dsimp [trivialAddress]; rw [hi]; ring
      exact Or.inr ⟨i,Finset.mem_range.mpr ((trivialAddress_in_prefix hk N i).mp
        (by rw [he]; exact hRe.1)),he⟩
  · rintro (⟨hnt,hIm⟩ | ⟨j,hj,rfl⟩)
    · have hp0 : p≠0 := by intro he; have H := hnt.2.1; rw [he] at H; simp at H
      exact ⟨hp0,⟨⟨by linarith [hnt.2.1,Nat.cast_nonneg (α:=ℝ) N],
        by linarith [hnt.2.2]⟩,hIm⟩,Or.inl hnt⟩
    · have hn := trivialAddress_re_neg hk j
      have hi : (trivialAddress (parity χ) j).im=0 := by simp [trivialAddress,Complex.mul_im]
      have hp0 : trivialAddress (parity χ) j≠0 := by
        intro he; rw [he] at hn; simp at hn
      have hpre := (trivialAddress_in_prefix hk N j).mpr (Finset.mem_range.mp hj)
      have hk' : parity χ≤j+1 := by omega
      have he : trivialAddress (parity χ) j=
        -(parity χ:ℂ)-2*((j+1-parity χ:ℕ):ℂ) := by
        rw [Nat.cast_sub hk',Nat.cast_add,Nat.cast_one]
        unfold trivialAddress; ring
      exact ⟨hp0,⟨⟨hpre,by linarith⟩,by rw [hi]; exact ⟨ha.le,hb.le⟩⟩,
        Or.inr ⟨j+1-parity χ,he⟩⟩

-- This is a disjoint union: the nontrivial strip is strictly right
-- of zero, the actual trivial prefix strictly left of zero.
theorem actual_strip_prefix_disjoint {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1<q) (hp : χ.IsPrimitive)
    (N : ℕ) {a b : ℝ} (ha : a<0) (hb : 0<b) :
    Disjoint (actualStrip χ hq hp a b) (trivialPrefix (parity χ) N) := by
  classical
  apply Finset.disjoint_left.mpr
  intro p hp1 hp2
  have hnt := ((mem_actualStrip χ hq hp ha hb p).mp hp1).1
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hp2
  linarith [hnt.2.1,trivialAddress_re_neg (parity_le_one' χ) j]

-- Retain literal residue signs and use the original zeroMultL on
-- the fixed nontrivial strip. The real negative prefix has order 1.
def trivialResidue (x : ℝ) (k j : ℕ) : ℂ :=
  -((x:ℂ)^(trivialAddress k j)/trivialAddress k j)

theorem actual_selected_rectangle_split {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1<q) (hp : χ.IsPrimitive)
    {x : ℝ} (hx : 0<x) (N : ℕ) {r a b : ℝ}
    (hr : 1<r) (ha : a<0) (hb : 0<b)
    (hclear : ∀ s, IsNontrivialZeroL χ s → s.im≠a ∧ s.im≠b) :
    RectangleIntegral' (actualIntegrand χ x)
        (point (-((N:ℝ)+1/2)) a) (point r b) =
      -(originLaurentConstant χ hq hp+((1-parity χ:ℕ):ℂ)*(Real.log x:ℂ))-
      (∑ p∈actualStrip χ hq hp a b, (zeroMultL χ p:ℂ)*((x:ℂ)^p/p))+
      ∑ j∈Finset.range (trivialCount (parity χ) N),trivialResidue x (parity χ) j := by
  classical
  obtain ⟨Z,hZ,hR⟩ := actual_selected_rectangle_residue_sum χ hq hp hx N hr ha hb hclear
  rw [actual_rectangle_zero_partition χ hq hp N hr ha hb Z hZ,
    Finset.sum_union (actual_strip_prefix_disjoint χ hq hp N ha hb)] at hR
  have hnt : (∑ p∈actualStrip χ hq hp a b,
      -(analyticOrderNatAt χ.LFunction p:ℂ)*((x:ℂ)^p/p)) =
      -(∑ p∈actualStrip χ hq hp a b,(zeroMultL χ p:ℂ)*((x:ℂ)^p/p)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro p _
    simp [zeroMultL]
  have ht : (∑ p∈trivialPrefix (parity χ) N,
      -(analyticOrderNatAt χ.LFunction p:ℂ)*((x:ℂ)^p/p)) =
      ∑ j∈Finset.range (trivialCount (parity χ) N),trivialResidue x (parity χ) j := by
    unfold trivialPrefix
    rw [Finset.sum_image (fun i _ j _ h => trivialAddress_injective _ h)]
    apply Finset.sum_congr rfl
    intro j _
    have he : trivialAddress (parity χ) j=(parity χ:ℂ)-2*((j+1:ℕ):ℂ) := by
      simp [trivialAddress,Nat.cast_add]
    rw [he,actual_negative_trivial_order χ hq hp (j+1) (by omega)]
    simp [trivialResidue,he]
  rw [hnt,ht] at hR
  rw [hR]
  ring

#print axioms actual_rectangle_zero_partition
#print axioms actual_selected_rectangle_split


-- Direct geometric majorant of the actual positive trivial residues.
-- No ordering of an infinite nontrivial zero sum is involved.
theorem trivialResidue_norm {x : ℝ} (hx : 0<x) {k : ℕ} (hk : k≤1) (j : ℕ) :
    ‖trivialResidue x k j‖ =
      Real.exp (((k:ℝ)-2*((j:ℝ)+1))*Real.log x)/(2*((j:ℝ)+1)-(k:ℝ)) := by
  have hkR : (k:ℝ)≤1 := by exact_mod_cast hk
  have hden : 0<2*((j:ℝ)+1)-(k:ℝ) := by
    linarith [Nat.cast_nonneg (α:=ℝ) j]
  have he : trivialAddress k j = (((k:ℝ)-2*((j:ℝ)+1)):ℝ) := by
    simp [trivialAddress]
  unfold trivialResidue
  rw [norm_neg,norm_div,Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'),
    ← Complex.ofReal_log hx.le,Complex.norm_exp,he]
  simp only [← Complex.ofReal_mul,Complex.ofReal_re,Complex.norm_real,Real.norm_eq_abs]
  rw [show (k:ℝ)-2*((j:ℝ)+1)=-(2*((j:ℝ)+1)-(k:ℝ)) by ring,abs_neg,abs_of_pos hden]
  congr 1
  ring

theorem trivialResidue_geometric {x : ℝ} (hx : 1<x) {k : ℕ} (hk : k≤1) (j : ℕ) :
    ‖trivialResidue x k j‖ ≤
      Real.exp (((k:ℝ)-2)*Real.log x)*(Real.exp (-2*Real.log x))^j := by
  rw [trivialResidue_norm (by linarith) hk]
  have hkR : (k:ℝ)≤1 := by exact_mod_cast hk
  have hd : 1≤2*((j:ℝ)+1)-(k:ℝ) := by
    linarith [Nat.cast_nonneg (α:=ℝ) j]
  have he : Real.exp (((k:ℝ)-2*((j:ℝ)+1))*Real.log x) =
      Real.exp (((k:ℝ)-2)*Real.log x)*(Real.exp (-2*Real.log x))^j := by
    rw [← Real.exp_nat_mul,← Real.exp_add]
    congr 1
    ring
  rw [← he]
  exact (div_le_iff₀ (by linarith : 0<2*((j:ℝ)+1)-(k:ℝ))).2
    (by nlinarith [Real.exp_pos (((k:ℝ)-2*((j:ℝ)+1))*Real.log x)])

theorem trivialResidue_summable {x : ℝ} (hx : 1<x) {k : ℕ} (hk : k≤1) :
    Summable (trivialResidue x k) := by
  have hL := Real.log_pos hx
  have hb : |Real.exp (-2*Real.log x)|<1 := by
    rw [abs_of_pos (Real.exp_pos _),← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  exact ((summable_geometric_of_abs_lt_one hb).mul_left
    (Real.exp (((k:ℝ)-2)*Real.log x))).of_norm_bounded
    (trivialResidue_geometric hx hk)

theorem trivialResidue_tail_bound {x : ℝ} (hx : 1<x) {k : ℕ} (hk : k≤1)
    (m : ℕ) :
    ‖∑' j : ℕ, trivialResidue x k (j+m)‖ ≤
      Real.exp (((k:ℝ)-2)*Real.log x)*
        (Real.exp (-2*Real.log x))^m/(1-Real.exp (-2*Real.log x)) := by
  let C := Real.exp (((k:ℝ)-2)*Real.log x)
  let t := Real.exp (-2*Real.log x)
  have hL := Real.log_pos hx
  have ht : |t|<1 := by
    dsimp [t]; rw [abs_of_pos (Real.exp_pos _),← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hs := (hasSum_geometric_of_abs_lt_one ht).mul_left (C*t^m)
  have H := tsum_of_norm_bounded hs
    (f:=fun j : ℕ => trivialResidue x k (j+m)) (fun j => by
      have h := trivialResidue_geometric hx hk (j+m)
      change ‖trivialResidue x k (j+m)‖≤C*t^(j+m) at h
      rw [pow_add] at h
      simpa [mul_assoc,mul_left_comm,mul_comm] using h)
  simpa [C,t,div_eq_mul_inv] using H

theorem trivialCount_tendsto_atTop (k : ℕ) :
    Tendsto (trivialCount k) atTop atTop := by
  refine tendsto_atTop.2 fun m => ?_
  filter_upwards [eventually_ge_atTop (2*m)] with N hN
  dsimp [trivialCount]; omega

theorem trivialPrefix_tendsto {x : ℝ} (hx : 1<x) {k : ℕ} (hk : k≤1) :
    Tendsto (fun N : ℕ => ∑ j∈Finset.range (trivialCount k N),trivialResidue x k j)
      atTop (𝓝 (∑' j : ℕ,trivialResidue x k j)) :=
  (trivialResidue_summable hx hk).hasSum.tendsto_sum_nat.comp (trivialCount_tendsto_atTop k)

-- Same-object ordered limit: first compose the finite contour
-- identity into a bounded residual, THEN take the limit. No separate
-- improper horizontal integral need be constructed for this estimate.
theorem actual_contour_residual_limit {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1<q) (hp : χ.IsPrimitive)
    {x : ℝ} (hx : 1<x) {r a b : ℝ}
    (hr : 1<r) (ha : a<0) (hb : 0<b)
    (hclear : ∀ s, IsNontrivialZeroL χ s → s.im≠a ∧ s.im≠b)
    (B₁ B₂ : ℝ)
    (hbot : ∀ N : ℕ, 2≤N →
      ‖HIntegral' (actualIntegrand χ x) (-((N:ℝ)+1/2)) r a‖≤B₁)
    (htop : ∀ N : ℕ, 2≤N →
      ‖HIntegral' (actualIntegrand χ x) (-((N:ℝ)+1/2)) r b‖≤B₂) :
    ‖VIntegral' (actualIntegrand χ x) r a b+
        (originLaurentConstant χ hq hp+((1-parity χ:ℕ):ℂ)*(Real.log x:ℂ))+
        (∑ p∈actualStrip χ hq hp a b,(zeroMultL χ p:ℂ)*((x:ℂ)^p/p))-
        (∑' j : ℕ,trivialResidue x (parity χ) j)‖≤B₁+B₂ := by
  let G := actualIntegrand χ x
  let D := VIntegral' G r a b+
    (originLaurentConstant χ hq hp+((1-parity χ:ℕ):ℂ)*(Real.log x:ℂ))+
    (∑ p∈actualStrip χ hq hp a b,(zeroMultL χ p:ℂ)*((x:ℂ)^p/p))
  let P := fun N : ℕ => ∑ j∈Finset.range (trivialCount (parity χ) N),
    trivialResidue x (parity χ) j
  let V := fun N : ℕ => VIntegral' G (-((N:ℝ)+1/2)) a b
  have hP := trivialPrefix_tendsto hx (parity_le_one' χ)
  have hV := actual_left_integral_tendsto_zero χ hq hp hx a b
  have hlim : Tendsto (fun N => ‖D-P N-V N‖) atTop
      (𝓝 ‖D-(∑' j : ℕ,trivialResidue x (parity χ) j)‖) := by
    simpa [P,V] using (((tendsto_const_nhds : Tendsto (fun _ : ℕ => D) atTop (𝓝 D)).sub hP).sub hV).norm
  apply le_of_tendsto hlim
  filter_upwards [eventually_ge_atTop (2:ℕ)] with N hN
  have H := actual_selected_rectangle_split χ hq hp (by linarith : 0<x)
    N hr ha hb hclear
  let U := -((N:ℝ)+1/2)
  have hgeom : RectangleIntegral' G (point U a) (point r b) =
      HIntegral' G U r a-HIntegral' G U r b+
      VIntegral' G r a b-VIntegral' G U a b := by
    unfold RectangleIntegral' RectangleIntegral HIntegral' VIntegral'
    simp only [point_re,point_im,smul_add,smul_sub]
  rw [hgeom] at H
  have he : D-P N-V N=HIntegral' G U r b-HIntegral' G U r a := by
    dsimp [D,P,V,U,G] at *
    linear_combination H
  rw [he]
  exact (norm_sub_le _ _).trans (by linarith [hbot N hN,htop N hN])

#print axioms trivialResidue_summable
#print axioms trivialResidue_tail_bound
#print axioms actual_contour_residual_limit


-- Same literal carrier, with a subtype injection only for applying
-- the existing signed-band mass theorem. No duplicate ordinates are
-- collapsed and every multiplicity is kept.
open Dashi.GRHEPContourBandMassExact Dashi.GRHEPRealMassExact

theorem actual_omitted_band {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1<q) (hp : χ.IsPrimitive)
    {x : ℝ} (hx : 0<x)
    (hGRH : ∀ p, IsNontrivialZeroL χ p → p.re=1/2)
    {T a b : ℝ} (hT : 10≤T)
    (ha : -(T+1)≤a ∧ a≤-(T-1)) (hb : T-1≤b ∧ b≤T+1) :
    ‖(∑ p∈closedHeightZeros (LZeros (LSeam_of hq hp)) (T+1),
        (zeroMultL χ p:ℂ)*((x:ℂ)^p/p))-
      (∑ p∈actualStrip χ hq hp a b,(zeroMultL χ p:ℂ)*((x:ℂ)^p/p))‖≤
      Real.sqrt x*((13/6)*(Real.log ((q:ℝ)*(T+1))+0.5))/(T-1) := by
  classical
  have ha0 : a<0 := by linarith [ha.2]
  have hb0 : 0<b := by linarith [hb.1]
  let Z := closedHeightZeros (LZeros (LSeam_of hq hp)) (T+1)
  let S := actualStrip χ hq hp a b
  let O := Z \ S
  let f : ℂ → ℂ := fun p => (zeroMultL χ p:ℂ)*((x:ℂ)^p/p)
  have hsub : S⊆Z := by
    intro p h
    obtain ⟨hZ,h1,h2⟩ := (mem_actualStrip χ hq hp ha0 hb0 p).mp h
    apply mem_closedHeightZeros.mpr
    refine ⟨by simpa only [LZeros_carrier,Set.mem_setOf_eq] using hZ,?_⟩
    rw [abs_le]
    exact ⟨ha.1.trans h1,h2.trans hb.2⟩
  have hcar (p : ℂ) (h : p∈O) : p∈(LZeros (LSeam_of hq hp)).carrier :=
    (mem_closedHeightZeros.mp (Finset.mem_sdiff.mp h).1).1
  have hnt (p : ℂ) (h : p∈O) : IsNontrivialZeroL χ p := by
    simpa only [LZeros_carrier,Set.mem_setOf_eq] using hcar p h
  have hband (p : ℂ) (h : p∈O) : T-1≤|p.im| ∧ |p.im|≤T+1 := by
    have hh := Finset.mem_sdiff.mp h
    have hZ := mem_closedHeightZeros.mp hh.1
    refine ⟨?_,hZ.2⟩
    by_contra! hsmall
    have hlow : a≤p.im := by linarith [ha.2,neg_abs_le p.im]
    have hhigh : p.im≤b := by linarith [hb.1,le_abs_self p.im]
    exact hh.2 ((mem_actualStrip χ hq hp ha0 hb0 p).mpr ⟨hnt p h,hlow,hhigh⟩)
  let e : {p // p∈O} ↪ Carrier χ hq hp :=
    ⟨fun p => ⟨p.1,hcar p.1 p.2⟩,fun p p' h => Subtype.ext (congrArg Subtype.val h)⟩
  let OS := O.attach.map e
  have hOS : ∀ p∈OS, T-1≤|(p:ℂ).im| ∧ |(p:ℂ).im|≤T+1 := by
    intro p h
    obtain ⟨z,_,rfl⟩ := Finset.mem_map.mp h
    exact hband z.1 z.2
  have hM := actual_signed_band_uniform χ hq hp hGRH hT OS hOS
  have hm : (∑ p∈O,(zeroMultL χ p:ℝ)) ≤
      (13/6)*(Real.log ((q:ℝ)*(T+1))+0.5) := by
    dsimp [OS] at hM
    rw [Finset.sum_map] at hM
    change (∑ p∈O.attach,(zeroMultL χ p.1:ℝ))≤_ at hM
    simpa using hM
  have hsum : (∑ p∈O,f p)=(∑ p∈Z,f p)-(∑ p∈S,f p) := by
    exact eq_sub_of_add_eq (Finset.sum_sdiff hsub)
  change ‖(∑ p∈Z,f p)-(∑ p∈S,f p)‖≤_
  rw [← hsum]
  have hh : 0<T-1 := by linarith
  have hpoint (p : ℂ) (h : p∈O) :
      ‖f p‖≤(Real.sqrt x/(T-1))*(zeroMultL χ p:ℝ) := by
    have hnorm := (hband p h).1.trans (Complex.abs_im_le_norm p)
    dsimp [f]
    rw [norm_mul,norm_div,critical_line_power_norm hx (hGRH p (hnt p h)),Complex.norm_natCast]
    have H := div_le_div_of_nonneg_left (Real.sqrt_nonneg x) hh hnorm
    nlinarith only [mul_le_mul_of_nonneg_left H (Nat.cast_nonneg (α:=ℝ) (zeroMultL χ p))]
  calc
    _ ≤ ∑ p∈O,‖f p‖ := norm_sum_le _ _
    _ ≤ ∑ p∈O,(Real.sqrt x/(T-1))*(zeroMultL χ p:ℝ) := Finset.sum_le_sum hpoint
    _ = (Real.sqrt x/(T-1))*(∑ p∈O,(zeroMultL χ p:ℝ)) := by rw [Finset.mul_sum]
    _ ≤ (Real.sqrt x/(T-1))*((13/6)*(Real.log ((q:ℝ)*(T+1))+0.5)) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by ring

#print axioms actual_omitted_band


-- Finite candidate grid is the same largest-gap clearance guarantee,
-- but avoids sorting heights or losing duplicate actual zero fibres.
-- Each actual zero can obstruct at most one of K+1 midpoints.
-- Strengthen the midpoint lemma with boundary clearance. This
-- pays zeros outside the original closed band, not just listed ones.
theorem midpoint_clearance_with_boundary (S : Finset ℂ) (v : ℝ) :
    ∃ h : ℝ, v-1+1/((S.card:ℝ)+1)≤h ∧
      h≤v+1-1/((S.card:ℝ)+1) ∧
      ∀ p∈S, 1/((S.card:ℝ)+1)≤|p.im-h| := by
  classical
  let d : ℝ := 1/((S.card:ℝ)+1)
  let grid : ℕ → ℝ := fun i => v-1+(2*(i:ℝ)+1)*d
  have hd : 0<d := by dsimp [d]; positivity
  have hgrid (i : ℕ) (hi : i∈Finset.range (S.card+1)) :
      v-1+d≤grid i ∧ grid i≤v+1-d := by
    have hi' : (i:ℝ)≤S.card := by exact_mod_cast (show i≤S.card by simpa using hi)
    have hunit : ((S.card:ℝ)+1)*d=1 := by
      dsimp [d]; field_simp
    dsimp [grid]
    constructor
    · nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) hd.le]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hi') hd.le]
  by_contra! h
  have hevery : ∀ i∈Finset.range (S.card+1), ∃ p∈S, |p.im-grid i|<d := by
    intro i hi
    exact h (grid i) (hgrid i hi).1 (hgrid i hi).2
  let F : ℕ → ℂ := fun i =>
    if hi : i∈Finset.range (S.card+1) then Classical.choose (hevery i hi) else 0
  have hF (i : ℕ) (hi : i∈Finset.range (S.card+1)) :
      F i∈S ∧ |(F i).im-grid i|<d := by
    simpa [F,hi] using Classical.choose_spec (hevery i hi)
  have hmaps : Set.MapsTo F (↑(Finset.range (S.card+1)):Set ℕ) (S:Set ℂ) :=
    fun i hi => (hF i hi).1
  obtain ⟨i,hi,j,hj,hij,he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (show S.card<(Finset.range (S.card+1)).card by simp) hmaps
  have h1 := abs_lt.mp (hF i hi).2
  have h2 := abs_lt.mp (hF j hj).2
  rw [he] at h1
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hI : (i:ℝ)+1≤j := by exact_mod_cast (show i+1≤j by omega)
    have hG : grid i-grid j≤-2*d := by
      dsimp [grid]
      nlinarith [mul_nonneg (show 0≤(j:ℝ)-i-1 by linarith) hd.le]
    linarith [h1.2,h2.1]
  · have hI : (j:ℝ)+1≤i := by exact_mod_cast (show j+1≤i by omega)
    have hG : 2*d≤grid i-grid j := by
      dsimp [grid]
      nlinarith [mul_nonneg (show 0≤(i:ℝ)-j-1 by linarith) hd.le]
    linarith [h1.1,h2.2]

theorem actual_zeroMult_positive {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1<q) (hp : χ.IsPrimitive)
    {p : ℂ} (h : IsNontrivialZeroL χ p) : 1≤zeroMultL χ p := by
  have ha := (DirichletCharacter.differentiable_LFunction (ne_one_of_primitive hq hp)).analyticAt p
  have ht := actual_L_order_finite χ hq hp p
  have hn : analyticOrderAt χ.LFunction p≠0 := by
    intro he
    exact ((ha.analyticOrderAt_eq_zero).mp he) h.1
  have hcast := Nat.cast_analyticOrderNatAt ht
  change 1≤analyticOrderNatAt χ.LFunction p
  by_contra! hbad
  have hzero : analyticOrderNatAt χ.LFunction p=0 := by omega
  rw [hzero,Nat.cast_zero] at hcast
  exact hn hcast.symm

-- Actual signed-band selection. Use the original reflected mass at
-- v only for its own closed band; use the shifted mass at h later.
theorem actual_quantitative_height {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1<q) (hp : χ.IsPrimitive)
    (hGRH : ∀ p, IsNontrivialZeroL χ p → p.re=1/2)
    {T v : ℝ} (hT : 10≤T) (hv : |v|=T) :
    let M := Real.log ((q:ℝ)*(T+1))+0.5
    ∃ h : ℝ, v-1<h ∧ h<v+1 ∧
      ∀ p, IsNontrivialZeroL χ p → 1/((13/12)*M+1)≤|p.im-h| := by
  classical
  dsimp
  let M := Real.log ((q:ℝ)*(T+1))+0.5
  let S := (closedHeightZeros (LZeros (LSeam_of hq hp)) (T+1)).filter
    (fun p => |p.im-v|≤1)
  have hS (p : ℂ) : p∈S ↔ IsNontrivialZeroL χ p ∧ |p.im-v|≤1 := by
    simp only [S,Finset.mem_filter,mem_closedHeightZeros,LZeros_carrier,Set.mem_setOf_eq]
    constructor
    · rintro ⟨⟨hp,_⟩,hh⟩
      exact ⟨hp,hh⟩
    · rintro ⟨hp,hh⟩
      refine ⟨⟨hp,?_⟩,hh⟩
      have H := abs_add_le (p.im-v) v
      rw [sub_add_cancel,hv] at H
      linarith
  let e : {p // p∈S} ↪ Carrier χ hq hp :=
    ⟨fun p => ⟨p.1,by simpa only [LZeros_carrier,Set.mem_setOf_eq] using ((hS p.1).mp p.2).1⟩,
      fun p p' he => Subtype.ext (congrArg Subtype.val he)⟩
  let SS := S.attach.map e
  have hSS : ∀ p∈SS, |(p:ℂ).im-v|≤1 := by
    intro p hh
    obtain ⟨z,_,rfl⟩ := Finset.mem_map.mp hh
    exact ((hS z.1).mp z.2).2
  have hm := near_multiplicity_le χ hq hp hGRH v SS hSS
  have hmass := actual_mass_band_cap χ hq hp hGRH hT
    (show T-1≤|v| by rw [hv]; linarith) (show |v|≤T+1 by rw [hv]; linarith)
  have hmass' : (∑ p∈S,(zeroMultL χ p:ℝ))≤(13/12)*M := by
    dsimp [SS] at hm
    rw [Finset.sum_map] at hm
    change (∑ p∈S.attach,(zeroMultL χ p.1:ℝ))≤_ at hm
    have H : (∑ p∈S,(zeroMultL χ p:ℝ))≤(13/12)*mass χ hq hp v := by simpa using hm
    exact H.trans (mul_le_mul_of_nonneg_left hmass (by norm_num))
  have hc : (S.card:ℝ)≤(13/12)*M := by
    calc
      _ = ∑ p∈S,(1:ℝ) := by simp
      _ ≤ ∑ p∈S,(zeroMultL χ p:ℝ) := Finset.sum_le_sum (fun p hh => by
        exact_mod_cast actual_zeroMult_positive χ hq hp ((hS p).mp hh).1)
      _ ≤ _ := hmass'
  obtain ⟨h,hl,hr,hsep⟩ := midpoint_clearance_with_boundary S v
  let d := 1/((S.card:ℝ)+1)
  have hd : 0<d := by dsimp [d]; positivity
  have hδ : 1/((13/12)*M+1)≤d :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  refine ⟨h,by linarith,by linarith,?_⟩
  intro p hpZ
  by_cases hs : p∈S
  · exact hδ.trans (hsep p hs)
  · have hh : 1<|p.im-v| := lt_of_not_ge (fun he => hs ((hS p).mpr ⟨hpZ,he⟩))
    have he : p.im-v< -1 ∨ 1<p.im-v := by
      rcases le_total 0 (p.im-v) with hpos | hneg
      · right; rwa [abs_of_nonneg hpos] at hh
      · left; rw [abs_of_nonpos hneg] at hh; linarith
    apply hδ.trans
    rcases he with hleft | hright
    · exact (show d≤ -(p.im-h) by linarith).trans (neg_le_abs _)
    · exact (show d≤p.im-h by linarith).trans (le_abs_self _)

#print axioms midpoint_clearance_with_boundary
#print axioms actual_quantitative_height


-- One positive mass pays both near and far paired differences.
-- Earlier separate near/outer sums charged M twice. Pointwise
-- domination by a COMMON coefficient removes the second charge.
open Dashi.GRHEPPerronPairedExact Dashi.GRHEPDivisorFiberExact
open Dashi.GRHEPReflectedBudgetExact

theorem paired_mass_pointwise {s w p : ℂ} {h M : ℝ}
    (hM : 1/2≤M)
    (hsep : 1/((13/12)*M+1)≤|p.im-h|)
    (hline : p.re=1/2) (hs : s.im=h)
    (hw : w.re=2) (hwi : w.im=h) (hD : ‖w-s‖≤3) :
    ‖(s-p)⁻¹-(w-p)⁻¹‖≤
      (13/6)*((13/12)*M+1)*reflectedMass (p.im-h) := by
  let J := (13/12:ℝ)*M
  let y := p.im-h
  have hJ : 1/2≤J := by dsimp [J]; linarith
  have hd : 0<1/(J+1) := by positivity
  have hsi : |y|≤‖s-p‖ := by
    have H := Complex.abs_im_le_norm (s-p)
    rw [Complex.sub_im,hs] at H
    simpa [y,abs_sub_comm] using H
  have hwi' : |y|≤‖w-p‖ := by
    have H := Complex.abs_im_le_norm (w-p)
    rw [Complex.sub_im,hwi] at H
    simpa [y,abs_sub_comm] using H
  have hwr : (3/2:ℝ)≤‖w-p‖ := by
    have H := Complex.abs_re_le_norm (w-p)
    rw [Complex.sub_re,hw,hline] at H
    norm_num at H
    exact H
  change ‖(s-p)⁻¹-(w-p)⁻¹‖≤(13/6)*(J+1)*reflectedMass y
  by_cases hy : |y|≤1
  · have H := paired_norm_bound hd (by norm_num : (0:ℝ)<3/2)
      (hsep.trans hsi) hwr hD
    have he : 3/((1/(J+1))*(3/2))=2*(J+1) := by
      field_simp [show J+1≠0 by linarith] <;> ring
    rw [he] at H
    have hm := reflected_near y hy
    apply H.trans
    have hp := mul_le_mul_of_nonneg_left hm
      (show 0≤(13/6:ℝ)*(J+1) by positivity)
    nlinarith only [hp]
  · have hy1 : 1≤|y| := le_of_lt (lt_of_not_ge hy)
    have hy0 : 0<|y| := by linarith
    have H := paired_norm_bound hy0 hy0 hsi hwi' hD
    rw [show |y|*|y|=y^2 by rw [← pow_two,sq_abs]] at H
    apply H.trans
    have ho := reflected_outer y hy1
    apply ho.trans
    apply mul_le_mul_of_nonneg_right _ (reflectedMass_nonneg y)
    linarith

theorem actual_paired_height_budget {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1<q) (hp : χ.IsPrimitive)
    (hGRH : ∀ p, IsNontrivialZeroL χ p → p.re=1/2)
    {T h σ : ℝ} (hT : 10≤T) (hh1 : T-1≤|h|) (hh2 : |h|≤T+1)
    (hσ : -1≤σ ∧ σ≤3)
    (hsep : ∀ p, IsNontrivialZeroL χ p →
      1/((13/12)*(Real.log ((q:ℝ)*(T+1))+0.5)+1)≤|p.im-h|) :
    let M := Real.log ((q:ℝ)*(T+1))+0.5
    let J := (13/12:ℝ)*M
    ‖logDeriv (completedLSym χ) (point σ h)-
      logDeriv (completedLSym χ) (point 2 h)‖≤2*J*(J+1) := by
  dsimp
  let M := Real.log ((q:ℝ)*(T+1))+0.5
  let J := (13/12:ℝ)*M
  let C := (13/6:ℝ)*(J+1)
  let s := point σ h
  let w := point 2 h
  have hqR : (2:ℝ)≤q := by exact_mod_cast (show 2≤q by omega)
  have hM : 1/2≤M := by
    dsimp [M]
    have H := Real.log_nonneg (show 1≤(q:ℝ)*(T+1) by nlinarith [mul_nonneg
      (show 0≤(q:ℝ)-2 by linarith) (show 0≤T+1 by linarith)])
    linarith
  have hJ : 1/2≤J := by dsimp [J]; linarith
  have hC : 0≤C := by dsimp [C]; positivity
  have hsep0 : 0<1/(J+1) := by positivity
  have hs : completedLSym χ s≠0 := by
    intro h
    have hZ := (completedLSym_eq_zero_iff hq hp).mp h
    have H := hsep s hZ
    simp [s] at H
    exact (not_le_of_gt hsep0) H
  have hw : completedLSym χ w≠0 :=
    Dashi.GRHEPActualReflectionExact.completed_ne_of_re_outside χ hq hp
      (Or.inr (by simp [w]))
  have hD : ‖w-s‖≤3 := by
    have he : w-s=((2-σ:ℝ):ℂ) := by
      apply Complex.ext <;> simp [w,s,point] <;> ring
    rw [he,Complex.norm_real,Real.norm_eq_abs,abs_le]
    constructor <;> linarith [hσ.1,hσ.2]
  have hMass := actual_mass_band_cap χ hq hp hGRH hT hh1 hh2
  have hsum := (massTerm_summable χ hq hp hGRH h).hasSum.mul_left C
  have hpoint (p : Carrier χ hq hp) :
      ‖(zeroMultL χ p:ℂ)*((s-(p:ℂ))⁻¹-(w-(p:ℂ))⁻¹)‖≤
      C*massTerm χ hq hp h p := by
    have hZ : IsNontrivialZeroL χ p := by
      simpa only [LZeros_carrier,Set.mem_setOf_eq] using p.2
    have H := paired_mass_pointwise (s:=s) (w:=w) (p:=(p:ℂ))
      hM (hsep p hZ) (hGRH p hZ) (by simp [s]) (by simp [w])
      (by simp [w]) hD
    rw [norm_mul,Complex.norm_natCast]
    unfold massTerm
    dsimp [C,J]
    have H' := mul_le_mul_of_nonneg_left H (Nat.cast_nonneg (α:=ℝ) (zeroMultL χ p))
    nlinarith only [H']
  have H := tsum_of_norm_bounded hsum hpoint
  have hpaired := completed_paired_actual χ hq hp (completed_order_actual χ hq hp) hs hw
  change ‖logDeriv (completedLSym χ) s-logDeriv (completedLSym χ) w‖≤2*J*(J+1)
  rw [hpaired]
  simp only [one_div] at H ⊢
  apply H.trans
  change C*mass χ hq hp h≤_
  have H' := mul_le_mul_of_nonneg_left hMass hC
  dsimp [C,J] at H' ⊢
  nlinarith only [H']

#print axioms paired_mass_pointwise
#print axioms actual_paired_height_budget


-- Once the actual archimedean difference is bounded, the completed
-- paired budget transports to the uncompleted original F with no
-- separate near/outer mass hypothesis. The remaining analytic
-- producer is precisely this digamma difference on [-1,3].
theorem actual_horizontal_logDeriv_from_arch {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1<q) (hp : χ.IsPrimitive)
    (hGRH : ∀ p, IsNontrivialZeroL χ p → p.re=1/2)
    {T h σ : ℝ} (hT : 10≤T) (hh1 : T-1≤|h|) (hh2 : |h|≤T+1)
    (hσ : -1≤σ ∧ σ≤3)
    (hsep : ∀ p, IsNontrivialZeroL χ p →
      1/((13/12)*(Real.log ((q:ℝ)*(T+1))+0.5)+1)≤|p.im-h|)
    (A : ℝ)
    (harch : ‖(Complex.digamma ((point σ h+(parity χ:ℂ))/2)-
        Complex.digamma ((point 2 h+(parity χ:ℂ))/2))/2‖≤A) :
    let J := (13/12:ℝ)*(Real.log ((q:ℝ)*(T+1))+0.5)
    ‖logDeriv χ.LFunction (point σ h)‖≤2*J*(J+1)+1+A := by
  dsimp
  let s := point σ h
  let w := point 2 h
  let J := (13/12:ℝ)*(Real.log ((q:ℝ)*(T+1))+0.5)
  have hh : h≠0 := by
    intro he
    rw [he,abs_zero] at hh1
    linarith
  have hqR : (2:ℝ)≤q := by exact_mod_cast (show 2≤q by omega)
  have hJ : 0≤J := by
    dsimp [J]
    have H := Real.log_nonneg (show 1≤(q:ℝ)*(T+1) by nlinarith [mul_nonneg
      (show 0≤(q:ℝ)-2 by linarith) (show 0≤T+1 by linarith)])
    linarith
  have hs : completedLSym χ s≠0 := by
    intro he
    have H := hsep s ((completedLSym_eq_zero_iff hq hp).mp he)
    change 1/(J+1)≤|s.im-h| at H
    simp [s] at H
    have hpos : 0<1/(J+1) := by positivity
    linarith
  have hw : completedLSym χ w≠0 :=
    Dashi.GRHEPActualReflectionExact.completed_ne_of_re_outside χ hq hp
      (Or.inr (by simp [w]))
  have hnon (t : ℝ) : ∀ n : ℕ, (point t h+(parity χ:ℂ))/2≠-(n:ℂ) := by
    intro n he
    have H := congrArg Complex.im he
    simp [Complex.div_ofNat_im] at H
    exact hh (by linarith)
  have hLs := actual_logDeriv_off_poles χ hq hp hs (hnon σ)
  have hLw := actual_logDeriv_off_poles χ hq hp hw (hnon 2)
  have hpair := actual_paired_height_budget χ hq hp hGRH hT hh1 hh2 hσ hsep
  have hright := Dashi.GRHEPShiftedWidthMassExact.logDeriv_sharp_right
    χ (ne_one_of_primitive hq hp) (c:=2) (by norm_num) h
  change ‖logDeriv χ.LFunction w‖≤1 at hright
  let D := logDeriv (completedLSym χ) s-logDeriv (completedLSym χ) w
  let E := (Complex.digamma ((s+(parity χ:ℂ))/2)-
    Complex.digamma ((w+(parity χ:ℂ))/2))/2
  have he : logDeriv χ.LFunction s = D+logDeriv χ.LFunction w-E := by
    dsimp [D,E]
    linear_combination hLs-hLw
  change ‖logDeriv χ.LFunction s‖≤2*J*(J+1)+1+A
  rw [he]
  have H1 := norm_add_le D (logDeriv χ.LFunction w)
  have H2 := norm_sub_le (D+logDeriv χ.LFunction w) E
  change ‖D‖≤2*J*(J+1) at hpair
  change ‖E‖≤A at harch
  linarith

#print axioms actual_horizontal_logDeriv_from_arch


open Dashi.GRHEPShiftedWidthMassExact

theorem actual_horizontal_logDeriv {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1<q) (hp : χ.IsPrimitive)
    (hGRH : ∀ p, IsNontrivialZeroL χ p → p.re=1/2)
    {T h σ : ℝ} (hT : 10≤T) (hh1 : T-1≤|h|) (hh2 : |h|≤T+1)
    (hσ : -1≤σ ∧ σ≤3)
    (hsep : ∀ p, IsNontrivialZeroL χ p →
      1/((13/12)*(Real.log ((q:ℝ)*(T+1))+0.5)+1)≤|p.im-h|) :
    let J := (13/12:ℝ)*(Real.log ((q:ℝ)*(T+1))+0.5)
    ‖logDeriv χ.LFunction (point σ h)‖≤
      2*J*(J+1)+1+6/|h|^2+3*Real.pi/(4*|h|) := by
  let u := (point σ h+(parity χ:ℂ))/2
  let v := (point 2 h+(parity χ:ℂ))/2
  have hk := parity_le_one' χ
  have hkr : (0:ℝ)≤parity χ := Nat.cast_nonneg _
  have hu : -1/2≤u.re := by
    simp [u,point,Complex.div_ofNat_re]; linarith [hσ.1]
  have hv : -1/2≤v.re := by
    simp [v,point,Complex.div_ofNat_re]; linarith
  have hui : u.im=h/2 := by simp [u,point,Complex.div_ofNat_im]
  have hvi : v.im=h/2 := by simp [v,point,Complex.div_ofNat_im]
  have hB : 0<|u.im| := by rw [hui,abs_div]; norm_num; linarith
  have he : u-v=(((σ-2)/2:ℝ):ℂ) := by
    apply Complex.ext <;> simp [u,v,point,Complex.div_ofNat_re,Complex.div_ofNat_im] <;> ring
  have hD : ‖u-v‖≤3/2 := by
    rw [he,Complex.norm_real,Real.norm_eq_abs,abs_le]
    constructor <;> linarith [hσ.1,hσ.2]
  have H := digamma_same_height_difference hu hv (hui.trans hvi.symm) hB hD
  rw [hui,abs_div] at H
  norm_num at H
  have hh : 0<|h| := by linarith
  have harch : ‖(Complex.digamma u-Complex.digamma v)/2‖≤
      6/|h|^2+3*Real.pi/(4*|h|) := by
    convert H using 1 <;> field_simp [hh.ne'] <;> ring
  have H' := actual_horizontal_logDeriv_from_arch χ hq hp hGRH hT hh1 hh2 hσ hsep _ harch
  dsimp at H' ⊢
  linarith

-- Concavity comparison at the inner radius, without differentiating
-- a quotient. Both logarithms have positive real arguments.
theorem far_log_ratio {d r : ℝ} (hd : 0<d) (hr : d≤r) :
    Real.log ((r+2)/2)/r≤Real.log ((d+2)/2)/d := by
  have hr0 : 0<r := hd.trans_le hr
  have h1 := Real.log_le_sub_one_of_pos (show 0<(r+2)/(d+2) by positivity)
  have he : Real.log ((r+2)/(d+2)) =
      Real.log ((r+2)/2)-Real.log ((d+2)/2) := by
    rw [Real.log_div (by positivity : (r+2:ℝ)≠0) (by positivity : (d+2:ℝ)≠0),
      Real.log_div (by positivity : (r+2:ℝ)≠0) (by norm_num : (2:ℝ)≠0),
      Real.log_div (by positivity : (d+2:ℝ)≠0) (by norm_num : (2:ℝ)≠0)]
    ring
  rw [he] at h1
  have h2 := Real.one_sub_inv_le_log_of_pos (show 0<(d+2)/2 by positivity)
  have h3 : d/(d+2)≤Real.log ((d+2)/2) := by
    convert h2 using 1 <;> field_simp <;> ring
  have h4 : Real.log ((r+2)/2)-Real.log ((d+2)/2)≤(r-d)/(d+2) := by
    convert h1 using 1 <;> field_simp <;> ring
  have h5 := mul_le_mul_of_nonneg_left h4 hd.le
  have h6 := mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr hr)
  apply (div_le_div_iff₀ hr0 hd).2
  have hh : d*((r-d)/(d+2))=(r-d)*(d/(d+2)) := by ring
  rw [hh] at h5
  nlinarith only [h5,h6]

-- Actual kernel norm in the literal sharp cutoff, no smoothing.
theorem actual_integrand_norm {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : 0<x) (s : ℂ) :
    ‖actualIntegrand χ x s‖=
      ‖logDeriv χ.LFunction s‖*(Real.exp (Real.log x*s.re)/‖s‖) := by
  unfold actualIntegrand
  rw [norm_mul,norm_neg,norm_div,Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'),
    ← Complex.ofReal_log hx.le,Complex.norm_exp]
  simp [Complex.mul_re]

-- Reuse the original kernel's finite interval integration pattern,
-- but integrate the actual analytic L-function integrand.
theorem actual_horizontal_exp_bound {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1<q) (hp : χ.IsPrimitive)
    {x l r h C : ℝ} (hx : 1<x) (hlr : l≤r) (hh : h≠0) (hC : 0≤C)
    (hn : ∀ t∈Set.Icc l r, χ.LFunction (point t h)≠0)
    (hcap : ∀ t∈Set.Ioo l r, ‖actualIntegrand χ x (point t h)‖≤C*Real.exp (Real.log x*t)) :
    ‖HIntegral' (actualIntegrand χ x) l r h‖≤
      C*Real.exp (Real.log x*r)/(2*Real.pi*Real.log x) := by
  have hL : 0<Real.log x := Real.log_pos hx
  have hc : ContinuousOn (fun t : ℝ => actualIntegrand χ x (point t h)) (Set.uIcc l r) := by
    intro t ht
    rw [Set.uIcc_of_le hlr] at ht
    have hs : point t h≠0 := by
      intro he
      have H := congrArg Complex.im he
      exact hh (by simpa [point] using H)
    exact ((actual_integrand_diff χ hq hp (by linarith : 0<x) hs (hn t ht)).continuousAt.comp
      (by fun_prop)).continuousWithinAt
  have hm : Continuous (fun t : ℝ => C*Real.exp (Real.log x*t)) := by fun_prop
  have H := intervalIntegral.norm_integral_le_integral_norm
    (f:=fun t : ℝ => actualIntegrand χ x (point t h)) (μ:=volume) hlr
  have H' := intervalIntegral.integral_mono_on_of_le_Ioo hlr
    hc.norm.intervalIntegrable hm.intervalIntegrable hcap
  have hder (t : ℝ) : HasDerivAt
      (fun u => C*Real.exp (Real.log x*u)/Real.log x)
      (C*Real.exp (Real.log x*t)) t := by
    have hd := ((Real.hasDerivAt_exp (Real.log x*t)).comp t
      ((hasDerivAt_id t).const_mul (Real.log x))).const_mul C
    convert hd.div_const (Real.log x) using 1
    field_simp [hL.ne'] <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t)
    hm.intervalIntegrable] at H'
  have hmaj := (H.trans H').trans (show
      C*Real.exp (Real.log x*r)/Real.log x-C*Real.exp (Real.log x*l)/Real.log x≤
      C*Real.exp (Real.log x*r)/Real.log x by
    have H0 : 0≤C*Real.exp (Real.log x*l)/Real.log x := by positivity
    linarith)
  unfold HIntegral' HIntegral
  rw [norm_smul]
  have hf : ‖(1/(2*(Real.pi:ℂ)*I):ℂ)‖=1/(2*Real.pi) := by
    simp [norm_div,norm_mul,Complex.norm_real,abs_of_pos Real.pi_pos]
  rw [hf]
  have H'' := mul_le_mul_of_nonneg_left hmaj (show 0≤1/(2*Real.pi) by positivity)
  convert H'' using 1 <;> ring

-- Far-left weight is divided by the actual |s| BEFORE integration.
-- The logarithm/radius ratio decreases, so no unbounded log factor
-- remains in the finite horizontal tail.
theorem actual_far_horizontal_point {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1<q) (hp : χ.IsPrimitive)
    {x T h σ : ℝ} (hx : 1<x) (hT : 10≤T)
    (hh : T-1≤|h|) (hσ : σ < -1) :
    ‖actualIntegrand χ x (point σ h)‖≤
      ((3*Real.log ((T+1)/2)+Real.log q+Real.log Real.pi+4.570+8/(T-1))/(T-1))*
      Real.exp (Real.log x*σ) := by
  let s := point σ h
  let d := T-1
  let r := ‖s‖
  let w := (s+(parity χ:ℂ))/2
  let z := (1-s+(parity χ:ℂ))/2
  have hd : 0<d := by dsimp [d]; linarith
  have hdr : d≤r := hh.trans (by simpa [s] using Complex.abs_im_le_norm s)
  have hr : 0<r := hd.trans_le hdr
  have hk : (parity χ:ℝ)≤1 := by exact_mod_cast parity_le_one' χ
  have hw : ‖w‖≤(r+2)/2 := by
    dsimp [w]
    rw [norm_div,Complex.norm_two]
    have H := norm_add_le s (parity χ:ℂ)
    rw [Complex.norm_natCast] at H
    linarith
  have hz : ‖z‖≤(r+2)/2 := by
    dsimp [z]
    rw [norm_div,Complex.norm_two]
    have H := norm_add_le (1-s) (parity χ:ℂ)
    rw [Complex.norm_natCast] at H
    have H' := norm_sub_le (1:ℂ) s
    rw [norm_one] at H'
    linarith
  have hwp : 0<‖w‖ := by
    have H := Complex.abs_im_le_norm w
    have hi : w.im=h/2 := by simp [w,s,point,Complex.div_ofNat_im]
    rw [hi,abs_div] at H
    norm_num at H
    linarith
  have hzp : 0<‖z‖ := by
    have H := Complex.abs_im_le_norm z
    have hi : z.im= -h/2 := by simp [z,s,point,Complex.div_ofNat_im]
    rw [hi,abs_div,abs_neg] at H
    norm_num at H
    linarith
  have hlogs := add_le_add (Real.log_le_log hwp hw) (Real.log_le_log hzp hz)
  have hq0 : (1:ℝ)≤q := by exact_mod_cast (show 1≤q by omega)
  have hQ := Real.log_nonneg hq0
  have hP := Real.log_nonneg (by linarith [Real.pi_gt_three] : 1≤Real.pi)
  have hconst : |Real.log q-Real.log Real.pi|≤Real.log q+Real.log Real.pi := by
    rw [abs_le]; constructor <;> linarith
  have h8 : 8/|h|≤8/d := div_le_div_of_nonneg_left (by norm_num) hd hh
  have H := actual_lemma26_no_gamma χ hq hp (s:=s) (by simpa [s] using hσ)
    (show 2<|s.im| by simp [s]; linarith)
  change ‖logDeriv χ.LFunction s‖≤
    |Real.log q-Real.log Real.pi|+1.5*(Real.log ‖w‖+Real.log ‖z‖)+3.570+8/|h| at H
  let C := Real.log q+Real.log Real.pi+4.570+8/d
  have hC : 0≤C := by dsimp [C]; positivity
  have H' : ‖logDeriv χ.LFunction s‖≤3*Real.log ((r+2)/2)+C := by
    dsimp [C]; linarith
  have hdiv := div_le_div_of_nonneg_right H' hr.le
  have hratio := far_log_ratio hd hdr
  have hCD := div_le_div_of_nonneg_left hC hd hdr
  have hfin : ‖logDeriv χ.LFunction s‖/r≤(3*Real.log ((d+2)/2)+C)/d := by
    rw [add_div,mul_div_assoc] at hdiv ⊢
    linarith
  rw [actual_integrand_norm χ (by linarith : 0<x)]
  change ‖logDeriv χ.LFunction s‖*(Real.exp (Real.log x*σ)/r)≤_
  have H'' := mul_le_mul_of_nonneg_right hfin (Real.exp_pos (Real.log x*σ)).le
  convert H'' using 1
  · ring
  · dsimp [d,C]
    rw [show T-1+2=T+1 by ring]
    ring

#print axioms actual_horizontal_logDeriv
#print axioms actual_horizontal_exp_bound
#print axioms actual_far_horizontal_point


-- All horizontal points are regular once actual nontrivial heights
-- have positive clearance. Real Gamma zeros cannot occur at h≠0.
theorem actual_horizontal_nonzero {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1<q) (hp : χ.IsPrimitive)
    {h : ℝ} (hh : h≠0)
    (hclear : ∀ p, IsNontrivialZeroL χ p → p.im≠h) (σ : ℝ) :
    χ.LFunction (point σ h)≠0 := by
  intro hL
  rcases (actual_L_zero_iff χ hq hp _).mp hL with hZ | ⟨j,hj⟩
  · exact hclear _ hZ (by simp [point])
  · have H := congrArg Complex.im hj
    simp [point,Complex.mul_im] at H
    exact hh H

def epNearBudget (q : ℕ) (T : ℝ) : ℝ :=
  let M := Real.log ((q:ℝ)*(T+1))+0.5
  let J := (13/12:ℝ)*M
  2*J*(J+1)+1+6/(T-1)^2+3*Real.pi/(4*(T-1))

def epFarBudget (q : ℕ) (T : ℝ) : ℝ :=
  3*Real.log ((T+1)/2)+Real.log q+Real.log Real.pi+4.570+8/(T-1)

theorem epNearBudget_nonneg {q : ℕ} (hq : 1<q) {T : ℝ} (hT : 10≤T) :
    0≤epNearBudget q T := by
  have hqR : (2:ℝ)≤q := by exact_mod_cast (show 2≤q by omega)
  have hM : 0≤Real.log ((q:ℝ)*(T+1))+0.5 := by
    have H := Real.log_nonneg (show 1≤(q:ℝ)*(T+1) by
      nlinarith [mul_nonneg (show 0≤(q:ℝ)-2 by linarith) (show 0≤T+1 by linarith)])
    linarith
  have hd : 0<T-1 := by linarith
  unfold epNearBudget
  positivity

theorem epFarBudget_nonneg {q : ℕ} (hq : 1<q) {T : ℝ} (hT : 10≤T) :
    0≤epFarBudget q T := by
  have hqR : (1:ℝ)≤q := by exact_mod_cast (show 1≤q by omega)
  have h1 := Real.log_nonneg hqR
  have h2 := Real.log_nonneg (show 1≤(T+1)/2 by linarith)
  have h3 := Real.log_nonneg (show 1≤Real.pi by linarith [Real.pi_gt_three])
  have hd : 0<T-1 := by linarith
  unfold epFarBudget
  positivity

theorem actual_selected_horizontal_integral {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1<q) (hp : χ.IsPrimitive)
    (hGRH : ∀ p, IsNontrivialZeroL χ p → p.re=1/2)
    {x T h c : ℝ} (hx : 1<x) (hT : 10≤T)
    (hh1 : T-1≤|h|) (hh2 : |h|≤T+1)
    (hc : 1<c ∧ c≤3)
    (hsep : ∀ p, IsNontrivialZeroL χ p →
      1/((13/12)*(Real.log ((q:ℝ)*(T+1))+0.5)+1)≤|p.im-h|)
    (N : ℕ) (hN : 2≤N) :
    ‖HIntegral' (actualIntegrand χ x) (-((N:ℝ)+1/2)) c h‖≤
      epNearBudget q T*Real.exp (Real.log x*c)/(2*Real.pi*(T-1)*Real.log x)+
      epFarBudget q T*Real.exp (-Real.log x)/(2*Real.pi*(T-1)*Real.log x) := by
  let l := -((N:ℝ)+1/2)
  let d := T-1
  let G := actualIntegrand χ x
  have hd : 0<d := by dsimp [d]; linarith
  have hl : l≤-1 := by
    have H : (2:ℝ)≤N := by exact_mod_cast hN
    dsimp [l]; linarith
  have hc' : (-1:ℝ)≤c := by linarith [hc.1]
  have hh : h≠0 := by
    intro he
    rw [he,abs_zero] at hh1
    linarith
  have hJ : 0≤(13/12:ℝ)*(Real.log ((q:ℝ)*(T+1))+0.5) := by
    have hqR : (2:ℝ)≤q := by exact_mod_cast (show 2≤q by omega)
    have H := Real.log_nonneg (show 1≤(q:ℝ)*(T+1) by
      nlinarith [mul_nonneg (show 0≤(q:ℝ)-2 by linarith) (show 0≤T+1 by linarith)])
    linarith
  have hclear : ∀ p, IsNontrivialZeroL χ p → p.im≠h := by
    intro p hpZ he
    have H := hsep p hpZ
    rw [he,sub_self,abs_zero] at H
    have hpos : 0<1/((13/12)*(Real.log ((q:ℝ)*(T+1))+0.5)+1) := by positivity
    linarith
  have hn := actual_horizontal_nonzero χ hq hp hh hclear
  have hR := epNearBudget_nonneg hq hT
  have hF := epFarBudget_nonneg hq hT
  have hnear : ∀ t∈Set.Ioo (-1:ℝ) c,
      ‖G (point t h)‖≤(epNearBudget q T/d)*Real.exp (Real.log x*t) := by
    intro t ht
    have H := actual_horizontal_logDeriv χ hq hp hGRH hT hh1 hh2
      ⟨ht.1.le,ht.2.le.trans hc.2⟩ hsep
    dsimp at H
    have h6 : 6/|h|^2≤6/d^2 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact pow_le_pow_left₀ hd.le hh1 2
    have hpi : 3*Real.pi/(4*|h|)≤3*Real.pi/(4*d) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hh1 (by norm_num))
    have H' : ‖logDeriv χ.LFunction (point t h)‖≤epNearBudget q T := by
      unfold epNearBudget
      linarith
    have hs : d≤‖point t h‖ := hh1.trans (by simpa [point] using Complex.abs_im_le_norm (point t h))
    have H'' := (div_le_div_of_nonneg_right H' (norm_nonneg _)).trans
      (div_le_div_of_nonneg_left hR hd hs)
    have H''' := mul_le_mul_of_nonneg_right H'' (Real.exp_pos (Real.log x*t)).le
    dsimp [G]
    rw [actual_integrand_norm χ (by linarith : 0<x)]
    simp only [point_re]
    convert H''' using 1 <;> ring
  have hfar : ∀ t∈Set.Ioo l (-1:ℝ),
      ‖G (point t h)‖≤(epFarBudget q T/d)*Real.exp (Real.log x*t) := by
    intro t ht
    exact actual_far_horizontal_point χ hq hp hx hT hh1 ht.2
  have hA := actual_horizontal_exp_bound χ hq hp hx hl hh (div_nonneg hF hd.le)
    (fun t _ => hn t) hfar
  have hB := actual_horizontal_exp_bound χ hq hp hx hc' hh (div_nonneg hR hd.le)
    (fun t _ => hn t) hnear
  have hi (u v : ℝ) : IntervalIntegrable (fun t : ℝ => G (point t h)) volume u v := by
    apply Continuous.intervalIntegrable
    apply continuous_iff_continuousAt.mpr
    intro t
    have hs : point t h≠0 := by
      intro he
      have H := congrArg Complex.im he
      exact hh (by simpa [point] using H)
    exact (actual_integrand_diff χ hq hp (by linarith : 0<x) hs (hn t)).continuousAt.comp (by fun_prop)
  have hsplit : HIntegral' G l c h=HIntegral' G l (-1) h+HIntegral' G (-1) c h := by
    unfold HIntegral' HIntegral
    rw [← smul_add,intervalIntegral.integral_add_adjacent_intervals (hi l (-1)) (hi (-1) c)]
    rfl
  change ‖HIntegral' G l c h‖≤_
  rw [hsplit]
  apply (norm_add_le _ _).trans
  have hAB := add_le_add hA hB
  convert hAB using 1
  rw [show Real.log x*(-1) = -Real.log x by ring]
  dsimp [d]
  ring

-- The right vertical line is regular and the endpoint changes lie
-- on two intervals of length at most two each.
theorem actual_right_segment_bound {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1<q) (hp : χ.IsPrimitive)
    {x c d u v : ℝ} (hx : 0<x) (hc : 1<c) (hd : 0<d)
    (habs : ∀ t∈Set.uIcc u v, d≤|t|) :
    ‖VIntegral' (actualIntegrand χ x) c u v‖≤
      |v-u|*Real.exp (Real.log x*c)/(2*Real.pi*d*(c-1)) := by
  have H := intervalIntegral.norm_integral_le_of_norm_le_const
    (f:=fun t : ℝ => actualIntegrand χ x (point c t)) (a:=u) (b:=v)
    (C:=Real.exp (Real.log x*c)/(d*(c-1))) (fun t ht => by
      have hF := logDeriv_sharp_right χ (ne_one_of_primitive hq hp) hc t
      have hnorm : d≤‖point c t‖ := (habs t (Set.uIoc_subset_uIcc ht)).trans
        (by simpa [point] using Complex.abs_im_le_norm (point c t))
      rw [actual_integrand_norm χ hx,point_re]
      have hP := div_le_div_of_nonneg_left (Real.exp_pos (Real.log x*c)).le hd hnorm
      have H' := mul_le_mul hF hP (by positivity) (by positivity)
      convert H' using 1 <;> ring)
  unfold VIntegral' VIntegral
  have hf : ‖(1/(2*(Real.pi:ℂ)*I):ℂ)‖=1/(2*Real.pi) := by
    simp [norm_div,norm_mul,Complex.norm_real,abs_of_pos Real.pi_pos]
  rw [norm_smul,norm_smul,hf,Complex.norm_I,one_mul]
  have H' := mul_le_mul_of_nonneg_left H (show 0≤1/(2*Real.pi) by positivity)
  convert H' using 1 <;> ring

theorem actual_right_cutoff_difference {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1<q) (hp : χ.IsPrimitive)
    {x c T a b : ℝ} (hx : 0<x) (hc : 1<c) (hT : 10≤T)
    (ha : -(T+1)≤a ∧ a≤-(T-1)) (hb : T-1≤b ∧ b≤T+1) :
    ‖actualPerron χ x c (T+1)-VIntegral' (actualIntegrand χ x) c a b‖≤
      2*Real.exp (Real.log x*c)/(Real.pi*(T-1)*(c-1)) := by
  let G := actualIntegrand χ x
  let d := T-1
  have hd : 0<d := by dsimp [d]; linarith
  have hi (u v : ℝ) : IntervalIntegrable (fun t : ℝ => G (point c t)) volume u v := by
    apply Continuous.intervalIntegrable
    apply continuous_iff_continuousAt.mpr
    intro t
    have hs : point c t≠0 := by
      intro he
      have H := congrArg Complex.re he
      simp [point] at H
      linarith
    have hn := DirichletCharacter.LFunction_ne_zero_of_one_le_re χ
      (Or.inl (ne_one_of_primitive hq hp)) (s:=point c t) (by simp [point]; linarith)
    exact (actual_integrand_diff χ hq hp hx hs hn).continuousAt.comp (by fun_prop)
  have hadd (u v w : ℝ) :
      VIntegral' G c u v+VIntegral' G c v w=VIntegral' G c u w := by
    unfold VIntegral' VIntegral
    rw [← smul_add,← smul_add,intervalIntegral.integral_add_adjacent_intervals (hi u v) (hi v w)]
    rfl
  have hA := actual_right_segment_bound χ hq hp hx hc hd (u:=-(T+1)) (v:=a) (by
    intro t ht
    rw [Set.uIcc_of_le ha.1] at ht
    rw [abs_of_nonpos (by linarith [ht.2,ha.2])]
    dsimp [d]; linarith [ht.2,ha.2])
  have hB := actual_right_segment_bound χ hq hp hx hc hd (u:=b) (v:=T+1) (by
    intro t ht
    rw [Set.uIcc_of_le hb.2] at ht
    rw [abs_of_nonneg (by linarith [ht.1,hb.1])]
    dsimp [d]; linarith [ht.1,hb.1])
  have he : actualPerron χ x c (T+1)-VIntegral' G c a b=
      VIntegral' G c (-(T+1)) a+VIntegral' G c b (T+1) := by
    unfold actualPerron
    change VIntegral' G c (-(T+1)) (T+1)-VIntegral' G c a b=_
    linear_combination -(hadd (-(T+1)) a b)-(hadd (-(T+1)) b (T+1))
  rw [he]
  apply (norm_add_le _ _).trans
  have hsum := add_le_add hA hB
  rw [abs_of_nonneg (by linarith [ha.1]),abs_of_nonneg (by linarith [hb.2])] at hsum
  have hlength : a- -(T+1)+(T+1-b)≤4 := by linarith [ha.2,hb.1]
  have H := mul_le_mul_of_nonneg_right hlength
    (show 0≤Real.exp (Real.log x*c)/(2*Real.pi*d*(c-1)) by positivity)
  apply hsum.trans
  dsimp [d] at H ⊢
  convert H using 1 <;> ring

#print axioms actual_selected_horizontal_integral
#print axioms actual_right_cutoff_difference


-- The full actual contour error with the original symmetric closed
-- height inventory. Selection, local remainders, every edge, prefix
-- limit, omitted band are internal producers. No supplied contour bound.
theorem actual_closed_contour_budget {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1<q) (hp : χ.IsPrimitive)
    (hGRH : ∀ p, IsNontrivialZeroL χ p → p.re=1/2)
    {x c T : ℝ} (hx : 1<x) (hc : 1<c ∧ c≤3) (hT : 10≤T) :
    ‖actualPerron χ x c (T+1)+
      (originLaurentConstant χ hq hp+((1-parity χ:ℕ):ℂ)*(Real.log x:ℂ))+
      (∑ p∈closedHeightZeros (LZeros (LSeam_of hq hp)) (T+1),
        (zeroMultL χ p:ℂ)*((x:ℂ)^p/p))-
      (∑' j : ℕ,trivialResidue x (parity χ) j)‖≤
      2*Real.exp (Real.log x*c)/(Real.pi*(T-1)*(c-1))+
      epNearBudget q T*Real.exp (Real.log x*c)/(Real.pi*(T-1)*Real.log x)+
      epFarBudget q T*Real.exp (-Real.log x)/(Real.pi*(T-1)*Real.log x)+
      Real.sqrt x*((13/6)*(Real.log ((q:ℝ)*(T+1))+0.5))/(T-1) := by
  classical
  have hT0 : 0≤T := by linarith
  obtain ⟨a,ha1,ha2,ha⟩ := actual_quantitative_height χ hq hp hGRH hT
    (v:=-T) (by rw [abs_neg,abs_of_nonneg hT0])
  obtain ⟨b,hb1,hb2,hb⟩ := actual_quantitative_height χ hq hp hGRH hT
    (v:=T) (abs_of_nonneg hT0)
  have ha0 : a<0 := by linarith
  have hb0 : 0<b := by linarith
  have ha' : -(T+1)≤a ∧ a≤-(T-1) := by constructor <;> linarith
  have hb' : T-1≤b ∧ b≤T+1 := ⟨hb1.le,hb2.le⟩
  have hqR : (2:ℝ)≤q := by exact_mod_cast (show 2≤q by omega)
  have hM : 0≤Real.log ((q:ℝ)*(T+1))+0.5 := by
    have H := Real.log_nonneg (show 1≤(q:ℝ)*(T+1) by
      nlinarith [mul_nonneg (show 0≤(q:ℝ)-2 by linarith) (show 0≤T+1 by linarith)])
    linarith
  have hδ : 0<1/((13/12)*(Real.log ((q:ℝ)*(T+1))+0.5)+1) := by positivity
  have hclear : ∀ p, IsNontrivialZeroL χ p → p.im≠a ∧ p.im≠b := by
    intro p hpZ
    constructor
    · intro he
      have H := ha p hpZ
      rw [he,sub_self,abs_zero] at H
      linarith
    · intro he
      have H := hb p hpZ
      rw [he,sub_self,abs_zero] at H
      linarith
  let C := epNearBudget q T*Real.exp (Real.log x*c)/(2*Real.pi*(T-1)*Real.log x)+
    epFarBudget q T*Real.exp (-Real.log x)/(2*Real.pi*(T-1)*Real.log x)
  have hA (N : ℕ) (hN : 2≤N) :
      ‖HIntegral' (actualIntegrand χ x) (-((N:ℝ)+1/2)) c a‖≤C := by
    apply actual_selected_horizontal_integral χ hq hp hGRH hx hT _ _ hc ha N hN
    · rw [abs_of_neg ha0]; linarith
    · rw [abs_of_neg ha0]; linarith
  have hB (N : ℕ) (hN : 2≤N) :
      ‖HIntegral' (actualIntegrand χ x) (-((N:ℝ)+1/2)) c b‖≤C := by
    apply actual_selected_horizontal_integral χ hq hp hGRH hx hT _ _ hc hb N hN
    · rw [abs_of_pos hb0]; linarith
    · rw [abs_of_pos hb0]; linarith
  have H := actual_contour_residual_limit χ hq hp hx hc.1 ha0 hb0 hclear C C hA hB
  have hR := actual_right_cutoff_difference χ hq hp (by linarith : 0<x) hc.1 hT ha' hb'
  have hO := actual_omitted_band χ hq hp (by linarith : 0<x) hGRH hT ha' hb'
  let V := VIntegral' (actualIntegrand χ x) c a b
  let J := actualPerron χ x c (T+1)
  let O := originLaurentConstant χ hq hp+((1-parity χ:ℕ):ℂ)*(Real.log x:ℂ)
  let S := ∑ p∈actualStrip χ hq hp a b,(zeroMultL χ p:ℂ)*((x:ℂ)^p/p)
  let Z := ∑ p∈closedHeightZeros (LZeros (LSeam_of hq hp)) (T+1),
    (zeroMultL χ p:ℂ)*((x:ℂ)^p/p)
  let P := ∑' j : ℕ,trivialResidue x (parity χ) j
  change ‖V+O+S-P‖≤C+C at H
  change ‖J-V‖≤_ at hR
  change ‖Z-S‖≤_ at hO
  change ‖J+O+Z-P‖≤_
  rw [show J+O+Z-P=(J-V)+(V+O+S-P)+(Z-S) by ring]
  have h1 := norm_add_le (J-V) (V+O+S-P)
  have h2 := norm_add_le ((J-V)+(V+O+S-P)) (Z-S)
  have hC : C+C=
      epNearBudget q T*Real.exp (Real.log x*c)/(Real.pi*(T-1)*Real.log x)+
      epFarBudget q T*Real.exp (-Real.log x)/(Real.pi*(T-1)*Real.log x) := by dsimp [C]; ring
  linarith

-- Actual integer sharp explicit formula before the existing final
-- decimal comparison. b_a and the literal trivial series stay INSIDE
-- the residual exactly as in the original Theorem29 predicate.
theorem actual_integer_explicit_formula_budget {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1<q) (hp : χ.IsPrimitive)
    (hGRH : ∀ p, IsNontrivialZeroL χ p → p.re=1/2)
    {x : ℕ} (hx : 2≤x) {T : ℝ} (hT : 10≤T) :
    let L := Real.log (x:ℝ)
    ‖charPsiHalf χ x+
      (originLaurentConstant χ hq hp+((1-parity χ:ℕ):ℂ)*(L:ℂ))+
      (∑ p∈closedHeightZeros (LZeros (LSeam_of hq hp)) (T+1),
        (zeroMultL χ p:ℂ)*(((x:ℝ):ℂ)^p/p))-
      (∑' j : ℕ,trivialResidue x (parity χ) j)‖≤
      0.8*Real.sqrt x*L+
      (1.363*(x:ℝ)*L^2+12.294*(x:ℝ)*L+
        12.624*Real.sqrt x*L+0.893*Real.sqrt x+L+1)/(T+1)+
      2*Real.exp 1*x*L/(Real.pi*(T-1))+
      Real.exp 1*x*epNearBudget q T/(Real.pi*(T-1)*L)+
      epFarBudget q T/(Real.pi*(T-1)*x*L)+
      Real.sqrt x*((13/6)*(Real.log ((q:ℝ)*(T+1))+0.5))/(T-1) := by
  classical
  dsimp
  let L := Real.log (x:ℝ)
  let c := 1+1/L
  have hxR : (2:ℝ)≤x := by exact_mod_cast hx
  have hx1 : (1:ℝ)<x := by linarith
  have hL : 0<L := Real.log_pos hx1
  have hc : 1<c ∧ c≤3 := by
    constructor
    · dsimp [c]; positivity
    · have hL2 := ep_round_log_two.1.trans (Real.log_le_log (by norm_num) hxR)
      have h : 1/(Real.log (x:ℝ))≤1/(0.69314718:ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL2
      dsimp [c,L]; norm_num at h; linarith
  have H := actual_closed_contour_budget χ hq hp hGRH hx1 hc hT
  have hE := actual_half_error_integer_rounded χ hq hp hx
    (T:=T+1) (by linarith)
  have hExp : Real.exp (L*c)=Real.exp 1*(x:ℝ) := by
    have he : L*c=L+1 := by dsimp [c]; field_simp [hL.ne']; ring
    rw [he,Real.exp_add,Real.exp_log (by linarith : 0<(x:ℝ)),mul_comm]
  have hInv : Real.exp (-L)=1/(x:ℝ) := by
    rw [Real.exp_neg,Real.exp_log (by linarith : 0<(x:ℝ)),one_div]
  have hc' : c-1=1/L := by dsimp [c]; ring
  let A := actualPerron χ x c (T+1)
  let O := originLaurentConstant χ hq hp+((1-parity χ:ℕ):ℂ)*(L:ℂ)
  let Z := ∑ p∈closedHeightZeros (LZeros (LSeam_of hq hp)) (T+1),
    (zeroMultL χ p:ℂ)*(((x:ℝ):ℂ)^p/p)
  let P := ∑' j : ℕ,trivialResidue x (parity χ) j
  change ‖A+O+Z-P‖≤_ at H
  change ‖A-charPsiHalf χ x‖≤_ at hE
  rw [norm_sub_rev] at hE
  change ‖charPsiHalf χ x+O+Z-P‖≤_
  rw [show charPsiHalf χ x+O+Z-P=(charPsiHalf χ x-A)+(A+O+Z-P) by ring]
  apply (norm_add_le _ _).trans
  have HH := add_le_add hE H
  change ‖charPsiHalf χ x-A‖+‖A+O+Z-P‖≤_ at HH
  apply HH.trans
  rw [show Real.log (x:ℝ)=L from rfl,hExp,hInv,hc']
  have hd : 0<T-1 := by linarith
  have hx0 : (x:ℝ)≠0 := by positivity
  field_simp [hL.ne',hd.ne',Real.pi_ne_zero,hx0] <;> ring_nf

#print axioms actual_closed_contour_budget
#print axioms actual_integer_explicit_formula_budget


-- Recover the actual fixed Laurent coefficient from the completed
-- derivative at zero. Positive-real Gamma arguments only in the
-- limit, including the even case after the exact recurrence.
private theorem digamma_continuous_pos {z : ℂ} (hz : 0<z.re) :
    ContinuousAt Complex.digamma z := by
  let S := {w : ℂ | 0<w.re}
  have hS : IsOpen S := isOpen_lt continuous_const Complex.continuous_re
  have hD : DifferentiableOn ℂ Complex.Gamma S := by
    intro w hw
    apply DifferentiableAt.differentiableWithinAt
    apply Complex.differentiableAt_Gamma
    intro n he
    have H := congrArg Complex.re he
    simp at H
    change 0<w.re at hw
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have ha := hD.analyticAt (hS.mem_nhds hz)
  have hn : Complex.Gamma z≠0 := by
    apply Complex.Gamma_ne_zero
    intro n he
    have H := congrArg Complex.re he
    simp at H
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  rw [Complex.digamma_def,logDeriv_apply]
  exact (ha.deriv.div ha hn).continuousAt

theorem originLaurentConstant_completed {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1<q) (hp : χ.IsPrimitive) :
    originLaurentConstant χ hq hp =
      logDeriv χ.LFunction 2+(parity χ:ℂ)+
      (logDeriv (completedLSym χ) 0-logDeriv (completedLSym χ) 2) := by
  let a := parity χ
  let m : ℕ := 1-a
  let D := logDeriv (completedLSym χ)
  let F := logDeriv χ.LFunction
  let C : ℂ := (Real.log q:ℂ)/2-(Real.log Real.pi:ℂ)/2
  let z := fun s : ℂ => (s+(a:ℂ))/2+(m:ℂ)
  have ha := parity_le_one' χ
  have hm : a=0 ∨ a=1 := by dsimp [a]; omega
  have hD0 := Dashi.GRHEPActualHadamardExact.completed_origin_ne χ hq hp
  have hD2 := Dashi.GRHEPActualReflectionExact.completed_ne_of_re_outside χ hq hp
    (z:=(2:ℂ)) (Or.inr (by norm_num))
  have hDa := (differentiable_completedLSym (ne_one_of_primitive hq hp)).analyticAt (0:ℂ)
  have hDc : ContinuousAt D 0 := by
    change ContinuousAt (fun s => deriv (completedLSym χ) s/completedLSym χ s) 0
    exact (hDa.deriv.div hDa hD0).continuousAt
  have hz0 : 0<(z 0).re := by
    rcases hm with h | h <;> norm_num [z,m,h,Complex.div_ofNat_re]
  have hzcont : ContinuousAt (fun s => Complex.digamma (z s)) 0 :=
    (digamma_continuous_pos hz0).comp (by fun_prop)
  obtain ⟨R,d,hR,hF⟩ := originLaurentConstant_spec χ hq hp
  have hreg : Tendsto (fun s : ℂ => F s-(m:ℂ)/s) (𝓝[≠] (0:ℂ))
      (𝓝 (originLaurentConstant χ hq hp)) := by
    have H := (tendsto_const_nhds : Tendsto (fun _ : ℂ => originLaurentConstant χ hq hp) (𝓝[≠] (0:ℂ)) (𝓝 (originLaurentConstant χ hq hp))).add
      (((continuousAt_id (x:=(0:ℂ))).tendsto.mono_left nhdsWithin_le_nhds).mul hR)
    simp only [zero_mul,add_zero] at H
    apply H.congr'
    filter_upwards [hF] with s hs
    change F s=(m:ℂ)/s+originLaurentConstant χ hq hp+s*R s at hs
    rw [hs]
    ring
  have hreg' : Tendsto (fun s : ℂ => F s-(m:ℂ)/s) (𝓝[≠] (0:ℂ))
      (𝓝 (D 0-C-Complex.digamma (z 0)/2)) := by
    have H := ((hDc.tendsto.mono_left nhdsWithin_le_nhds).sub
      (tendsto_const_nhds : Tendsto (fun _ : ℂ => C) (𝓝[≠] (0:ℂ)) (𝓝 C))).sub
      ((hzcont.tendsto.mono_left nhdsWithin_le_nhds).div_const 2)
    apply H.congr'
    have hcomp : ∀ᶠ s in 𝓝 (0:ℂ), completedLSym χ s≠0 :=
      hDa.continuousAt.eventually_ne hD0
    have hsmall : ∀ᶠ s : ℂ in 𝓝 (0:ℂ), ‖s‖<1 :=
      by simpa [Metric.mem_ball,dist_zero_right] using (Metric.ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ)<1))
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hcomp,
      mem_nhdsWithin_of_mem_nhds hsmall] with s hs hcs hsm
    have hs0 : s≠0 := by simpa using hs
    have hnp : ∀ n : ℕ, (s+(a:ℂ))/2≠-(n:ℂ) := by
      intro n he
      have he' : s=-(a:ℂ)-2*(n:ℂ) := by linear_combination 2*he
      rcases hm with ha0 | ha1
      · by_cases hn : n=0
        · exact hs0 (by simpa [ha0,hn] using he')
        · have hn' : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
          rw [he',ha0] at hsm
          simp [norm_mul,Complex.norm_natCast] at hsm
          linarith
      · rw [he',ha1] at hsm
        have hh : |s.re|≤‖s‖ := Complex.abs_re_le_norm s
        rw [he',ha1] at hh
        simp [Complex.mul_re] at hh
        rw [abs_of_nonpos (by linarith [Nat.cast_nonneg (α:=ℝ) n])] at hh
        linarith [Nat.cast_nonneg (α:=ℝ) n]
    have HF := actual_logDeriv_off_poles χ hq hp hcs hnp
    change D s-C-Complex.digamma (z s)/2=F s-(m:ℂ)/s
    rcases hm with ha0 | ha1
    · have he := Complex.digamma_apply_add_one ((s+(a:ℂ))/2) hnp
      have hm1 : m=1 := by simp [m,ha0]
      dsimp [z]
      rw [hm1,Nat.cast_one,he]
      simp only [ha0,Nat.cast_zero,add_zero] at HF ⊢
      dsimp [F,D,C] at *
      rw [HF]
      field_simp [hs0] <;> ring
    · have hm0 : m=0 := by simp [m,ha1]
      dsimp [z]
      rw [hm0,Nat.cast_zero,add_zero,zero_div,sub_zero]
      dsimp [F,D,C]
      rw [HF]
      ring
  have hb := tendsto_nhds_unique hreg hreg'
  have hnp2 : ∀ n : ℕ, ((2:ℂ)+(a:ℂ))/2≠-(n:ℂ) := by
    intro n he
    have H := congrArg Complex.re he
    simp [Complex.div_ofNat_re] at H
    linarith [Nat.cast_nonneg (α:=ℝ) a,Nat.cast_nonneg (α:=ℝ) n]
  have HF := actual_logDeriv_off_poles χ hq hp hD2 hnp2
  rw [hb]
  change D 0-C-Complex.digamma (z 0)/2=F 2+(a:ℂ)+(D 0-D 2)
  rcases hm with ha0 | ha1
  · dsimp [z,m,F,D,C]
    simp [ha0] at HF ⊢
    rw [HF]
    ring
  · have H := Complex.digamma_apply_add_one (1/2:ℂ) (fun n he => by
      have hr := congrArg Complex.re he
      norm_num at hr
      linarith [Nat.cast_nonneg (α:=ℝ) n])
    have he : (2+(a:ℂ))/2=(1/2:ℂ)+1 := by rw [ha1]; norm_num
    rw [he,H] at HF
    dsimp [z,m,F,D,C]
    simp [ha1] at HF ⊢
    rw [HF]
    norm_num
    ring

-- Paired kernel at 0 and 2 has the same reflected majorant at
-- height 0. Use the existing squared scalar inequality.
theorem actual_laurent_pair_point {p : ℂ} (hr : p.re=1/2) :
    ‖1/(0-p)-1/(2-p)‖≤2*reflectedMass p.im := by
  have hp : p≠0 := by intro he; rw [he] at hr; norm_num at hr
  have hp2 : (2:ℂ)-p≠0 := by
    intro he
    have H := congrArg Complex.re he
    simp [hr] at H
  have he : 1/(0-p)-1/(2-p)= -2/(p*(2-p)) := by
    field_simp [hp,hp2] <;> ring
  rw [he,norm_div,norm_mul,norm_neg,Complex.norm_two]
  have h1 : ‖p‖^2=1/4+p.im^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,hr]; ring
  have h2 : ‖(2:ℂ)-p‖^2=9/4+p.im^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [hr,Complex.sub_re,Complex.sub_im]
    ring
  have H := reflected_laurent_sq p.im
  have H' : (2/(‖p‖*‖(2:ℂ)-p‖))^2≤(2*reflectedMass p.im)^2 := by
    rw [div_pow,mul_pow,h1,h2]
    norm_num
    exact H
  exact (sq_le_sq₀ (by positivity) (by positivity : 0≤2*reflectedMass p.im)).mp H'

theorem actual_originLaurent_bound {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1<q) (hp : χ.IsPrimitive)
    (hGRH : ∀ p, IsNontrivialZeroL χ p → p.re=1/2) :
    ‖originLaurentConstant χ hq hp‖≤2*Real.log q+7+parity χ := by
  let D := logDeriv (completedLSym χ)
  have h0 := Dashi.GRHEPActualHadamardExact.completed_origin_ne χ hq hp
  have h2 := Dashi.GRHEPActualReflectionExact.completed_ne_of_re_outside χ hq hp
    (z:=(2:ℂ)) (Or.inr (by norm_num))
  have hP := completed_paired_actual χ hq hp (completed_order_actual χ hq hp) h0 h2
  have hsum := (massTerm_summable χ hq hp hGRH 0).hasSum.mul_left (2:ℝ)
  have hpoint (p : Carrier χ hq hp) :
      ‖(zeroMultL χ p:ℂ)*(1/(0-(p:ℂ))-1/(2-(p:ℂ)))‖≤
        2*massTerm χ hq hp 0 p := by
    have hZ : IsNontrivialZeroL χ p := by simpa only [LZeros_carrier,Set.mem_setOf_eq] using p.2
    rw [norm_mul,Complex.norm_natCast]
    have H := mul_le_mul_of_nonneg_left (actual_laurent_pair_point (hGRH p hZ))
      (Nat.cast_nonneg (α:=ℝ) (zeroMultL χ p))
    simpa [massTerm,mul_assoc,mul_left_comm,mul_comm] using H
  have hnorm := tsum_of_norm_bounded hsum hpoint
  have hD : ‖D 0-D 2‖≤2*mass χ hq hp 0 := by
    change ‖logDeriv (completedLSym χ) 0-logDeriv (completedLSym χ) 2‖≤_
    rw [hP]
    exact hnorm
  have HM := shiftedMass_cap χ hq hp hGRH (w:=3/2) (by norm_num) 0
  rw [← mass_eq_shifted χ hq hp 0] at HM
  have hlog : Real.log (9:ℝ)=2*Real.log 3 := by
    rw [show (9:ℝ)=3^2 by norm_num,Real.log_pow]
    norm_num
  norm_num at HM
  rw [hlog] at HM
  have hpLog := Real.log_le_log (by norm_num : (0:ℝ)<3)
    (show 3≤2*Real.pi by linarith [Real.pi_gt_three])
  have hM : mass χ hq hp 0≤Real.log q+3 := by linarith
  have hF := logDeriv_sharp_right χ (ne_one_of_primitive hq hp) (c:=2) (by norm_num) 0
  norm_num at hF
  rw [originLaurentConstant_completed χ hq hp]
  have hA := norm_add_le (logDeriv χ.LFunction 2) (parity χ:ℂ)
  rw [Complex.norm_natCast] at hA
  have hB := norm_add_le (logDeriv χ.LFunction 2+(parity χ:ℂ)) (D 0-D 2)
  linarith

#print axioms originLaurentConstant_completed
#print axioms actual_originLaurent_bound


-- Same original EP Theorem29 normalized target, after division of
-- the residual beyond 2.074 sqrt(x) log(x) by x^.423/log(x).
def ep29Target (L Q : ℝ) : ℝ :=
  let V := Real.log (Q+L)
  let E := Real.exp (-L/2)
  1.363*L^3+14.712*L^2+18.610*L*V+(2.382*Q+8.018)*L+
  127.562*V^2+(32.449*Q-1.720)*V+2.064*Q^2+6.570*Q+79.146+
  E*L*(13.962*L+8.4*V+1.255*Q+8.510)

def ep29RawNormalized (L Q : ℝ) : ℝ :=
  let p := Real.exp (0.577*L)
  let H := p+9.509
  let d := p+7.509
  let f := p/H
  let g := p/d
  let E := Real.exp (-L/2)
  let M := Q+Real.log H+0.5
  let J := (13/12:ℝ)*M
  f*(1.363*L^3+12.294*L^2+12.624*E*L^2+0.893*E*L+E^2*L*(L+1))+
  2*Real.exp 1/Real.pi*g*L^2+
  Real.exp 1/Real.pi*g*(2*J*(J+1)+1+6/d^2+3*Real.pi/(4*d))+
  g*E*L*(13/6)*M+
  g*Real.exp (-2*L)/Real.pi*(3*Real.log (H/2)+Q+Real.log Real.pi+4.570+8/d)

-- Single GLOBAL polynomial, not a compact interval grid. The new
-- Perron and one-mass budgets make every coefficient positive.
theorem ep29_global_polynomial {L Q : ℝ} (hL : 0≤L) (hQ : 0≤Q) :
    let M := Q+0.577*L+2.6
    14.026*L^2+0.866*((169/72)*M^2+(13/6)*M+2)+2*Q+4 <
      14.712*L^2+(2.382*Q+17.323)*L+2.064*Q^2+22.7945*Q+110.1765 := by
  dsimp
  have H : 14.712*L^2+(2.382*Q+17.323)*L+2.064*Q^2+22.7945*Q+110.1765-
      (14.026*L^2+0.866*((169/72)*(Q+0.577*L+2.6)^2+
        (13/6)*(Q+0.577*L+2.6)+2)+2*Q+4) =
      (333254567/36000000000)*L^2+(652871/18000000)*L*Q+
      (912731333/90000000)*L+(1127/36000)*Q^2+
      (375667/45000)*Q+77242517/900000 := by ring
  have hp : 0<(333254567/36000000000:ℝ)*L^2+(652871/18000000)*L*Q+
      (912731333/90000000)*L+(1127/36000)*Q^2+
      (375667/45000)*Q+77242517/900000 := by positivity
  linarith

theorem ep29_height_lower {L : ℝ} (hL : Real.log 2≤L) :
    1.491≤Real.exp (0.577*L) := by
  have hl := ep_round_log_two.1.trans hL
  have h := Real.sum_le_exp_of_nonneg (x:=(0.3999:ℝ)) (by norm_num) 6
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  exact (show (1.491:ℝ)≤Real.exp 0.3999 by linarith).trans
    (Real.exp_le_exp.mpr (by linarith))

theorem ep29_scalar_global {L Q : ℝ} (hL : Real.log 2≤L) (hQ : 1≤Q) :
    ep29RawNormalized L Q < ep29Target L Q := by
  let p := Real.exp (0.577*L)
  let H := p+9.509
  let d := p+7.509
  let f := p/H
  let g := p/d
  let E := Real.exp (-L/2)
  let M := Q+Real.log H+0.5
  let J := (13/12:ℝ)*M
  let M0 := Q+0.577*L+2.6
  let V := Real.log (Q+L)
  let R := (169/72:ℝ)*M0^2+(13/6)*M0+2
  have hl := ep_round_log_two.1.trans hL
  have hL0 : 0≤L := by linarith
  have hQ0 : 0≤Q := by linarith
  have hp := ep29_height_lower hL
  have hp0 : 0<p := Real.exp_pos _
  have hd : 9≤d := by dsimp [d,p]; linarith
  have hd0 : 0<d := by linarith
  have hH : 1≤H := by dsimp [H]; linarith
  have hH0 : 0<H := by linarith
  have hf0 : 0≤f := by dsimp [f]; positivity
  have hg0 : 0≤g := by dsimp [g]; positivity
  have hf : f≤1 := (div_le_iff₀ hH0).2 (by dsimp [H]; linarith)
  have hg : g≤1 := (div_le_iff₀ hd0).2 (by dsimp [d]; linarith)
  have hE : 0<E := Real.exp_pos _
  have hEL : 0≤E*L := by positivity
  have h2 := Real.sum_le_exp_of_nonneg (x:=(2.1:ℝ)) (by norm_num) 7
  norm_num [Finset.sum_range_succ,Nat.factorial] at h2
  have h8 : 8≤Real.exp 2.1 := by linarith
  have hHp : H≤p*Real.exp 2.1 := by
    have h7 : 9.509≤7*p := by dsimp [p]; linarith
    have H' := mul_le_mul_of_nonneg_left h8 hp0.le
    dsimp [H]; linarith
  have hlogH : Real.log H≤0.577*L+2.1 := by
    have HH := Real.log_le_log hH0 hHp
    rw [Real.log_mul hp0.ne' (Real.exp_pos _).ne',Real.log_exp] at HH
    dsimp [p] at HH
    rwa [Real.log_exp] at HH
  have hM : 0≤M := by dsimp [M]; linarith [Real.log_nonneg hH]
  have hM0 : 0≤M0 := by dsimp [M0]; positivity
  have hMM : M≤M0 := by dsimp [M,M0]; linarith
  have hJ : 0≤J := by dsimp [J]; positivity
  have he := ep_round_exp_one.2.trans (by norm_num : (2.7182818285:ℝ)≤2.718282)
  have hpi := ib_pi.1
  have hpi' := ib_pi.2
  have hepi : Real.exp 1/Real.pi≤0.866 := by
    apply (div_le_iff₀ Real.pi_pos).2
    linarith
  have hV : 1/2≤V := by
    have hs : (Real.exp (1/2))^2=Real.exp 1 := by
      rw [pow_two,← Real.exp_add]; norm_num
    have h65 : Real.exp (1/2)≤1.65 := by
      by_contra! h
      nlinarith [mul_nonneg (sub_nonneg.mpr h.le) (Real.exp_pos (1/2)).le]
    have hqL : Real.exp (1/2)≤Q+L := by linarith
    exact (Real.le_log_iff_exp_le (by linarith : 0<Q+L)).2 hqL
  have hV0 : 0≤V := by linarith
  have hEL1 : E*L≤1 := by
    have hh := Real.sum_le_exp_of_nonneg (x:=L/2) (by positivity) 3
    norm_num [Finset.sum_range_succ,Nat.factorial] at hh
    have he' : L≤Real.exp (L/2) := by nlinarith [sq_nonneg (L/2-1)]
    dsimp [E]
    rw [show -L/2=-(L/2) by ring,Real.exp_neg,← div_eq_inv_mul]
    exact (div_le_iff₀ (Real.exp_pos _)).2 (by simpa using he')
  have hE2 : E^2*L*(L+1)≤2 := by
    have hh := Real.sum_le_exp_of_nonneg hL0 3
    norm_num [Finset.sum_range_succ,Nat.factorial] at hh
    have h' : L*(L+1)≤2*Real.exp L := by linarith
    have he' : E^2=(Real.exp L)⁻¹ := by
      dsimp [E]
      rw [pow_two,← Real.exp_add,show -L/2 + -L/2= -L by ring,Real.exp_neg]
    rw [he']
    have h'' := (div_le_iff₀ (Real.exp_pos L)).2 h'
    convert h'' using 1 <;> ring
  have hd6 : 6/d^2≤6/81 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    nlinarith [mul_nonneg (show 0≤d-9 by linarith) (show 0≤d+9 by linarith)]
  have hdpi : 3*Real.pi/(4*d)≤3*Real.pi/36 := by
    apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
    linarith
  have hA : 6/d^2+3*Real.pi/(4*d)≤1 := by linarith
  have hR : 2*J*(J+1)+1+6/d^2+3*Real.pi/(4*d)≤R := by
    have hsq : M^2≤M0^2 := pow_le_pow_left₀ hM hMM 2
    dsimp [J,R]
    nlinarith only [hsq,hMM,hA]
  have hP0 : 0≤1.363*L^3+12.294*L^2+12.624*E*L^2+0.893*E*L+E^2*L*(L+1) := by positivity
  have hP : f*(1.363*L^3+12.294*L^2+12.624*E*L^2+0.893*E*L+E^2*L*(L+1))≤
      1.363*L^3+12.294*L^2+E*L*(12.624*L+0.893)+2 := by
    have hh := mul_le_mul_of_nonneg_right hf hP0
    nlinarith only [hh,hE2]
  have hgL : g*L^2≤L^2 := by
    simpa using mul_le_mul_of_nonneg_right hg (sq_nonneg L)
  have hRight : 2*Real.exp 1/Real.pi*g*L^2≤1.732*L^2 := by
    have h := mul_le_mul (show 2*(Real.exp 1/Real.pi)≤1.732 by linarith)
      hgL (by positivity) (by norm_num : 0≤(1.732:ℝ))
    convert h using 1 <;> ring
  have hR0 : 0≤R := by dsimp [R]; positivity
  have hRg : g*(2*J*(J+1)+1+6/d^2+3*Real.pi/(4*d))≤R := by
    have H' := mul_le_mul hg hR (by positivity) (by norm_num : 0≤(1:ℝ))
    simpa using H'
  have hNear : Real.exp 1/Real.pi*g*(2*J*(J+1)+1+6/d^2+3*Real.pi/(4*d))≤0.866*R := by
    have hh := mul_le_mul hepi hRg (by positivity) (by norm_num : 0≤(0.866:ℝ))
    convert hh using 1 <;> ring
  have hBand : g*E*L*(13/6)*M≤E*L*(13/6)*M0 := by
    have hh := mul_le_mul hg hMM hM (by norm_num : (0:ℝ)≤1)
    have H' := mul_le_mul_of_nonneg_right hh (show 0≤E*L*(13/6) by positivity)
    convert H' using 1 <;> ring
  have hExpL : 2≤Real.exp L := by
    rw [← Real.exp_log (by norm_num : (0:ℝ)<2)]
    exact Real.exp_le_exp.mpr hL
  have hExp2 : Real.exp (-2*L)≤1/4 := by
    have hh : Real.exp (2*L)=(Real.exp L)^2 := by
      rw [show 2*L=L+L by ring,Real.exp_add,pow_two]
    rw [show -2*L= -(2*L) by ring,Real.exp_neg,hh,← one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (by nlinarith [mul_nonneg (show 0≤Real.exp L-2 by linarith) (Real.exp_pos L).le])
  have hExp2L : Real.exp (-2*L)*L≤1/2 := by
    have hh := Real.add_one_le_exp (2*L)
    rw [show -2*L= -(2*L) by ring,Real.exp_neg,← div_eq_inv_mul]
    exact (div_le_iff₀ (Real.exp_pos _)).2 (by linarith)
  have hLogPi : Real.log Real.pi≤1.2 := by
    have H' := Real.sum_le_exp_of_nonneg (x:=(1.2:ℝ)) (by norm_num) 4
    norm_num [Finset.sum_range_succ,Nat.factorial] at H'
    exact (Real.log_le_iff_le_exp Real.pi_pos).2 (by linarith)
  have hLogHalf : Real.log (H/2)≤0.577*L+2.1 :=
    (Real.log_le_log (by positivity) (by linarith)).trans hlogH
  have hLogHalf0 : 0≤Real.log (H/2) := by
    apply Real.log_nonneg
    dsimp [H]; linarith
  have h8d : 8/d≤8/9 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd
  have hFarC : 3*Real.log (H/2)+Q+Real.log Real.pi+4.570+8/d≤Q+1.731*L+13 := by
    linarith
  have hFarC0 : 0≤3*Real.log (H/2)+Q+Real.log Real.pi+4.570+8/d := by
    have hlogp := Real.log_nonneg (show 1≤Real.pi by linarith)
    positivity
  have hFar : g*Real.exp (-2*L)/Real.pi*
      (3*Real.log (H/2)+Q+Real.log Real.pi+4.570+8/d)≤Q+2 := by
    have h1 := mul_le_mul hg hFarC hFarC0 (by norm_num : (0:ℝ)≤1)
    simp only [one_mul] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-2*L)).le
    have h3 := div_le_div_of_nonneg_right h2 Real.pi_pos.le
    have h4 := mul_le_mul_of_nonneg_right hExp2 (show 0≤Q+13 by positivity)
    have h5 := mul_le_mul_of_nonneg_right hExp2L (by norm_num : (0:ℝ)≤1.731)
    have h6 : (Q+1.731*L+13)*Real.exp (-2*L)≤3*(Q+2) := by
      nlinarith only [h4,h5,hQ0]
    have h7 : (Q+1.731*L+13)*Real.exp (-2*L)/Real.pi≤Q+2 := by
      apply (div_le_iff₀ Real.pi_pos).2
      have hh := mul_le_mul_of_nonneg_right (show (3:ℝ)≤Real.pi by linarith) (show 0≤Q+2 by positivity)
      linarith
    convert h3.trans h7 using 1 <;> ring
  have hDecayC : 12.624*L+0.893+(13/6)*M0≤13.962*L+8.4*V+1.255*Q+8.510+Q := by
    dsimp [M0]
    linarith
  have hDecay : E*L*(12.624*L+0.893)+E*L*(13/6)*M0≤
      E*L*(13.962*L+8.4*V+1.255*Q+8.510)+Q := by
    have hh := mul_le_mul_of_nonneg_left hDecayC hEL
    have hq' := mul_le_mul_of_nonneg_right hEL1 hQ0
    nlinarith only [hh,hq']
  have hPoly := ep29_global_polynomial hL0 hQ0
  dsimp at hPoly
  have hLower1 := mul_le_mul_of_nonneg_left hV (show 0≤18.610*L by positivity)
  have hLower2 : (1/2:ℝ)^2≤V^2 := pow_le_pow_left₀ (by norm_num) hV 2
  have hLower3 := mul_le_mul_of_nonneg_left hV (show 0≤32.449*Q-1.720 by linarith)
  have hTarget : 1.363*L^3+14.712*L^2+(2.382*Q+17.323)*L+
      2.064*Q^2+22.7945*Q+110.1765+
      E*L*(13.962*L+8.4*V+1.255*Q+8.510)≤ep29Target L Q := by
    unfold ep29Target
    change _≤1.363*L^3+14.712*L^2+18.610*L*V+(2.382*Q+8.018)*L+
      127.562*V^2+(32.449*Q-1.720)*V+2.064*Q^2+6.570*Q+79.146+
      E*L*(13.962*L+8.4*V+1.255*Q+8.510)
    nlinarith only [hLower1,hLower2,hLower3]
  apply lt_of_lt_of_le _ hTarget
  unfold ep29RawNormalized
  change f*(1.363*L^3+12.294*L^2+12.624*E*L^2+0.893*E*L+E^2*L*(L+1))+
    2*Real.exp 1/Real.pi*g*L^2+
    Real.exp 1/Real.pi*g*(2*J*(J+1)+1+6/d^2+3*Real.pi/(4*d))+
    g*E*L*(13/6)*M+
    g*Real.exp (-2*L)/Real.pi*(3*Real.log (H/2)+Q+Real.log Real.pi+4.570+8/d)<_
  change 14.026*L^2+0.866*R+2*Q+4<
    14.712*L^2+(2.382*Q+17.323)*L+2.064*Q^2+22.7945*Q+110.1765 at hPoly
  linarith only [hP,hRight,hNear,hBand,hFar,hDecay,hPoly]

#print axioms ep29_global_polynomial
#print axioms ep29_scalar_global


-- Attach the global scalar proof to the ACTUAL integer contour.
-- W=x/(p log x)=x^.423/log x; use the quotient form to avoid an
-- additional arbitrary-real-power normalization interface.
open Dashi.GRHEPNarrowHeightScalarExact

theorem actual_integer_theorem29 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 3≤q) (hp : χ.IsPrimitive)
    (hGRH : ∀ p, IsNontrivialZeroL χ p → p.re=1/2)
    {x : ℕ} (hx : 2≤x) :
    let L := Real.log (x:ℝ)
    let Q := Real.log (q:ℝ)
    ‖charPsiHalf χ x+
      (originLaurentConstant χ (show 1<q by omega) hp+
        ((1-parity χ:ℕ):ℂ)*(L:ℂ))+
      (∑ p∈closedHeightZeros (LZeros (LSeam_of (show 1<q by omega) hp)) (epCutoff L),
        (zeroMultL χ p:ℂ)*(((x:ℝ):ℂ)^p/p))-
      (∑' j : ℕ,trivialResidue x (parity χ) j)‖ <
      0.8*Real.sqrt x*L+
      ((x:ℝ)/(Real.exp (0.577*L)*L))*ep29Target L Q := by
  dsimp
  let L := Real.log (x:ℝ)
  let Q := Real.log (q:ℝ)
  let p := Real.exp (0.577*L)
  let T := p+8.509
  let H := p+9.509
  let d := p+7.509
  let E := Real.exp (-L/2)
  let W := (x:ℝ)/(p*L)
  have hxR : (2:ℝ)≤x := by exact_mod_cast hx
  have hqR : (3:ℝ)≤q := by exact_mod_cast hq
  have hx0 : 0<(x:ℝ) := by linarith
  have hq0 : 0<(q:ℝ) := by linarith
  have hL : 0<L := Real.log_pos (by linarith)
  have hL2 : Real.log 2≤L := Real.log_le_log (by norm_num) hxR
  have hQ : 1≤Q := by
    have h := Real.log_le_log (by norm_num : (0:ℝ)<3) hqR
    dsimp [Q]; linarith [Real.log_three_gt_d9]
  have hp0 : 0<p := Real.exp_pos _
  have hW : 0<W := by dsimp [W]; positivity
  have hT : 10≤T := by
    have hh := ep29_height_lower hL2
    dsimp [T,p]; linarith
  have hH : 0<H := by dsimp [H]; positivity
  have hd : 0<d := by dsimp [d]; positivity
  have hTH : T+1=H := by dsimp [T,H]; ring
  have hTd : T-1=d := by dsimp [T,d]; ring
  have hcut : epCutoff L=H := rfl
  have hS : 0<Real.sqrt (x:ℝ) := Real.sqrt_pos.2 hx0
  have hSq : (Real.sqrt (x:ℝ))^2=x := Real.sq_sqrt hx0.le
  have hEs : E*Real.sqrt (x:ℝ)=1 := by
    have h := Real.exp_log hS
    rw [Real.log_sqrt hx0.le] at h
    have he : E=(Real.exp (L/2))⁻¹ := by dsimp [E]; rw [show -L/2= -(L/2) by ring,Real.exp_neg]
    rw [he,h,inv_mul_cancel₀ hS.ne']
  have hXE : (x:ℝ)*E=Real.sqrt (x:ℝ) := by
    calc
      _ = (Real.sqrt (x:ℝ))^2*E := by rw [hSq]
      _ = Real.sqrt (x:ℝ)*(E*Real.sqrt (x:ℝ)) := by ring
      _ = _ := by rw [hEs,mul_one]
  have hXE2 : (x:ℝ)*E^2=1 := by
    calc
      _ = ((x:ℝ)*E)*E := by ring
      _ = _ := by rw [hXE,mul_comm,hEs]
  have hExp2 : Real.exp (-2*L)=1/(x:ℝ)^2 := by
    rw [show -2*L= -(L+L) by ring,Real.exp_neg,Real.exp_add]
    dsimp [L]
    rw [Real.exp_log hx0,← pow_two,one_div]
  have hLog : Real.log ((q:ℝ)*(T+1))=Q+Real.log H := by
    rw [hTH,Real.log_mul hq0.ne' hH.ne']
  have hR := actual_integer_explicit_formula_budget χ (show 1<q by omega) hp hGRH hx hT
  dsimp at hR
  rw [hTH,hTd] at hR
  have hN : W*ep29RawNormalized L Q =
      (1.363*(x:ℝ)*L^2+12.294*(x:ℝ)*L+
        12.624*Real.sqrt x*L+0.893*Real.sqrt x+L+1)/H+
      2*Real.exp 1*x*L/(Real.pi*d)+
      Real.exp 1*x*epNearBudget q T/(Real.pi*d*L)+
      epFarBudget q T/(Real.pi*d*x*L)+
      Real.sqrt x*((13/6)*(Real.log ((q:ℝ)*(T+1))+0.5))/d := by
    unfold ep29RawNormalized epNearBudget epFarBudget
    change W*(p/H*(1.363*L^3+12.294*L^2+12.624*E*L^2+0.893*E*L+
      E^2*L*(L+1))+2*Real.exp 1/Real.pi*(p/d)*L^2+
      Real.exp 1/Real.pi*(p/d)*(2*((13/12)*(Q+Real.log H+0.5))*
        ((13/12)*(Q+Real.log H+0.5)+1)+1+6/d^2+3*Real.pi/(4*d))+
      (p/d)*E*L*(13/6)*(Q+Real.log H+0.5)+
      (p/d)*Real.exp (-2*L)/Real.pi*(3*Real.log (H/2)+Q+Real.log Real.pi+4.570+8/d))=_
    rw [hExp2,hLog,hTd,hTH]
    dsimp [W]
    field_simp [hp0.ne',hL.ne',hH.ne',hd.ne',Real.pi_ne_zero,hx0.ne']
    ring_nf
    nlinarith [hXE,hXE2,hSq]
  have hScl := ep29_scalar_global hL2 hQ
  have hW' := mul_lt_mul_of_pos_left hScl hW
  change ‖charPsiHalf χ x+_+_ - _‖ < 0.8*Real.sqrt x*L+W*ep29Target L Q
  rw [hcut]
  apply lt_of_le_of_lt hR
  rw [hN] at hW'
  linarith

-- Recover the full Chebyshev cutoff, not the half-weight proxy.
-- The actual trivial series is at most 2/3 for either parity x>=2.
theorem actual_trivial_series_small {x : ℝ} (hx : 2≤x) {k : ℕ} (hk : k≤1) :
    ‖∑' j : ℕ,trivialResidue x k j‖≤2/3 := by
  have hx1 : 1<x := by linarith
  have hx0 : 0<x := by linarith
  have hL : 0<Real.log x := Real.log_pos hx1
  have hkR : (k:ℝ)≤1 := by exact_mod_cast hk
  have H := trivialResidue_tail_bound hx1 hk 0
  simp only [add_zero,pow_zero,mul_one] at H
  have h1 : Real.exp (((k:ℝ)-2)*Real.log x)≤1/2 := by
    calc
      _ ≤ Real.exp (-Real.log x) := Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hkR) hL.le])
      _ = 1/x := by rw [Real.exp_neg,Real.exp_log hx0,one_div]
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hx
  have h2 : Real.exp (-2*Real.log x)≤1/4 := by
    rw [show -2*Real.log x= -(Real.log x+Real.log x) by ring,
      Real.exp_neg,Real.exp_add,Real.exp_log hx0,← pow_two,← one_div]
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) hx0.le]
  apply H.trans
  apply (div_le_iff₀ (by linarith : 0<1-Real.exp (-2*Real.log x))).2
  linarith

theorem actual_primitive_integer_budget {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 3≤q) (hp : χ.IsPrimitive)
    (hGRH : ∀ p, IsNontrivialZeroL χ p → p.re=1/2)
    {x : ℕ} (hx : 2≤x) :
    let L := Real.log (x:ℝ)
    let Q := Real.log (q:ℝ)
    ‖charPsi χ x‖ <
      0.8*Real.sqrt x*L+
      ((x:ℝ)/(Real.exp (0.577*L)*L))*ep29Target L Q+
      Real.sqrt x*lemma30Target L Q+
      (1.5-(parity χ:ℝ))*L+2*Q+7+parity χ+2/3 := by
  classical
  dsimp
  let L := Real.log (x:ℝ)
  let Q := Real.log (q:ℝ)
  let O := originLaurentConstant χ (show 1<q by omega) hp+
    ((1-parity χ:ℕ):ℂ)*(L:ℂ)
  let Z := ∑ p∈closedHeightZeros (LZeros (LSeam_of (show 1<q by omega) hp)) (epCutoff L),
        (zeroMultL χ p:ℂ)*(((x:ℝ):ℂ)^p/p)
  let P := ∑' j : ℕ,trivialResidue x (parity χ) j
  have hxR : (2:ℝ)≤x := by exact_mod_cast hx
  have hL : 0≤L := Real.log_nonneg (by linarith)
  have hpar := parity_le_one' χ
  have hB := actual_integer_theorem29 χ hq hp hGRH hx
  have hZ := actual_lemma30 χ hq hp hGRH hxR
  have hO := actual_originLaurent_bound χ (show 1<q by omega) hp hGRH
  have hP := actual_trivial_series_small hxR hpar
  have hJump := charPsi_half_jump χ x
  have hOn : ‖O‖≤2*Q+7+parity χ+(1-(parity χ:ℝ))*L := by
    have H := norm_add_le (originLaurentConstant χ (show 1<q by omega) hp)
      (((1-parity χ:ℕ):ℂ)*(L:ℂ))
    rw [norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hL,
      Nat.cast_sub hpar,Nat.cast_one] at H
    dsimp [O,Q]
    linarith
  let A := charPsiHalf χ x+O+Z-P
  have H1 := norm_add_le (charPsi χ x-charPsiHalf χ x) A
  have H2 := norm_sub_le ((charPsi χ x-charPsiHalf χ x)+A) O
  have H3 := norm_sub_le ((charPsi χ x-charPsiHalf χ x)+A-O) Z
  have H4 := norm_add_le ((charPsi χ x-charPsiHalf χ x)+A-O-Z) P
  have he : (charPsi χ x-charPsiHalf χ x)+A-O-Z+P=charPsi χ x := by dsimp [A]; ring
  rw [he] at H4
  change ‖A‖ < _ at hB
  change ‖Z‖ < _ at hZ
  change ‖P‖≤_ at hP
  linarith

#print axioms actual_integer_theorem29
#print axioms actual_primitive_integer_budget


-- For odd primitive characters the same canonical b is literally
-- F(0), the exact odd Laurent input of the progression receiver.
theorem actual_odd_origin_eq {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1<q) (hp : χ.IsPrimitive)
    (ha : parity χ=1) :
    originLaurentConstant χ hq hp=logDeriv χ.LFunction 0 := by
  have hL : χ.LFunction 0≠0 := by
    intro h
    rcases (actual_L_zero_iff χ hq hp (0:ℂ)).mp h with hZ | ⟨j,hj⟩
    · have H := hZ.2.1
      norm_num at H
    · have H := congrArg Complex.re hj
      simp [ha,Complex.mul_re] at H
      linarith [Nat.cast_nonneg (α:=ℝ) j]
  have hA := (DirichletCharacter.differentiable_LFunction
    (ne_one_of_primitive hq hp)).analyticAt (0:ℂ)
  have hc : ContinuousAt (logDeriv χ.LFunction) 0 := by
    change ContinuousAt (fun s => deriv χ.LFunction s/χ.LFunction s) 0
    exact (hA.deriv.div hA hL).continuousAt
  obtain ⟨R,d,hR,hF⟩ := originLaurentConstant_spec χ hq hp
  have hb : Tendsto (fun s : ℂ => originLaurentConstant χ hq hp+s*R s)
      (𝓝[≠] (0:ℂ)) (𝓝 (originLaurentConstant χ hq hp)) := by
    have H := (tendsto_const_nhds : Tendsto (fun _ : ℂ => originLaurentConstant χ hq hp)
      (𝓝[≠] (0:ℂ)) (𝓝 (originLaurentConstant χ hq hp))).add
      (((continuousAt_id (x:=(0:ℂ))).tendsto.mono_left nhdsWithin_le_nhds).mul hR)
    simpa using H
  have hF' : Tendsto (logDeriv χ.LFunction) (𝓝[≠] (0:ℂ))
      (𝓝 (originLaurentConstant χ hq hp)) := by
    apply hb.congr'
    filter_upwards [hF] with s hs
    simp [ha] at hs
    exact hs.symm
  exact tendsto_nhds_unique hF' (hc.tendsto.mono_left nhdsWithin_le_nhds)

theorem actual_odd_origin_bound {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1<q) (hp : χ.IsPrimitive)
    (hGRH : ∀ p, IsNontrivialZeroL χ p → p.re=1/2)
    (ha : parity χ=1) :
    ‖logDeriv χ.LFunction 0‖≤2*Real.log q+8 := by
  have H := actual_originLaurent_bound χ hq hp hGRH
  rw [actual_odd_origin_eq χ hq hp ha,ha] at H
  norm_num at H
  linarith

#print axioms actual_odd_origin_bound


-- Direct EP3 reduction of the stronger raw contour, avoiding the
-- older log-log envelope. All six rounded coefficients are upward.
def ep3RawPoly (L Q : ℝ) : ℝ :=
  14.704*L^2+2.346*L*Q+7.182*L+2.033*Q^2+13.447*Q+24.352

theorem ep29_raw_polynomial_upper {L Q : ℝ} (hL : Real.log 2≤L) (hQ : 1≤Q) :
    ep29RawNormalized L Q ≤ 1.363*L^3+ep3RawPoly L Q+
      Real.exp (-L/2)*L*(14*L+(13/6)*Q+7) := by
  let p := Real.exp (0.577*L)
  let H := p+9.509
  let d := p+7.509
  let f := p/H
  let g := p/d
  let E := Real.exp (-L/2)
  let M := Q+Real.log H+0.5
  let J := (13/12:ℝ)*M
  let M0 := Q+0.577*L+2.6
  let V := Real.log (Q+L)
  let R := (169/72:ℝ)*M0^2+(13/6)*M0+2
  have hl := ep_round_log_two.1.trans hL
  have hL0 : 0≤L := by linarith
  have hQ0 : 0≤Q := by linarith
  have hp := ep29_height_lower hL
  have hp0 : 0<p := Real.exp_pos _
  have hd : 9≤d := by dsimp [d,p]; linarith
  have hd0 : 0<d := by linarith
  have hH : 1≤H := by dsimp [H]; linarith
  have hH0 : 0<H := by linarith
  have hf0 : 0≤f := by dsimp [f]; positivity
  have hg0 : 0≤g := by dsimp [g]; positivity
  have hf : f≤1 := (div_le_iff₀ hH0).2 (by dsimp [H]; linarith)
  have hg : g≤1 := (div_le_iff₀ hd0).2 (by dsimp [d]; linarith)
  have hE : 0<E := Real.exp_pos _
  have hEL : 0≤E*L := by positivity
  have h2 := Real.sum_le_exp_of_nonneg (x:=(2.1:ℝ)) (by norm_num) 7
  norm_num [Finset.sum_range_succ,Nat.factorial] at h2
  have h8 : 8≤Real.exp 2.1 := by linarith
  have hHp : H≤p*Real.exp 2.1 := by
    have h7 : 9.509≤7*p := by dsimp [p]; linarith
    have H' := mul_le_mul_of_nonneg_left h8 hp0.le
    dsimp [H]; linarith
  have hlogH : Real.log H≤0.577*L+2.1 := by
    have HH := Real.log_le_log hH0 hHp
    rw [Real.log_mul hp0.ne' (Real.exp_pos _).ne',Real.log_exp] at HH
    dsimp [p] at HH
    rwa [Real.log_exp] at HH
  have hM : 0≤M := by dsimp [M]; linarith [Real.log_nonneg hH]
  have hM0 : 0≤M0 := by dsimp [M0]; positivity
  have hMM : M≤M0 := by dsimp [M,M0]; linarith
  have hJ : 0≤J := by dsimp [J]; positivity
  have he := ep_round_exp_one.2.trans (by norm_num : (2.7182818285:ℝ)≤2.718282)
  have hpi := ib_pi.1
  have hpi' := ib_pi.2
  have hepi : Real.exp 1/Real.pi≤0.866 := by
    apply (div_le_iff₀ Real.pi_pos).2
    linarith
  have hV : 1/2≤V := by
    have hs : (Real.exp (1/2))^2=Real.exp 1 := by
      rw [pow_two,← Real.exp_add]; norm_num
    have h65 : Real.exp (1/2)≤1.65 := by
      by_contra! h
      nlinarith [mul_nonneg (sub_nonneg.mpr h.le) (Real.exp_pos (1/2)).le]
    have hqL : Real.exp (1/2)≤Q+L := by linarith
    exact (Real.le_log_iff_exp_le (by linarith : 0<Q+L)).2 hqL
  have hV0 : 0≤V := by linarith
  have hEL1 : E*L≤1 := by
    have hh := Real.sum_le_exp_of_nonneg (x:=L/2) (by positivity) 3
    norm_num [Finset.sum_range_succ,Nat.factorial] at hh
    have he' : L≤Real.exp (L/2) := by nlinarith [sq_nonneg (L/2-1)]
    dsimp [E]
    rw [show -L/2=-(L/2) by ring,Real.exp_neg,← div_eq_inv_mul]
    exact (div_le_iff₀ (Real.exp_pos _)).2 (by simpa using he')
  have hE2 : E^2*L*(L+1)≤2 := by
    have hh := Real.sum_le_exp_of_nonneg hL0 3
    norm_num [Finset.sum_range_succ,Nat.factorial] at hh
    have h' : L*(L+1)≤2*Real.exp L := by linarith
    have he' : E^2=(Real.exp L)⁻¹ := by
      dsimp [E]
      rw [pow_two,← Real.exp_add,show -L/2 + -L/2= -L by ring,Real.exp_neg]
    rw [he']
    have h'' := (div_le_iff₀ (Real.exp_pos L)).2 h'
    convert h'' using 1 <;> ring
  have hd6 : 6/d^2≤6/81 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    nlinarith [mul_nonneg (show 0≤d-9 by linarith) (show 0≤d+9 by linarith)]
  have hdpi : 3*Real.pi/(4*d)≤3*Real.pi/36 := by
    apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
    linarith
  have hA : 6/d^2+3*Real.pi/(4*d)≤1 := by linarith
  have hR : 2*J*(J+1)+1+6/d^2+3*Real.pi/(4*d)≤R := by
    have hsq : M^2≤M0^2 := pow_le_pow_left₀ hM hMM 2
    dsimp [J,R]
    nlinarith only [hsq,hMM,hA]
  have hP0 : 0≤1.363*L^3+12.294*L^2+12.624*E*L^2+0.893*E*L+E^2*L*(L+1) := by positivity
  have hP : f*(1.363*L^3+12.294*L^2+12.624*E*L^2+0.893*E*L+E^2*L*(L+1))≤
      1.363*L^3+12.294*L^2+E*L*(12.624*L+0.893)+2 := by
    have hh := mul_le_mul_of_nonneg_right hf hP0
    nlinarith only [hh,hE2]
  have hgL : g*L^2≤L^2 := by
    simpa using mul_le_mul_of_nonneg_right hg (sq_nonneg L)
  have hRight : 2*Real.exp 1/Real.pi*g*L^2≤1.732*L^2 := by
    have h := mul_le_mul (show 2*(Real.exp 1/Real.pi)≤1.732 by linarith)
      hgL (by positivity) (by norm_num : 0≤(1.732:ℝ))
    convert h using 1 <;> ring
  have hR0 : 0≤R := by dsimp [R]; positivity
  have hRg : g*(2*J*(J+1)+1+6/d^2+3*Real.pi/(4*d))≤R := by
    have H' := mul_le_mul hg hR (by positivity) (by norm_num : 0≤(1:ℝ))
    simpa using H'
  have hNear : Real.exp 1/Real.pi*g*(2*J*(J+1)+1+6/d^2+3*Real.pi/(4*d))≤0.866*R := by
    have hh := mul_le_mul hepi hRg (by positivity) (by norm_num : 0≤(0.866:ℝ))
    convert hh using 1 <;> ring
  have hBand : g*E*L*(13/6)*M≤E*L*(13/6)*M0 := by
    have hh := mul_le_mul hg hMM hM (by norm_num : (0:ℝ)≤1)
    have H' := mul_le_mul_of_nonneg_right hh (show 0≤E*L*(13/6) by positivity)
    convert H' using 1 <;> ring
  have hExpL : 2≤Real.exp L := by
    rw [← Real.exp_log (by norm_num : (0:ℝ)<2)]
    exact Real.exp_le_exp.mpr hL
  have hExp2 : Real.exp (-2*L)≤1/4 := by
    have hh : Real.exp (2*L)=(Real.exp L)^2 := by
      rw [show 2*L=L+L by ring,Real.exp_add,pow_two]
    rw [show -2*L= -(2*L) by ring,Real.exp_neg,hh,← one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (by nlinarith [mul_nonneg (show 0≤Real.exp L-2 by linarith) (Real.exp_pos L).le])
  have hExp2L : Real.exp (-2*L)*L≤1/2 := by
    have hh := Real.add_one_le_exp (2*L)
    rw [show -2*L= -(2*L) by ring,Real.exp_neg,← div_eq_inv_mul]
    exact (div_le_iff₀ (Real.exp_pos _)).2 (by linarith)
  have hLogPi : Real.log Real.pi≤1.2 := by
    have H' := Real.sum_le_exp_of_nonneg (x:=(1.2:ℝ)) (by norm_num) 4
    norm_num [Finset.sum_range_succ,Nat.factorial] at H'
    exact (Real.log_le_iff_le_exp Real.pi_pos).2 (by linarith)
  have hLogHalf : Real.log (H/2)≤0.577*L+2.1 :=
    (Real.log_le_log (by positivity) (by linarith)).trans hlogH
  have hLogHalf0 : 0≤Real.log (H/2) := by
    apply Real.log_nonneg
    dsimp [H]; linarith
  have h8d : 8/d≤8/9 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd
  have hFarC : 3*Real.log (H/2)+Q+Real.log Real.pi+4.570+8/d≤Q+1.731*L+13 := by
    linarith
  have hFarC0 : 0≤3*Real.log (H/2)+Q+Real.log Real.pi+4.570+8/d := by
    have hlogp := Real.log_nonneg (show 1≤Real.pi by linarith)
    positivity
  have hFar : g*Real.exp (-2*L)/Real.pi*
      (3*Real.log (H/2)+Q+Real.log Real.pi+4.570+8/d)≤Q+2 := by
    have h1 := mul_le_mul hg hFarC hFarC0 (by norm_num : (0:ℝ)≤1)
    simp only [one_mul] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-2*L)).le
    have h3 := div_le_div_of_nonneg_right h2 Real.pi_pos.le
    have h4 := mul_le_mul_of_nonneg_right hExp2 (show 0≤Q+13 by positivity)
    have h5 := mul_le_mul_of_nonneg_right hExp2L (by norm_num : (0:ℝ)≤1.731)
    have h6 : (Q+1.731*L+13)*Real.exp (-2*L)≤3*(Q+2) := by
      nlinarith only [h4,h5,hQ0]
    have h7 : (Q+1.731*L+13)*Real.exp (-2*L)/Real.pi≤Q+2 := by
      apply (div_le_iff₀ Real.pi_pos).2
      have hh := mul_le_mul_of_nonneg_right (show (3:ℝ)≤Real.pi by linarith) (show 0≤Q+2 by positivity)
      linarith
    convert h3.trans h7 using 1 <;> ring

  have hPoly : 14.026*L^2+0.866*R+Q+4≤ep3RawPoly L Q := by
    have h : ep3RawPoly L Q-(14.026*L^2+0.866*R+Q+4)=
        (45254567/36000000000)*L^2+(4871/18000000)*L*Q+
        (41333/90000000)*L+(11/36000)*Q^2+(59/90000)*Q+467/900000 := by
      dsimp [ep3RawPoly,R,M0]
      ring
    have hpos : 0≤(45254567/36000000000:ℝ)*L^2+(4871/18000000)*L*Q+
        (41333/90000000)*L+(11/36000)*Q^2+(59/90000)*Q+467/900000 := by positivity
    linarith
  have hDec : E*L*(12.624*L+0.893)+E*L*(13/6)*M0≤E*L*(14*L+(13/6)*Q+7) := by
    have h : 12.624*L+0.893+(13/6)*M0≤14*L+(13/6)*Q+7 := by
      dsimp [M0]; linarith
    have hh := mul_le_mul_of_nonneg_left h hEL
    nlinarith only [hh]
  unfold ep29RawNormalized
  change f*(1.363*L^3+12.294*L^2+12.624*E*L^2+0.893*E*L+E^2*L*(L+1))+
    2*Real.exp 1/Real.pi*g*L^2+
    Real.exp 1/Real.pi*g*(2*J*(J+1)+1+6/d^2+3*Real.pi/(4*d))+
    g*E*L*(13/6)*M+
    g*Real.exp (-2*L)/Real.pi*(3*Real.log (H/2)+Q+Real.log Real.pi+4.570+8/d)≤_
  change _≤1.363*L^3+ep3RawPoly L Q+E*L*(14*L+(13/6)*Q+7)
  linarith only [hP,hRight,hNear,hBand,hFar,hDec,hPoly]

-- Same normalization as actual_integer_theorem29, retaining the
-- actual raw expression rather than applying its older EP29 target.
theorem actual_integer_raw_scaled {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 3≤q) (hp : χ.IsPrimitive)
    (hGRH : ∀ p, IsNontrivialZeroL χ p → p.re=1/2)
    {x : ℕ} (hx : 2≤x) :
    let L := Real.log (x:ℝ)
    let Q := Real.log (q:ℝ)
    ‖charPsiHalf χ x+
      (originLaurentConstant χ (show 1<q by omega) hp+
        ((1-parity χ:ℕ):ℂ)*(L:ℂ))+
      (∑ p∈closedHeightZeros (LZeros (LSeam_of (show 1<q by omega) hp)) (epCutoff L),
        (zeroMultL χ p:ℂ)*(((x:ℝ):ℂ)^p/p))-
      (∑' j : ℕ,trivialResidue x (parity χ) j)‖ ≤
      0.8*Real.sqrt x*L+
      ((x:ℝ)/(Real.exp (0.577*L)*L))*ep29RawNormalized L Q := by
  dsimp
  let L := Real.log (x:ℝ)
  let Q := Real.log (q:ℝ)
  let p := Real.exp (0.577*L)
  let T := p+8.509
  let H := p+9.509
  let d := p+7.509
  let E := Real.exp (-L/2)
  let W := (x:ℝ)/(p*L)
  have hxR : (2:ℝ)≤x := by exact_mod_cast hx
  have hqR : (3:ℝ)≤q := by exact_mod_cast hq
  have hx0 : 0<(x:ℝ) := by linarith
  have hq0 : 0<(q:ℝ) := by linarith
  have hL : 0<L := Real.log_pos (by linarith)
  have hL2 : Real.log 2≤L := Real.log_le_log (by norm_num) hxR
  have hQ : 1≤Q := by
    have h := Real.log_le_log (by norm_num : (0:ℝ)<3) hqR
    dsimp [Q]; linarith [Real.log_three_gt_d9]
  have hp0 : 0<p := Real.exp_pos _
  have hW : 0<W := by dsimp [W]; positivity
  have hT : 10≤T := by
    have hh := ep29_height_lower hL2
    dsimp [T,p]; linarith
  have hH : 0<H := by dsimp [H]; positivity
  have hd : 0<d := by dsimp [d]; positivity
  have hTH : T+1=H := by dsimp [T,H]; ring
  have hTd : T-1=d := by dsimp [T,d]; ring
  have hcut : epCutoff L=H := rfl
  have hS : 0<Real.sqrt (x:ℝ) := Real.sqrt_pos.2 hx0
  have hSq : (Real.sqrt (x:ℝ))^2=x := Real.sq_sqrt hx0.le
  have hEs : E*Real.sqrt (x:ℝ)=1 := by
    have h := Real.exp_log hS
    rw [Real.log_sqrt hx0.le] at h
    have he : E=(Real.exp (L/2))⁻¹ := by dsimp [E]; rw [show -L/2= -(L/2) by ring,Real.exp_neg]
    rw [he,h,inv_mul_cancel₀ hS.ne']
  have hXE : (x:ℝ)*E=Real.sqrt (x:ℝ) := by
    calc
      _ = (Real.sqrt (x:ℝ))^2*E := by rw [hSq]
      _ = Real.sqrt (x:ℝ)*(E*Real.sqrt (x:ℝ)) := by ring
      _ = _ := by rw [hEs,mul_one]
  have hXE2 : (x:ℝ)*E^2=1 := by
    calc
      _ = ((x:ℝ)*E)*E := by ring
      _ = _ := by rw [hXE,mul_comm,hEs]
  have hExp2 : Real.exp (-2*L)=1/(x:ℝ)^2 := by
    rw [show -2*L= -(L+L) by ring,Real.exp_neg,Real.exp_add]
    dsimp [L]
    rw [Real.exp_log hx0,← pow_two,one_div]
  have hLog : Real.log ((q:ℝ)*(T+1))=Q+Real.log H := by
    rw [hTH,Real.log_mul hq0.ne' hH.ne']
  have hR := actual_integer_explicit_formula_budget χ (show 1<q by omega) hp hGRH hx hT
  dsimp at hR
  rw [hTH,hTd] at hR
  have hN : W*ep29RawNormalized L Q =
      (1.363*(x:ℝ)*L^2+12.294*(x:ℝ)*L+
        12.624*Real.sqrt x*L+0.893*Real.sqrt x+L+1)/H+
      2*Real.exp 1*x*L/(Real.pi*d)+
      Real.exp 1*x*epNearBudget q T/(Real.pi*d*L)+
      epFarBudget q T/(Real.pi*d*x*L)+
      Real.sqrt x*((13/6)*(Real.log ((q:ℝ)*(T+1))+0.5))/d := by
    unfold ep29RawNormalized epNearBudget epFarBudget
    change W*(p/H*(1.363*L^3+12.294*L^2+12.624*E*L^2+0.893*E*L+
      E^2*L*(L+1))+2*Real.exp 1/Real.pi*(p/d)*L^2+
      Real.exp 1/Real.pi*(p/d)*(2*((13/12)*(Q+Real.log H+0.5))*
        ((13/12)*(Q+Real.log H+0.5)+1)+1+6/d^2+3*Real.pi/(4*d))+
      (p/d)*E*L*(13/6)*(Q+Real.log H+0.5)+
      (p/d)*Real.exp (-2*L)/Real.pi*(3*Real.log (H/2)+Q+Real.log Real.pi+4.570+8/d))=_
    rw [hExp2,hLog,hTd,hTH]
    dsimp [W]
    field_simp [hp0.ne',hL.ne',hH.ne',hd.ne',Real.pi_ne_zero,hx0.ne']
    ring_nf
    nlinarith [hXE,hXE2,hSq]

  change ‖charPsiHalf χ x+_+_ - _‖ ≤ 0.8*Real.sqrt x*L+W*ep29RawNormalized L Q
  rw [hcut,hN]
  exact hR

#print axioms ep29_raw_polynomial_upper
#print axioms actual_integer_raw_scaled


-- The stronger integer contour permits this global decay bound
-- with 5 instead of the original optimized 4.778.
theorem ep3_decay {L : ℝ} (hL : 0≤L) :
    0≤Real.exp (-0.077*L) ∧ Real.exp (-0.077*L)≤1 ∧
      Real.exp (-0.077*L)*L≤5 := by
  let z := 0.077*L
  have hz : 0≤z := by dsimp [z]; positivity
  have he : 2.6≤Real.exp 1 := (show (2.6:ℝ)≤2.7182818284 by norm_num).trans ep_round_exp_one.1
  have ht := Real.add_one_le_exp (z-1)
  have hmul := mul_le_mul_of_nonneg_left (show z≤Real.exp (z-1) by linarith)
    (Real.exp_pos 1).le
  rw [← Real.exp_add,show 1+(z-1)=z by ring] at hmul
  have hl := mul_le_mul_of_nonneg_right he hz
  have h5 : L≤5*Real.exp z := by
    dsimp [z] at hl hmul
    linarith
  refine ⟨(Real.exp_pos _).le,?_,?_⟩
  · rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
  · change Real.exp (-z)*L≤5
    rw [Real.exp_neg,← div_eq_inv_mul]
    exact (div_le_iff₀ (Real.exp_pos _)).2 h5

theorem ep3_scaled_raw_upper {L Q : ℝ} (hL : Real.log 2≤L) (hQ : 1≤Q) :
    (Real.exp L/(Real.exp (0.577*L)*L))*ep29RawNormalized L Q ≤
      Real.exp (L/2)*(6.815*L+2.346*Q+80.702+
        (2.033*Q^2+13.447*Q+24.352)/L)+(13/6)*Q+77 := by
  let t := Real.exp (-0.077*L)
  let X := Real.exp (L/2)
  let E := Real.exp (-L/2)
  let W := Real.exp L/(Real.exp (0.577*L)*L)
  let P := 2.033*Q^2+13.447*Q+24.352
  have hL0 : 0<L := (Real.log_pos (by norm_num : (1:ℝ)<2)).trans_le hL
  have hQ0 : 0≤Q := by linarith
  have hX : 0<X := Real.exp_pos _
  have hW : 0≤W := by dsimp [W]; positivity
  have ⟨ht0,ht,htL⟩ := ep3_decay hL0.le
  change 0≤t at ht0
  change t≤1 at ht
  change t*L≤5 at htL
  have hW' : W=X*t/L := by
    dsimp [W,X,t]
    rw [← Real.exp_add,show L/2 + -0.077*L=0.423*L by ring]
    have he : Real.exp L=Real.exp (0.577*L)*Real.exp (0.423*L) := by
      rw [← Real.exp_add,show 0.577*L+0.423*L=L by ring]
    rw [he]
    field_simp [(Real.exp_pos (0.577*L)).ne',hL0.ne']
  have hXE : X*E=1 := by
    dsimp [X,E]
    rw [← Real.exp_add,show L/2 + -L/2=0 by ring,Real.exp_zero]
  have h := mul_le_mul_of_nonneg_left (ep29_raw_polynomial_upper hL hQ) hW
  change W*ep29RawNormalized L Q≤W*(1.363*L^3+ep3RawPoly L Q+E*L*(14*L+(13/6)*Q+7)) at h
  have hsplit : W*(1.363*L^3+ep3RawPoly L Q+E*L*(14*L+(13/6)*Q+7)) =
      X*(1.363*(t*L)*L+14.704*(t*L)+t*(2.346*Q+7.182)+t*(P/L))+
      t*(14*L+(13/6)*Q+7) := by
    rw [hW']
    unfold ep3RawPoly
    dsimp [P]
    field_simp [hL0.ne']
    linear_combination t*L*(14*L+(13/6)*Q+7)*hXE
  have h1 := mul_le_mul_of_nonneg_right htL (show 0≤1.363*L by positivity)
  have h2 := mul_le_mul_of_nonneg_left htL (by norm_num : (0:ℝ)≤14.704)
  have h3 := mul_le_mul_of_nonneg_right ht (show 0≤2.346*Q+7.182 by positivity)
  have h4 := mul_le_mul_of_nonneg_right ht (show 0≤P/L by dsimp [P]; positivity)
  have hmain : 1.363*(t*L)*L+14.704*(t*L)+t*(2.346*Q+7.182)+t*(P/L)≤
      6.815*L+2.346*Q+80.702+P/L := by linarith only [h1,h2,h3,h4]
  have h5 := mul_le_mul_of_nonneg_left hmain hX.le
  have h6 := mul_le_mul_of_nonneg_left htL (by norm_num : (0:ℝ)≤14)
  have h7 := mul_le_mul_of_nonneg_right ht (show 0≤(13/6)*Q+7 by positivity)
  have h8 : t*(14*L+(13/6)*Q+7)≤(13/6)*Q+77 := by nlinarith only [h6,h7]
  change W*ep29RawNormalized L Q≤X*(6.815*L+2.346*Q+80.702+P/L)+(13/6)*Q+77
  rw [hsplit] at h
  linarith

-- Primitive budget with all parity and half-weight costs included;
-- no assumption about the average distribution of primitive images.
def ep3PrimitiveMain (L Q : ℝ) : ℝ :=
  L^2/(6*Real.pi)+(0.184*Q+7.278)*L+4.039*Q+92.648+
    (2.033*Q^2+13.447*Q+24.352)/L

theorem actual_primitive_ep3_raw {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 3≤q) (hp : χ.IsPrimitive)
    (hGRH : ∀ p, IsNontrivialZeroL χ p → p.re=1/2)
    {x : ℕ} (hx : 2≤x) :
    let L := Real.log (x:ℝ)
    let Q := Real.log (q:ℝ)
    ‖charPsi χ x‖ ≤ Real.sqrt x*ep3PrimitiveMain L Q+1.5*L+(25/6)*Q+86 := by
  classical
  dsimp
  let L := Real.log (x:ℝ)
  let Q := Real.log (q:ℝ)
  let O := originLaurentConstant χ (show 1<q by omega) hp+
    ((1-parity χ:ℕ):ℂ)*(L:ℂ)
  let Z := ∑ p∈closedHeightZeros (LZeros (LSeam_of (show 1<q by omega) hp)) (epCutoff L),
        (zeroMultL χ p:ℂ)*(((x:ℝ):ℂ)^p/p)
  let P := ∑' j : ℕ,trivialResidue x (parity χ) j
  have hxR : (2:ℝ)≤x := by exact_mod_cast hx
  have hqR : (3:ℝ)≤q := by exact_mod_cast hq
  have hx0 : 0<(x:ℝ) := by linarith
  have hL : 0≤L := Real.log_nonneg (by linarith)
  have hL2 : Real.log 2≤L := Real.log_le_log (by norm_num) hxR
  have hQ : 1≤Q := by
    have h := Real.log_le_log (by norm_num : (0:ℝ)<3) hqR
    dsimp [Q]; linarith [Real.log_three_gt_d9]
  have hX : Real.exp (L/2)=Real.sqrt (x:ℝ) := by
    rw [← Real.log_sqrt hx0.le,Real.exp_log (Real.sqrt_pos.2 hx0)]
  have hS := ep3_scaled_raw_upper hL2 hQ
  rw [show Real.exp L=(x:ℝ) by dsimp [L]; rw [Real.exp_log hx0],hX] at hS
  have hB := actual_integer_raw_scaled χ hq hp hGRH hx
  have hZ := actual_lemma30 χ hq hp hGRH hxR
  have hO := actual_originLaurent_bound χ (show 1<q by omega) hp hGRH
  have hpar := parity_le_one' χ
  have hparR : (parity χ:ℝ)≤1 := by exact_mod_cast hpar
  have hpar0 : (0:ℝ)≤parity χ := Nat.cast_nonneg _
  have hP := actual_trivial_series_small hxR hpar
  have hJump := charPsi_half_jump χ x
  have hOn : ‖O‖≤2*Q+8+L := by
    have H := norm_add_le (originLaurentConstant χ (show 1<q by omega) hp)
      (((1-parity χ:ℕ):ℂ)*(L:ℂ))
    rw [norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hL,
      Nat.cast_sub hpar,Nat.cast_one] at H
    change ‖O‖≤_
    dsimp [O,Q]
    nlinarith [mul_nonneg hpar0 hL]
  let A := charPsiHalf χ x+O+Z-P
  have H1 := norm_add_le (charPsi χ x-charPsiHalf χ x) A
  have H2 := norm_sub_le ((charPsi χ x-charPsiHalf χ x)+A) O
  have H3 := norm_sub_le ((charPsi χ x-charPsiHalf χ x)+A-O) Z
  have H4 := norm_add_le ((charPsi χ x-charPsiHalf χ x)+A-O-Z) P
  have he : (charPsi χ x-charPsiHalf χ x)+A-O-Z+P=charPsi χ x := by dsimp [A]; ring
  rw [he] at H4
  change ‖A‖≤_ at hB
  change ‖Z‖<_ at hZ
  change ‖P‖≤_ at hP
  unfold ep3PrimitiveMain lemma30Target at *
  nlinarith only [hS,hB,hZ,hOn,hP,hJump,H1,H2,H3,H4]

#print axioms actual_primitive_ep3_raw

theorem ep3_exp_one_bounds : (2.7:ℝ)≤Real.exp 1 ∧ Real.exp 1≤2.72 :=
  ⟨(by norm_num : (2.7:ℝ)≤2.7182818284).trans ep_round_exp_one.1,
    ep_round_exp_one.2.trans (by norm_num)⟩

#print axioms actual_half_error_le
end Dashi.GRHEPPerronMangoldtExact
