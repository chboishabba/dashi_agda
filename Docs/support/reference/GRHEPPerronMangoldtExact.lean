import GRHEPPerronKernelExact
import GRHEPExistingAnalyticExact
import GRHDirichletWeightedPrimeExact
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Johl Brown / DASHI. Original EP Lemma28 finite-height Dirichlet
series transport. Use the actual twisted von Mangoldt L-series and
the original normalized zeta23 vertical integral; no smoothed proxy.
Mathlib, zeta23/PNT+ and Ernvall-Hytönen–Palojärvi attribution retained.
Source-written; kernel not run. -/
noncomputable section
namespace Dashi.GRHEPPerronMangoldtExact
open Complex Set MeasureTheory Filter Zeta23 Zeta23.ThmE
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

#print axioms actual_half_error_le
end Dashi.GRHEPPerronMangoldtExact
