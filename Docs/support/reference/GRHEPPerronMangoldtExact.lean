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
open scoped Interval ArithmeticFunction LSeries.notation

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
  have h := coeff_summable χ (s:=(c:ℂ)) (by simpa using hc)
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
  exact h.hasSum.mul_right _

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
end Dashi.GRHEPPerronMangoldtExact
