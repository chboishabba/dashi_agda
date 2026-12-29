import GRHEPBoundedHeightExact
import GRHEPRealMassExact

/-! EP Lemmas 22–25 and 30, using actual closed zero counts and
positive reflected mass. Ernvall-Hytönen–Palojärvi (2022),
BMOR (2021), Mathlib, PNT+ and zeta23 attribution retained.
Johl Brown / DASHI composition. Source-written, unelaborated. -/
noncomputable section
namespace Dashi.GRHEPSharpContourMassExact
open Complex Set MeasureTheory Zeta23 Zeta23.ThmE
open Dashi.GRHEPBoundedHeightExact

def countUpper (q : ℕ) (b k t : ℝ) : ℝ :=
  t/Real.pi*(Real.log t+epCountLog q-1)+b*(Real.log q+Real.log t)+k

def countPrimitive (q : ℕ) (b k t : ℝ) : ℝ :=
  ((Real.log t)^2/2+(epCountLog q-1)*Real.log t)/Real.pi
    -(b*(Real.log q+Real.log t+1)+k)/t

theorem countUpper_deriv (q : ℕ) (b k : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (countPrimitive q b k) (countUpper q b k t/t^2) t := by
  have hl := Real.hasDerivAt_log ht.ne'
  have h1 := (((hl.pow 2).div_const 2).add
    (hl.const_mul (epCountLog q-1))).div_const Real.pi
  have h2 := (((hl.add_const (Real.log q+1)).const_mul b).add_const k).div
    (hasDerivAt_id t) ht.ne'
  convert h1.sub h2 using 1
  · funext v
    unfold countPrimitive
    ring
  · unfold countUpper
    field_simp [ht.ne',Real.pi_ne_zero] <;> ring

theorem countUpper_continuous (q : ℕ) (b k : ℝ) {a U : ℝ} (ha : 0 < a) :
    ContinuousOn (fun t => countUpper q b k t/t^2) (Icc a U) := by
  have hlog : ContinuousOn Real.log (Icc a U) :=
    fun t ht => (Real.continuousAt_log (ha.trans_le ht.1).ne').continuousWithinAt
  unfold countUpper
  exact ((((continuousOn_id.div_const Real.pi).mul
    ((hlog.add continuousOn_const).sub continuousOn_const)).add
    (continuousOn_const.mul (continuousOn_const.add hlog))).add
    continuousOn_const).div (continuousOn_id.pow 2)
      (fun t ht => pow_ne_zero _ (ha.trans_le ht.1).ne')

theorem countUpper_integral (q : ℕ) (b k : ℝ) {a U : ℝ}
    (ha : 0 < a) (hU : a ≤ U) :
    (∫ t in Icc a U, countUpper q b k t/t^2) =
      countPrimitive q b k U-countPrimitive q b k a := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hU]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro t ht
    rw [uIcc_of_le hU] at ht
    exact countUpper_deriv q b k (ha.trans_le ht.1)
  · exact (countUpper_continuous q b k ha).intervalIntegrable_of_Icc hU

theorem countUpper_endpoint (q : ℕ) (b k : ℝ) {U : ℝ} (hU : 0 < U) :
    countUpper q b k U/U+countPrimitive q b k U =
      ((Real.log U)^2/2+epCountLog q*Real.log U+epCountLog q-1)/Real.pi-b/U := by
  unfold countUpper countPrimitive
  field_simp [hU.ne',Real.pi_ne_zero] <;> ring

def heightBudget (q : ℕ) (b k U : ℝ) : ℝ :=
  (3/5)*countUpper q b k (5/7)-countPrimitive q b k (5/7)+
    ((Real.log U)^2/2+epCountLog q*Real.log U+epCountLog q-1)/Real.pi-b/U

theorem heightBudget_of_upper (Z : ZeroConfig) (q : ℕ) (b k : ℝ)
    {x U : ℝ} (hx : 0 < x) (hU : (5/7:ℝ) ≤ U)
    (hline : ∀ ρ ∈ Z.carrier, ρ.re = 1/2)
    (hc : ∀ t : ℝ, 5/7 ≤ t → closedCount Z t ≤ countUpper q b k t) :
    ‖∑ ρ ∈ closedHeightZeros Z U, (Z.mult ρ:ℂ)*((x:ℂ)^ρ/ρ)‖ ≤
      Real.sqrt x*heightBudget q b k U := by
  have ha : (0:ℝ) < 5/7 := by norm_num
  have hI := cumulative_integrable (closedHeightZeros Z U)
    (fun ρ => |ρ.im|) (fun ρ => (Z.mult ρ:ℝ)) ha
  have hIc : IntegrableOn (fun t => closedCount Z t/t^2) (Icc (5/7:ℝ) U) := by
    apply hI.congr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [cumulative_closedCount Z ht.2]
  have hInt := setIntegral_mono_on hIc
    ((countUpper_continuous q b k ha).integrableOn_compact isCompact_Icc)
    measurableSet_Icc (fun t ht =>
      div_le_div_of_nonneg_right (hc t ht.1) (sq_nonneg t))
  rw [countUpper_integral q b k ha hU] at hInt
  apply (boundedHeight_zero_norm Z hx hU hline).trans
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg x)
  have h0 := hc (5/7) le_rfl
  have h1 := div_le_div_of_nonneg_right (hc U hU) (ha.trans_le hU).le
  have h2 := countUpper_endpoint q b k (ha.trans_le hU)
  unfold heightBudget
  linarith

-- The two BMOR envelopes are both valid on the *same* zero carrier.
theorem bmor_both_upper (Z : ZeroConfig) {q : ℕ} (hq : 0 < q)
    (hc : BMORCorollarySource Z q) {t : ℝ} (ht : 5/7 ≤ t) :
    closedCount Z t ≤ countUpper q 0.247 6.894 t ∧
    closedCount Z t ≤ countUpper q 0.298 4.358 t := by
  have ht0 : 0 < t := by linarith
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  have he : bmorMain q t = t/Real.pi*(Real.log t+epCountLog q-1) := by
    unfold bmorMain epCountLog
    rw [Real.log_div (mul_ne_zero hq0.ne' ht0.ne') (by positivity : 2*Real.pi*Real.exp 1 ≠ 0),
      Real.log_mul hq0.ne' ht0.ne',Real.log_mul (by positivity : 2*Real.pi ≠ 0)
        (Real.exp_pos 1).ne',Real.log_exp,
      Real.log_div hq0.ne' (by positivity : 2*Real.pi ≠ 0)]
    ring
  have H := (le_abs_self (closedCount Z t-bmorMain q t)).trans (hc t ht)
  rw [Real.log_mul hq0.ne' ht0.ne',he] at H
  constructor
  · unfold countUpper
    linarith [H.trans (min_le_left _ _)]
  · unfold countUpper
    linarith [H.trans (min_le_right _ _)]

theorem bmor_dual_height (Z : ZeroConfig) {q : ℕ} (hq : 0 < q)
    {x U : ℝ} (hx : 0 < x) (hU : (5/7:ℝ) ≤ U)
    (hline : ∀ ρ ∈ Z.carrier, ρ.re = 1/2)
    (hc : BMORCorollarySource Z q) :
    ‖∑ ρ ∈ closedHeightZeros Z U, (Z.mult ρ:ℂ)*((x:ℂ)^ρ/ρ)‖ ≤
      Real.sqrt x*min (heightBudget q 0.247 6.894 U) (heightBudget q 0.298 4.358 U) := by
  rw [mul_min_of_nonneg_left _ _ (Real.sqrt_nonneg x)]
  exact le_min
    (heightBudget_of_upper Z q _ _ hx hU hline
      (fun _ ht => (bmor_both_upper Z hq hc ht).1))
    (heightBudget_of_upper Z q _ _ hx hU hline
      (fun _ ht => (bmor_both_upper Z hq hc ht).2))

def nearBudget (L : ℝ) : ℝ :=
  2.385*L^2+17.472*L*Real.log L-3.276*L+
    32*(Real.log L)^2-12*Real.log L+0.625

-- Retains both the actual signed-band selection and shifted mass budget.
theorem near_mass_fits_original {L : ℝ} (hL : 0 ≤ L)
    (hlog : 1 ≤ Real.log L) :
    2*((13/12:ℝ)*(L+1/2))*((13/12:ℝ)*(L+1/2)+1) ≤ nearBudget L := by
  let J : ℝ := (13/12)*(L+1/2)
  let A : ℝ := 1.092*L+4*Real.log L-1.250
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hJA : J ≤ A := by dsimp [J,A]; linarith
  have hprod := mul_le_mul hJA (show J+1 ≤ A+1 by linarith)
    (show 0 ≤ J+1 by linarith) (hJ.trans hJA)
  have he : nearBudget L = 2*A*(A+1)+0.000072*L^2 := by
    unfold nearBudget
    dsimp [A]
    ring
  rw [he]
  change 2*J*(J+1) ≤ _
  nlinarith [sq_nonneg L]

end Dashi.GRHEPSharpContourMassExact
