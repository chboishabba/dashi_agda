import GRHEPBoundedHeightExact
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Global height selection for the corrected BMOR envelope.
Use t=x^0.577 and an elementary monotone gate instead of a numerical
search over x. Numerical endpoint enclosures remain explicit until
their rational series certificates are admitted into Lean. -/
noncomputable section
namespace Dashi.GRHEPHeightSelectionExact
open Set Dashi.GRHEPBoundedHeightExact Zeta23 Zeta23.ThmE

def c : ℝ := 9.509
def a : ℝ := 0.577
def gate (t : ℝ) : ℝ := (t+c)*Real.log t-t*Real.log (t+c)
def logSlack (t : ℝ) : ℝ := Real.log (t+c)-Real.log t
def squareSlack (t : ℝ) : ℝ :=
  (Real.log (t+c))^2-(Real.log t)^2/(3*a^2)
def baseHeight : ℝ := (2:ℝ)^a

theorem gate_hasDeriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt gate (Real.log t-Real.log (t+c)+c/t) t := by
  have hc : 0 < c := by norm_num [c]
  have htc : 0 < t+c := add_pos ht hc
  have h := (((hasDerivAt_id t).add_const c).mul (Real.hasDerivAt_log ht.ne')).sub
    ((hasDerivAt_id t).mul ((Real.hasDerivAt_log htc.ne').comp t
      ((hasDerivAt_id t).add_const c)))
  convert h using 1
  · funext v
    rfl
  · field_simp [ht.ne',htc.ne'] <;> ring

theorem gate_deriv_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ deriv gate t := by
  rw [(gate_hasDeriv ht).deriv]
  have hc : 0 < c := by norm_num [c]
  have htc : 0 < t+c := add_pos ht hc
  have h := Real.log_le_sub_one_of_pos (show 0 < (t+c)/t by positivity)
  rw [Real.log_div htc.ne' ht.ne'] at h
  have he : (t+c)/t-1 = c/t := by field_simp [ht.ne']; ring
  rw [he] at h
  linarith

theorem gate_monotone : MonotoneOn gate (Ici (7/5:ℝ)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici _)
  · intro t ht
    exact (gate_hasDeriv (by linarith [mem_Ici.mp ht])).continuousAt.continuousWithinAt
  · intro t ht
    exact (gate_hasDeriv (by linarith [mem_Ici.mp (interior_subset ht)])).differentiableAt.differentiableWithinAt
  · intro t ht
    exact gate_deriv_nonneg (by linarith [mem_Ici.mp (interior_subset ht)])

theorem logSlack_hasDeriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt logSlack ((t+c)⁻¹-t⁻¹) t := by
  have hc : 0 < c := by norm_num [c]
  have h := ((Real.hasDerivAt_log (add_pos ht hc).ne').comp t
    ((hasDerivAt_id t).add_const c)).sub (Real.hasDerivAt_log ht.ne')
  simpa [logSlack,Function.comp_def] using h

theorem logSlack_antitone : AntitoneOn logSlack (Ici (7/5:ℝ)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
  · intro t ht
    exact (logSlack_hasDeriv (by linarith [mem_Ici.mp ht])).continuousAt.continuousWithinAt
  · intro t ht
    exact (logSlack_hasDeriv (by linarith [mem_Ici.mp (interior_subset ht)])).differentiableAt.differentiableWithinAt
  · intro t ht
    have h : 0 < t := by linarith [mem_Ici.mp (interior_subset ht)]
    have hc : 0 < c := by norm_num [c]
    rw [(logSlack_hasDeriv h).deriv]
    have H := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤1) h
      (show t≤t+c by linarith)
    simpa [one_div,sub_nonpos] using H

theorem squareSlack_hasDeriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt squareSlack
      (2*Real.log (t+c)/(t+c)-2*Real.log t/(3*a^2*t)) t := by
  have hc : 0 < c := by norm_num [c]
  have htc : 0 < t+c := add_pos ht hc
  have ha : a ≠ 0 := by norm_num [a]
  have h := (((Real.hasDerivAt_log htc.ne').comp t
    ((hasDerivAt_id t).add_const c)).pow 2).sub
    (((Real.hasDerivAt_log ht.ne').pow 2).div_const (3*a^2))
  convert h using 1
  · funext v
    rfl
  · field_simp [ht.ne',htc.ne',ha] <;> ring

theorem squareSlack_antitone (hbase : 0 ≤ gate (7/5)) :
    AntitoneOn squareSlack (Ici (7/5:ℝ)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
  · intro t ht
    exact (squareSlack_hasDeriv (by linarith [mem_Ici.mp ht])).continuousAt.continuousWithinAt
  · intro t ht
    exact (squareSlack_hasDeriv (by linarith [mem_Ici.mp (interior_subset ht)])).differentiableAt.differentiableWithinAt
  · intro t ht
    have ht' := mem_Ici.mp (interior_subset ht)
    have ht0 : 0 < t := by linarith
    have hc : 0 < c := by norm_num [c]
    have ha : 0 < 3*a^2 := by norm_num [a]
    have ha1 : 3*a^2 ≤ 1 := by norm_num [a]
    have hgate : 0 ≤ gate t := hbase.trans
      (gate_monotone (by simp) (mem_Ici.mpr ht') ht')
    have hlog : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
    have hfirst : Real.log (t+c)/(t+c) ≤ Real.log t/t := by
      apply (div_le_div_iff₀ (add_pos ht0 hc) ht0).2
      unfold gate at hgate
      linarith
    have hsecond : Real.log t/t ≤ Real.log t/(3*a^2*t) :=
      div_le_div_of_nonneg_left hlog (mul_pos ha ht0)
        (by nlinarith [mul_le_mul_of_nonneg_right ha1 ht0.le])
    rw [(squareSlack_hasDeriv ht0).deriv]
    linarith [hfirst.trans hsecond,show 2*Real.log (t+c)/(t+c)=2*(Real.log (t+c)/(t+c)) by ring,
      show 2*Real.log t/(3*a^2*t)=2*(Real.log t/(3*a^2*t)) by ring]

-- Only four finite scalar enclosures remain for the global inequalities.
structure HeightEndpointCertificate : Prop where
  base_ge : (7/5:ℝ) ≤ baseHeight
  gate_ge : 0 ≤ gate (7/5)
  log_le : logSlack baseHeight ≤ 1.999
  square_le : squareSlack baseHeight ≤ 5.591

theorem height_selection_bounds (cert : HeightEndpointCertificate) {x : ℝ}
    (hx : 2 ≤ x) :
    let U := x^a+c
    a*Real.log x ≤ Real.log U ∧
    Real.log U ≤ a*Real.log x+1.999 ∧
    (Real.log U)^2 ≤ (Real.log x)^2/3+5.591 := by
  let t := x^a
  have hx0 : 0 < x := by linarith
  have ht0 : 0 < t := Real.rpow_pos_of_pos hx0 _
  have hc : 0 < c := by norm_num [c]
  have ha : 0 < a := by norm_num [a]
  have ht : baseHeight ≤ t := Real.rpow_le_rpow (by norm_num) hx ha.le
  have htb : t ∈ Ici (7/5:ℝ) := cert.base_ge.trans ht
  have hb : baseHeight ∈ Ici (7/5:ℝ) := cert.base_ge
  have hlog : Real.log t = a*Real.log x := Real.log_rpow hx0 _
  have hl := (logSlack_antitone hb htb ht).trans cert.log_le
  have hs := ((squareSlack_antitone cert.gate_ge) hb htb ht).trans cert.square_le
  unfold logSlack at hl
  unfold squareSlack at hs
  rw [hlog] at hl hs
  have he : (a*Real.log x)^2/(3*a^2) = (Real.log x)^2/3 := by
    unfold a
    ring
  rw [he] at hs
  change a*Real.log x ≤ Real.log (t+c) ∧ _ ∧ _
  refine ⟨?_,by linarith,by linarith⟩
  rw [← hlog]
  exact Real.log_le_log ht0 (by linarith)

structure HeightCoefficientCertificate : Prop where
  log_le : bmorHeightLogCoeff ≤ 1.056
  const_le : bmorHeightConst ≤ 12.310
  pi_log_le : 0.585 ≤ Real.log (2*Real.pi)/Real.pi

def correctedHeightError (q : ℕ) (x : ℝ) : ℝ :=
  (Real.log x)^2/(6*Real.pi)+(0.184*Real.log q-0.337)*Real.log x+
    1.693*Real.log q+13.200

theorem corrected_height_scalar (ends : HeightEndpointCertificate)
    (coeff : HeightCoefficientCertificate) {q : ℕ} (hq : 1 ≤ q)
    {x : ℝ} (hx : 2 ≤ x) :
    epHeightBudget q (x^a+c) ≤ correctedHeightError q x := by
  let U := x^a+c
  have hx0 : 0 < x := by linarith
  have hU : 1 ≤ U := by
    dsimp [U]
    linarith [Real.rpow_nonneg hx0.le a,show c=9.509 by rfl]
  obtain ⟨hlow,hup,hsq⟩ := height_selection_bounds ends hx
  have hp : 0 < Real.pi := Real.pi_pos
  have hqlog : 0 ≤ Real.log (q:ℝ) := Real.log_nonneg (by exact_mod_cast hq)
  have hxlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have h1 : a/Real.pi ≤ 0.184 := by
    apply (div_le_iff₀ hp).2
    norm_num [a]
    linarith [Real.pi_gt_d20]
  have h2 : 1.999/Real.pi+1.056 ≤ 1.693 := by
    have H : (1.999:ℝ)/Real.pi ≤ 1.693-1.056 := by
      apply (div_le_iff₀ hp).2
      linarith [Real.pi_gt_d20]
    linarith
  have h3 : 5.591/(2*Real.pi)+12.310 ≤ 13.200 := by
    have H : (5.591:ℝ)/(2*Real.pi) ≤ 13.200-12.310 := by
      apply (div_le_iff₀ (show 0<2*Real.pi by positivity)).2
      linarith [Real.pi_gt_d20]
    linarith
  have hn : (0.337:ℝ) ≤ 0.585*a := by norm_num [a]
  have hu1 := div_le_div_of_nonneg_right hsq (show 0≤2*Real.pi by positivity)
  have hu2 := mul_le_mul_of_nonneg_left hup (show 0≤Real.log (q:ℝ)/Real.pi by positivity)
  have hu3 := mul_le_mul_of_nonneg_left hlow (show (0:ℝ)≤0.585 by norm_num)
  have H1 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hqlog hxlog)
  have H2 := mul_le_mul_of_nonneg_right h2 hqlog
  have H3 := mul_le_mul_of_nonneg_right hn hxlog
  apply (bmorHeight_scalar_receiver hq hU coeff.log_le coeff.const_le coeff.pi_log_le).trans
  unfold correctedHeightError
  have he : ((Real.log x)^2/3+5.591)/(2*Real.pi) =
      (Real.log x)^2/(6*Real.pi)+5.591/(2*Real.pi) := by ring
  rw [he] at hu1
  change (Real.log U)^2/(2*Real.pi)+(Real.log q/Real.pi-0.585)*Real.log U+
    1.056*Real.log q+12.310 ≤ _
  have hmid : Real.log (q:ℝ)/Real.pi*(a*Real.log x+1.999) =
      (a/Real.pi)*(Real.log q*Real.log x)+(1.999/Real.pi)*Real.log q := by ring
  rw [hmid] at hu2
  nlinarith only [hu1,hu2,hu3,H1,H2,H3,h3]

end Dashi.GRHEPHeightSelectionExact
