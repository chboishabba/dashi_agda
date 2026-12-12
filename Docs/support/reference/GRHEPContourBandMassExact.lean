import GRHEPShiftedWidthMassExact
import Mathlib

/-! Actual same-carrier cutoff correction for EP Theorem 29.
Original Ernvall-Hytönen–Palojärvi, PNT+, zeta23, Mathlib attribution
retained; Johl Brown / DASHI reflected mass transport.
Source-written, not kernel-elaborated. -/
noncomputable section
namespace Dashi.GRHEPContourBandMassExact
open Complex Zeta23 Zeta23.ThmE
open Dashi.GRHEPRealMassExact
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : 1 < q) (hp : χ.IsPrimitive)

-- No count authority: split the literal omitted finite family by
-- sign and use the earlier same-carrier near multiplicity theorem.
theorem signed_band_mass
    (hz : ∀ r, IsNontrivialZeroL χ r → r.re = 1/2)
    {T : ℝ} (hT : 1 ≤ T)
    (s : Finset (Carrier χ hq hp))
    (hs : ∀ r ∈ s, T-1 ≤ |(r:ℂ).im| ∧ |(r:ℂ).im| ≤ T+1) :
    (∑ r ∈ s, (zeroMultL χ r:ℝ)) ≤
      (13/12)*(mass χ hq hp T+mass χ hq hp (-T)) := by
  classical
  let p := fun r : Carrier χ hq hp => 0 ≤ (r:ℂ).im
  have hpos : ∀ r ∈ s.filter p, |(r:ℂ).im-T| ≤ 1 := by
    intro r hr
    obtain ⟨hrS,hrP⟩ := Finset.mem_filter.mp hr
    have H := hs r hrS
    rw [abs_of_nonneg hrP] at H
    exact abs_le.mpr ⟨by linarith [H.1],by linarith [H.2]⟩
  have hneg : ∀ r ∈ s.filter (fun r => ¬ p r), |(r:ℂ).im-(-T)| ≤ 1 := by
    intro r hr
    obtain ⟨hrS,hrP⟩ := Finset.mem_filter.mp hr
    have H := hs r hrS
    have hn : (r:ℂ).im ≤ 0 := le_of_lt (lt_of_not_ge hrP)
    rw [abs_of_nonpos hn] at H
    exact abs_le.mpr ⟨by linarith [H.2],by linarith [H.1]⟩
  have H1 := near_multiplicity_le χ hq hp hz T (s.filter p) hpos
  have H2 := near_multiplicity_le χ hq hp hz (-T)
    (s.filter (fun r => ¬ p r)) hneg
  have hsplit :
      (∑ r ∈ s.filter p, (zeroMultL χ r:ℝ)) +
        (∑ r ∈ s.filter (fun r => ¬ p r), (zeroMultL χ r:ℝ)) =
      ∑ r ∈ s, (zeroMultL χ r:ℝ) :=
    Finset.sum_filter_add_sum_filter_not s p _
  linarith

theorem signed_band_uniform
    (hz : ∀ r, IsNontrivialZeroL χ r → r.re = 1/2)
    {T M : ℝ} (hT : 1 ≤ T)
    (s : Finset (Carrier χ hq hp))
    (hs : ∀ r ∈ s, T-1 ≤ |(r:ℂ).im| ∧ |(r:ℂ).im| ≤ T+1)
    (hplus : mass χ hq hp T ≤ M)
    (hminus : mass χ hq hp (-T) ≤ M) :
    (∑ r ∈ s, (zeroMultL χ r:ℝ)) ≤ (13/6)*M := by
  have H := signed_band_mass χ hq hp hz hT s hs
  linarith

-- Scalar kernel for the compact replay: no log-count source assumption.
def horizontalMassBudget (M h : ℝ) : ℝ :=
  (169/72)*M^2+(65/12)*M+1+6/h^2+3*Real.pi/(4*h)

theorem horizontalMassBudget_expand (M h : ℝ) :
    horizontalMassBudget M h =
      2*((13/12)*M)*((13/12)*M+1)+(13/4)*M+1+
        6/h^2+3*Real.pi/(4*h) := by
  unfold horizontalMassBudget
  ring

-- Q-shift makes the local interval certificate a polynomial on a ray.
theorem quadratic_ray {A B C Q : ℝ} (hQ : 1 ≤ Q)
    (hA : 0 < A) (hB : 0 < 2*A+B) (hC : 0 < A+B+C) :
    0 < A*Q^2+B*Q+C := by
  have h : 0 ≤ Q-1 := by linarith
  have h1 := mul_nonneg hA.le (sq_nonneg (Q-1))
  have h2 := mul_nonneg hB.le h
  have he : A*Q^2+B*Q+C =
      A*(Q-1)^2+(2*A+B)*(Q-1)+(A+B+C) := by ring
  rw [he]
  linarith


open Dashi.GRHEPShiftedWidthMassExact
open Dashi.GRHEPVariableWidthMassExact
open Dashi.GRHEPReflectedBudgetExact

-- The contour and spectral consumers use the very same original
-- multiplicity series; width 3/2 is the old reflected mass.
theorem mass_eq_shifted (t : ℝ) :
    mass χ hq hp t = shiftedMass χ hq hp (3/2) t := by
  unfold mass shiftedMass
  apply tsum_congr
  intro r
  unfold massTerm shiftedTerm reflectedMass widthKernel
  norm_num

theorem mass_height_cap
    (hz : ∀ r, IsNontrivialZeroL χ r → r.re=1/2)
    {t : ℝ} (ht : 0<|t|) :
    mass χ hq hp t ≤ Real.log (q:ℝ)-Real.log (2*Real.pi)+
      (1/2)*Real.log (9+t^2)+2+Real.pi/|t| := by
  rw [mass_eq_shifted χ hq hp]
  convert shiftedMass_height_cap χ hq hp hz
    (w:=3/2) (by norm_num) ht using 1 <;> norm_num

-- Close the scalar band cap directly, using the existing elementary
-- log bounds and rational pi enclosure rather than a new checker.
private theorem log_two_pi_lower : (1.829:ℝ) < Real.log (2*Real.pi) := by
  have hpi := Real.pi_gt_d2
  have h1 := Real.le_log_one_add_of_nonneg (x:=0.57) (by norm_num)
  have h2 : Real.log (1+0.57:ℝ) ≤ Real.log (Real.pi/2) :=
    Real.log_le_log (by norm_num) (by linarith)
  have h3 := Real.log_two_gt_d9
  have he : Real.log (2*Real.pi) =
      2*Real.log 2+Real.log (Real.pi/2) := by
    rw [Real.log_mul (by norm_num : (2:ℝ)≠0) Real.pi_ne_zero,
      Real.log_div Real.pi_ne_zero (by norm_num : (2:ℝ)≠0)]
    ring
  rw [he]
  norm_num at h1
  linarith

private theorem band_scalar {u H : ℝ} (hu : 9≤u) (hH : 11≤H)
    (huH : u≤H) :
    -Real.log (2*Real.pi)+(1/2)*Real.log (9+u^2)+2+Real.pi/u ≤
      Real.log H+0.5 := by
  have hu0 : 0<u := by linarith
  have hH0 : 0<H := by linarith
  have hp0 := Real.pi_pos
  have hp := Real.pi_lt_d2
  have hlog := Real.log_one_add_le_self (x:=9/u^2) (by positivity)
  have he : Real.log (9+u^2)=2*Real.log u+Real.log (1+9/u^2) := by
    rw [← Real.log_pow]
    rw [← Real.log_mul (pow_ne_zero _ hu0.ne') (by positivity : 1+9/u^2≠0)]
    congr 1
    field_simp [hu0.ne'] <;> ring
  have hlow := Real.one_sub_inv_le_log_of_pos (div_pos hH0 hu0)
  rw [Real.log_div hH0.ne' hu0.ne',inv_div] at hlow
  have hgap : 0≤(H-u)/H := div_nonneg (sub_nonneg.mpr huH) hH0.le
  have h1 : Real.pi/u-Real.pi/H ≤ (Real.pi/9)*((H-u)/H) := by
    have hc : Real.pi/u≤Real.pi/9 := div_le_div_of_nonneg_left hp0.le (by norm_num) hu
    have hi := mul_le_mul_of_nonneg_right hc hgap
    convert hi using 1
    field_simp [hu0.ne',hH0.ne'] <;> ring
  have h2 : 9/(2*u^2)-9/(2*H^2) ≤ (1/9)*((H-u)/H) := by
    have hc : 9/u^2≤1/9 := by
      apply (div_le_iff₀ (by positivity : 0<u^2)).2
      nlinarith
    have hhalf : 0≤(H+u)/(2*H) ∧ (H+u)/(2*H)≤1 :=
      ⟨by positivity,(div_le_iff₀ (by positivity)).2 (by linarith)⟩
    have hd : (9/u^2)*((H+u)/(2*H))≤1/9 :=
      (mul_le_mul_of_nonneg_left hhalf.2 (by positivity)).trans (by simpa using hc)
    have hh := mul_le_mul_of_nonneg_right hd hgap
    convert hh using 1
    field_simp [hu0.ne',hH0.ne'] <;> ring
  have hc : Real.pi/9+1/9≤1 := by linarith
  have hh := mul_le_mul_of_nonneg_right hc hgap
  have hegap : 1-u/H=(H-u)/H := by field_simp [hH0.ne']
  rw [hegap] at hlow
  have h3 : Real.pi/H≤3.15/11 :=
    (div_le_div_of_nonneg_right (show Real.pi≤3.15 by linarith) hH0.le).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hH)
  have h4 : 9/(2*H^2)≤9/(2*11^2) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    nlinarith
  rw [he]
  nlinarith [log_two_pi_lower]

-- Pay the actual signed band budget used by Theorem29. The interval
-- T-1<=|t|<=T+1 is retained; no same-character ordinate symmetry.
theorem actual_mass_band_cap
    (hz : ∀ r, IsNontrivialZeroL χ r → r.re=1/2)
    {T t : ℝ} (hT : 10≤T) (ht1 : T-1≤|t|) (ht2 : |t|≤T+1) :
    mass χ hq hp t ≤ Real.log ((q:ℝ)*(T+1))+0.5 := by
  have ht : 0<|t| := by linarith
  have H := mass_height_cap χ hq hp hz ht
  have hscalar := band_scalar (u:=|t|) (H:=T+1)
    (by linarith) (by linarith) ht2
  rw [sq_abs] at hscalar
  have hq0 : (q:ℝ)≠0 := by exact_mod_cast (NeZero.ne q)
  rw [Real.log_mul hq0 (by linarith : T+1≠0)]
  linarith

theorem actual_signed_band_uniform
    (hz : ∀ r, IsNontrivialZeroL χ r → r.re=1/2)
    {T : ℝ} (hT : 10≤T) (s : Finset (Carrier χ hq hp))
    (hs : ∀ r ∈ s, T-1≤|(r:ℂ).im| ∧ |(r:ℂ).im|≤T+1) :
    (∑ r ∈ s,(zeroMultL χ r:ℝ)) ≤
      (13/6)*(Real.log ((q:ℝ)*(T+1))+0.5) := by
  have hpos : 0≤T := by linarith
  apply signed_band_uniform χ hq hp hz (by linarith) s hs
  · apply actual_mass_band_cap χ hq hp hz hT <;> rw [abs_of_nonneg hpos] <;> linarith
  · apply actual_mass_band_cap χ hq hp hz hT <;>
      rw [abs_neg,abs_of_nonneg hpos] <;> linarith

end Dashi.GRHEPContourBandMassExact
