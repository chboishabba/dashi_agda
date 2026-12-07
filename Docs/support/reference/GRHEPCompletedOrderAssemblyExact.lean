import GRHEPCompletedGrowthExact
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Data.Nat.Factorial.Basic

/-! Actual half-plane growth via existing Mathlib Gamma convexity and
factorial bound. PNT+, zeta23 and Mathlib attribution retained.
Source-written, not elaborated. No additional analytic growth premise. -/
noncomputable section
namespace Dashi.GRHEPCompletedOrderAssemblyExact
open Complex Set Real Zeta23 Zeta23.ThmE DirichletCharacter Complex.Hadamard
open Dashi.GRHEPCompletedGrowthExact

theorem gamma_ceiling_bound {a : ℝ} (ha : 1/4 ≤ a) :
    Real.Gamma a ≤ max (Real.Gamma (1/4)) (Nat.factorial ⌈a⌉₊ : ℝ) := by
  let n := ⌈a⌉₊
  have hn : a ≤ (n:ℝ) := Nat.le_ceil a
  have hs : a ∈ segment ℝ (1/4:ℝ) ((n:ℝ)+1) := by
    rw [segment_eq_Icc (by linarith)]
    exact ⟨ha,by linarith⟩
  have H := Real.convexOn_Gamma.le_on_segment
    (show (1/4:ℝ) ∈ Ioi 0 by norm_num)
    (show (n:ℝ)+1 ∈ Ioi 0 by positivity) hs
  rw [Real.Gamma_nat_eq_factorial] at H
  exact H

theorem gamma_growth_box {a R : ℝ} (ha : 1/4 ≤ a) (haR : a+1 ≤ R)
    (hR : 1 ≤ R) :
    Real.Gamma a ≤ (|Real.Gamma (1/4)|+1)*Real.exp (R*Real.log R) := by
  let n := ⌈a⌉₊
  have ha0 : 0 ≤ a := by linarith
  have hn : (n:ℝ) ≤ R := by
    have H := Nat.ceil_lt_add_one ha0
    dsimp [n]
    linarith
  have hp : (n:ℝ)^n ≤ Real.exp (R*Real.log R) := by
    calc
      _ ≤ R^n := pow_le_pow_left₀ (Nat.cast_nonneg _) hn _
      _ = R^(n:ℝ) := (Real.rpow_natCast R n).symm
      _ ≤ R^R := Real.rpow_le_rpow_of_exponent_le hR hn
      _ = _ := by rw [Real.rpow_def_of_pos (by linarith : 0<R)]; congr 1; ring
  have hfac : (n.factorial:ℝ) ≤ Real.exp (R*Real.log R) :=
    (show (n.factorial:ℝ) ≤ (n:ℝ)^n by exact_mod_cast Nat.factorial_le_pow n).trans hp
  have hex : 1 ≤ Real.exp (R*Real.log R) :=
    Real.one_le_exp.mpr (mul_nonneg (by linarith) (Real.log_nonneg hR))
  apply (gamma_ceiling_bound ha).trans
  apply max_le
  · calc
      _ ≤ |Real.Gamma (1/4)|+1 := by linarith [le_abs_self (Real.Gamma (1/4))]
      _ ≤ _ := by nlinarith [mul_nonneg (abs_nonneg (Real.Gamma (1/4))) (sub_nonneg.mpr hex)]
  · exact hfac.trans (by nlinarith [mul_nonneg (abs_nonneg (Real.Gamma (1/4))) (Real.exp_pos (R*Real.log R)).le])

-- One conductor-dependent constant works for every nonprincipal character
-- of that conductor. No GRH or count assumption.
def rightGrowthConstant (q : ℕ) : ℝ :=
  4*(q:ℝ)+2*Real.log q+2*(|Real.Gamma (1/4)|+1)+2

theorem completed_right_growth {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : 1 < q) (hχ : χ ≠ 1) (s : ℂ) (hs : 1/2 ≤ s.re) :
    ‖completedLSym χ s‖ ≤ Real.exp
      (rightGrowthConstant q*(1+‖s‖)*Real.log (2+‖s‖)) := by
  let r : ℝ := 1+‖s‖
  let R : ℝ := 2+‖s‖
  let z : ℂ := (s+(parity χ:ℂ))/2
  let G : ℝ := |Real.Gamma (1/4)|+1
  have hr : 1 ≤ r := by dsimp [r]; positivity
  have hR : 1 ≤ R := by dsimp [R]; positivity
  have hs0 : 0 < s.re := by linarith
  have hqR : (1:ℝ) ≤ q := by exact_mod_cast hq.le
  have hp := parity_le_one' χ
  have hpar : (parity χ:ℝ) ≤ 1 := by exact_mod_cast hp
  have hre : s.re ≤ ‖s‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
  have hzre : z.re = (s.re+(parity χ:ℝ))/2 := by simp [z,Complex.div_re]; ring
  have hz : 1/4 ≤ z.re := by rw [hzre]; linarith [Nat.cast_nonneg (α:=ℝ) (parity χ)]
  have hzR : z.re+1 ≤ R := by rw [hzre]; dsimp [R]; linarith [norm_nonneg s]
  have hΓ : ‖Complex.Gamma z‖ ≤ G*Real.exp (R*Real.log R) :=
    (norm_Gamma_le_real z (by linarith)).trans (gamma_growth_box hz hzR hR)
  have hL := L_right_half χ hχ s hs
  have hqpow : ‖(q:ℂ)^(s/2)‖ ≤ Real.exp (r*Real.log q) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (show (0:ℝ)<q by positivity)]
    rw [Real.rpow_def_of_pos (show (0:ℝ)<q by positivity)]
    apply Real.exp_le_exp.mpr
    have H : (s/2).re ≤ r := by simp [Complex.div_re,r]; linarith
    simpa [mul_comm] using mul_le_mul_of_nonneg_left H (Real.log_nonneg hqR)
  have hπpow : ‖(Real.pi:ℂ)^(-(s+(parity χ:ℂ))/2)‖ ≤ 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    apply Real.rpow_le_one_of_one_le_of_nonpos Real.one_le_pi
    simp [Complex.div_re]
    linarith [Nat.cast_nonneg (α:=ℝ) (parity χ)]
  have hγeq : gammaFactor χ s = (Real.pi:ℂ)^(-(s+(parity χ:ℂ))/2)*Complex.Gamma z := by
    rw [gammaFactor_eq_parity,Complex.Gammaℝ_def]
    rfl
  have heq := (completed_eq_gamma_mul_L (χ:=χ) hq hs0).eq_of_nhds
  have hlog : (1/2:ℝ) ≤ Real.log R := by
    have H := Real.log_le_sub_one_of_pos (show (0:ℝ)<1/2 by norm_num)
    rw [Real.log_div (by norm_num : (1:ℝ)≠0) (by norm_num : (2:ℝ)≠0),Real.log_one] at H
    exact (by linarith : (1/2:ℝ)≤Real.log 2).trans
      (Real.log_le_log (by norm_num) (by dsimp [R]; positivity))
  have hRr : R ≤ 2*r := by dsimp [R,r]; linarith [norm_nonneg s]
  have hGe : G ≤ Real.exp G := by linarith [Real.add_one_le_exp G]
  have hLe : 2*(q:ℝ)*‖s‖ ≤ Real.exp (2*(q:ℝ)*r) := by
    have H := Real.add_one_le_exp (2*(q:ℝ)*r)
    have H' : 2*(q:ℝ)*‖s‖ ≤ 2*(q:ℝ)*r := by
      exact mul_le_mul_of_nonneg_left (by dsimp [r]; linarith) (by positivity)
    linarith
  rw [completedLSym,heq,Pi.mul_apply,hγeq,norm_mul,norm_mul,norm_mul]
  calc
    _ ≤ Real.exp (r*Real.log q)*(1*(G*Real.exp (R*Real.log R))*Real.exp (2*(q:ℝ)*r)) := by
      gcongr
      exact hL.trans hLe
    _ ≤ Real.exp (r*Real.log q)*(1*(Real.exp G*Real.exp (R*Real.log R))*Real.exp (2*(q:ℝ)*r)) := by
      gcongr
    _ = Real.exp (r*Real.log q+G+R*Real.log R+2*(q:ℝ)*r) := by
      simp only [Real.exp_add]; ring
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      change _ ≤ rightGrowthConstant q*r*Real.log R
      unfold rightGrowthConstant
      change _ ≤ (4*(q:ℝ)+2*Real.log q+2*G+2)*r*Real.log R
      have hlog0 : 0 ≤ Real.log R := by linarith
      have h1 := mul_le_mul_of_nonneg_left (show 1 ≤ 2*Real.log R by linarith) (show 0 ≤ r*Real.log q by positivity)
      have h2 := mul_le_mul_of_nonneg_left (show 1 ≤ 2*r*Real.log R by nlinarith) (show 0 ≤ G by positivity)
      have h3 := mul_le_mul_of_nonneg_right hRr hlog0
      have h4 := mul_le_mul_of_nonneg_left (show 1 ≤ 2*Real.log R by linarith) (show 0 ≤ 2*(q:ℝ)*r by positivity)
      nlinarith

theorem completed_order_actual {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : 1 < q) (hp : χ.IsPrimitive) :
    EntireOfOrderAtMost 1 (completedLSym χ) := by
  have hC : 0 < rightGrowthConstant q := by
    unfold rightGrowthConstant
    have H : 0 ≤ Real.log (q:ℝ) := Real.log_nonneg (by exact_mod_cast hq.le)
    positivity
  exact completed_order_of_right_log_growth χ hq hp hC hC
    (fun z hz => completed_right_growth χ hq (ne_one_of_primitive hq hp) z hz)
    (fun z hz => completed_right_growth χ⁻¹ hq (inv_ne_one (ne_one_of_primitive hq hp)) z hz)

end Dashi.GRHEPCompletedOrderAssemblyExact
