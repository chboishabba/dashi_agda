import GRHEPActualReflectionExact
import GRHEPShiftedWidthMassExact
import GRHEPScalarIntervalExact
import Zeta23.ThmE.FullLineChiProof
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.Analytic.Order
import Mathlib.Tactic

/-! Johl Brown / DASHI. Original EP far-left functional-equation
transport. Mathlib already supplies Complex.digamma_one_sub (not a
new reflection axiom), global LFunction_eq_completed_div_gammaFactor,
Gamma differentiation and zeta23 completedLSym_one_sub.
Mathlib and original zeta23/PNT+ authorship, Apache-2.0 retained.
Source-written, unelaborated. -/
noncomputable section
namespace Dashi.GRHEPFarLeftExact
open Complex Zeta23 Zeta23.ThmE Filter Topology
open Dashi.GRHEPActualReflectionExact Dashi.GRHEPShiftedWidthMassExact

-- Same archChi, extended to every nonpole argument, not merely the
-- right half-plane of the original archChi derivative theorem.
theorem arch_off_poles (q κ : ℕ) [NeZero q] (s : ℂ)
    (h : ∀ m : ℕ, (s+(κ:ℂ))/2 ≠ -(m:ℂ)) :
    archChi q κ s ≠ 0 ∧ DifferentiableAt ℂ (archChi q κ) s ∧
      logDeriv (archChi q κ) s =
        (Real.log q:ℂ)/2-(Real.log Real.pi:ℂ)/2+
          Complex.digamma ((s+(κ:ℂ))/2)/2 := by
  let f : ℂ → ℂ := fun z => (q:ℂ)^(z/2)
  let p : ℂ → ℂ := fun z => (Real.pi:ℂ)^(-(z+(κ:ℂ))/2)
  let a : ℂ → ℂ := fun z => (z+(κ:ℂ))/2
  let g : ℂ → ℂ := Complex.Gamma ∘ a
  have hpi : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hq : (q:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hf0 : f s ≠ 0 := q_cpow_ne_zero q s
  have hp0 : p s ≠ 0 := by simp [p,Complex.cpow_eq_zero_iff,hpi]
  have hg0 : g s ≠ 0 := Complex.Gamma_ne_zero h
  have hfd : DifferentiableAt ℂ f s := by
    change DifferentiableAt ℂ (fun z : ℂ => (q:ℂ)^(z/2)) s
    exact DifferentiableAt.const_cpow (by fun_prop) (Or.inl hq)
  have hpd : HasDerivAt p
      ((Real.pi:ℂ)^(-(s+(κ:ℂ))/2)*Complex.log (Real.pi:ℂ)*(-1/2)) s := by
    have hd : HasDerivAt (fun z : ℂ => -(z+(κ:ℂ))/2) (-1/2) s := by
      simpa using (((hasDerivAt_id s).add_const (κ:ℂ)).neg.div_const (2:ℂ))
    exact hd.const_cpow (Or.inl hpi)
  have had : HasDerivAt a (1/2:ℂ) s := by
    simpa [a] using ((hasDerivAt_id s).add_const (κ:ℂ)).div_const (2:ℂ)
  have hΓ : DifferentiableAt ℂ Complex.Gamma (a s) :=
    Complex.differentiableAt_Gamma _ h
  have hgd : DifferentiableAt ℂ g s := hΓ.comp s had.differentiableAt
  have he : archChi q κ = f*(p*g) := by
    funext z
    rfl
  have hlogp : logDeriv p s = -(Real.log Real.pi:ℂ)/2 := by
    rw [logDeriv_apply,hpd.deriv,← Complex.ofReal_log Real.pi_pos.le]
    change p s*(Real.log Real.pi:ℂ)*(-1/2)/p s=_
    field_simp [hp0] <;> ring
  have hlogg : logDeriv g s=Complex.digamma (a s)/2 := by
    change logDeriv (Complex.Gamma ∘ a) s = _
    rw [logDeriv_comp hΓ had.differentiableAt,had.deriv,← Complex.digamma_def]
    ring
  rw [he]
  refine ⟨mul_ne_zero hf0 (mul_ne_zero hp0 hg0),
    hfd.mul (hpd.differentiableAt.mul hgd),?_⟩
  rw [logDeriv_mul s hf0 (mul_ne_zero hp0 hg0) hfd (hpd.differentiableAt.mul hgd),
    logDeriv_mul s hp0 hg0 hpd.differentiableAt hgd,hlogp,hlogg]
  have hlogf : logDeriv f s=(Real.log q:ℂ)/2 := logDeriv_qpow s
  rw [hlogf]
  unfold a
  ring

-- Global identity with the actual original LFunction. It holds even
-- at Gamma poles under Mathlib's total division convention, but the
-- differentiated identity below is only used off those poles.
theorem actual_L_quotient {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : 1<q) : χ.LFunction = completedLSym χ / archChi q (parity χ) := by
  funext s
  rw [χ.LFunction_eq_completed_div_gammaFactor s (Or.inr (ne_of_gt hq))]
  rw [gammaFactor_eq_parity]
  simp only [Pi.div_apply,completedLSym,archChi]
  exact (mul_div_mul_left _ _ (q_cpow_ne_zero q s)).symm

theorem actual_logDeriv_off_poles {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : 1<q) (hp : χ.IsPrimitive) {s : ℂ}
    (hcomp : completedLSym χ s ≠ 0)
    (h : ∀ m : ℕ, (s+(parity χ:ℂ))/2 ≠ -(m:ℂ)) :
    logDeriv χ.LFunction s =
      logDeriv (completedLSym χ) s -
      ((Real.log q:ℂ)/2-(Real.log Real.pi:ℂ)/2+
        Complex.digamma ((s+(parity χ:ℂ))/2)/2) := by
  obtain ⟨hn,hd,hlog⟩ := arch_off_poles q (parity χ) s h
  rw [actual_L_quotient χ hq,logDeriv_div s hcomp hn
    (differentiable_completedLSym (ne_one_of_primitive hq hp) s) hd,hlog]

-- The reflected actual LFunction identity. Integer exclusion is
-- merely the literal Gamma reflection pole exclusion.
theorem reflected_L_logDeriv {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : 1<q) (hp : χ.IsPrimitive) {s : ℂ} (hs : s.re<0)
    (hw : ∀ m : ℤ, (s+(parity χ:ℂ))/2 ≠ (m:ℂ)) :
    logDeriv χ.LFunction s =
      -logDeriv χ⁻¹.LFunction (1-s) -(Real.log q:ℂ)+(Real.log Real.pi:ℂ)-
      (Complex.digamma (1-(s+(parity χ:ℂ))/2)+
        Complex.digamma ((1-s+(parity χ:ℂ))/2))/2+
      (Real.pi:ℂ)*Complex.cot ((Real.pi:ℂ)*((s+(parity χ:ℂ))/2))/2 := by
  have hn := ne_one_of_primitive hq hp
  have hni : χ⁻¹ ≠ 1 := by simpa using hn
  have hz : 1<(1-s).re := by simp; linarith
  have hz0 : 0<(1-s).re := by linarith
  have hL := DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hn) hz.le
  have hLi := DirichletCharacter.LFunction_ne_zero_of_one_le_re χ⁻¹ (Or.inl hni) hz.le
  have hcomp := completed_ne_of_re_outside χ hq hp (Or.inl hs.le)
  have hnat : ∀ m : ℕ, (s+(parity χ:ℂ))/2 ≠ -(m:ℂ) := by
    intro m
    simpa using hw (-(m:ℤ))
  have hleft := actual_logDeriv_off_poles χ hq hp hcomp hnat
  have hrefl := completed_logDeriv_reflect_inv χ hq hp (1-s)
  rw [show 1-(1-s)=s by ring] at hrefl
  have hright := logDeriv_completedLSym_sub_L_inv (χ:=χ) hq hn hni hz0 hL hLi
  rw [logDeriv_completedLSym_sub_L (χ:=χ) hq hn hz0 hL,
    logDeriv_archChi q (parity χ) hz0] at hright
  have hψ := Complex.digamma_one_sub hw
  linear_combination hleft + hrefl - hright + hψ/2

theorem reflected_L_nonreal {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : 1<q) (hp : χ.IsPrimitive) {s : ℂ} (hs : s.re<0) (ht : s.im≠0) :
    logDeriv χ.LFunction s =
      -logDeriv χ⁻¹.LFunction (1-s) -(Real.log q:ℂ)+(Real.log Real.pi:ℂ)-
      (Complex.digamma (1-(s+(parity χ:ℂ))/2)+
        Complex.digamma ((1-s+(parity χ:ℂ))/2))/2+
      (Real.pi:ℂ)*Complex.cot ((Real.pi:ℂ)*((s+(parity χ:ℂ))/2))/2 := by
  apply reflected_L_logDeriv χ hq hp hs
  intro m hm
  have he := congrArg Complex.im hm
  simp [Complex.div_ofNat_im] at he
  exact ht (by linarith)


-- The existing ordinary Theorem29 proof uses the literal exponential
-- cotangent estimate. No new analytic actor or bound hypothesis.
private theorem cot_norm_pos_im {z : ℂ} (hy : 0 < z.im) :
    ‖Complex.cot z‖ ≤ 1 + 1/z.im := by
  let A := Complex.exp (-z*I)
  let B := Complex.exp (z*I)
  let a := Real.exp z.im
  let b := Real.exp (-z.im)
  have ha : 0<a := Real.exp_pos _
  have hb : 0<b := Real.exp_pos _
  have hA : ‖A‖=a := by
    simp [A,a,Complex.norm_exp_mul_I]
  have hB : ‖B‖=b := by
    simp [B,b,Complex.norm_exp_mul_I]
  have hba : b<a := Real.exp_lt_exp.mpr (by linarith)
  have hcos : 2*‖Complex.cos z‖ ≤ a+b := by
    have h := norm_add_le B A
    rw [← Complex.two_cos z, norm_mul, Complex.norm_two, hB,hA] at h
    linarith
  have hsin : a-b ≤ 2*‖Complex.sin z‖ := by
    have h := norm_add_le (A-B) B
    rw [sub_add_cancel,hA,hB] at h
    have he : 2*‖Complex.sin z‖ = ‖A-B‖ := by
      calc
        _ = ‖(2:ℂ)*Complex.sin z‖ := by rw [norm_mul,Complex.norm_two]
        _ = ‖(A-B)*I‖ := by rw [Complex.two_sin] <;> rfl
        _ = _ := by simp [norm_mul]
    linarith
  have hs : 0<‖Complex.sin z‖ := by linarith
  have hAB : b*Real.exp (2*z.im)=a := by
    dsimp [a,b]
    rw [← Real.exp_add]
    congr 1
    ring
  have hgap : 2*z.im*b ≤ a-b := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*z.im)) hb.le
    rw [hAB] at h
    nlinarith
  have hfactor : 0≤1+1/z.im := by positivity
  have hratio : a+b ≤ (1+1/z.im)*(a-b) := by
    have h : 2*b ≤ (a-b)/z.im := (le_div_iff₀ hy).2 (by nlinarith [hgap])
    calc
      a+b = (a-b)+2*b := by ring
      _ ≤ (a-b)+(a-b)/z.im := add_le_add_left h _
      _ = _ := by ring
  rw [Complex.cot_eq_cos_div_sin,norm_div]
  apply (div_le_iff₀ hs).2
  have h := mul_le_mul_of_nonneg_left hsin hfactor
  nlinarith [hcos,hratio,h]

theorem cot_norm_height {z : ℂ} (hy : z.im ≠ 0) :
    ‖Complex.cot z‖ ≤ 1+1/|z.im| := by
  rcases lt_or_gt_of_ne hy with h | h
  · have hn : 0<(-z).im := by simp; linarith
    have H := cot_norm_pos_im hn
    rw [Complex.cot_eq_cos_div_sin,Complex.cos_neg,Complex.sin_neg,
      norm_div,norm_neg] at H
    rw [Complex.cot_eq_cos_div_sin,norm_div,abs_of_neg h]
    simpa using H
  · simpa [abs_of_pos h] using cot_norm_pos_im h

-- On the quarter-integer edge the two trigonometric norms coincide.
-- The hypothesis is the literal doubled real phase, not a zero-free
-- contour premise. The result holds even at height zero.
theorem cot_norm_quarter {z : ℂ} (hphase : Real.cos (2*z.re)=0) :
    ‖Complex.cot z‖ = 1 := by
  have hp := Real.cos_two_mul' z.re
  rw [hphase] at hp
  have htrig := Real.sin_sq_add_cos_sq z.re
  have hS : Real.sin z.re ^ 2 = 1/2 := by linarith
  have hC : Real.cos z.re ^ 2 = 1/2 := by linarith
  have hs : ‖Complex.sin z‖^2 =
      (Real.sin z.re*Real.cosh z.im)^2+
      (Real.cos z.re*Real.sinh z.im)^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,Complex.sin_eq]
    simp [← Complex.ofReal_sin,← Complex.ofReal_cos,
      ← Complex.ofReal_sinh,← Complex.ofReal_cosh,Complex.mul_re,
      Complex.mul_im]
  have hc : ‖Complex.cos z‖^2 =
      (Real.cos z.re*Real.cosh z.im)^2+
      (Real.sin z.re*Real.sinh z.im)^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,Complex.cos_eq]
    simp [← Complex.ofReal_sin,← Complex.ofReal_cos,
      ← Complex.ofReal_sinh,← Complex.ofReal_cosh,Complex.mul_re,
      Complex.mul_im,neg_sq]
  rw [mul_pow,mul_pow,hS,hC] at hs
  rw [mul_pow,mul_pow,hS,hC] at hc
  have hh := Real.cosh_sq_sub_sinh_sq z.im
  have hn : 0<‖Complex.sin z‖ := by
    have h := norm_nonneg (Complex.sin z)
    nlinarith [sq_nonneg (Real.sinh z.im)]
  have he : ‖Complex.cos z‖ = ‖Complex.sin z‖ := by
    nlinarith [norm_nonneg (Complex.cos z),norm_nonneg (Complex.sin z)]
  rw [Complex.cot_eq_cos_div_sin,norm_div,he,div_self (ne_of_gt hn)]

theorem cot_norm_pi_height {w : ℂ} (hw : w.im≠0) :
    ‖Complex.cot ((Real.pi:ℂ)*w)‖ ≤ 1+1/(Real.pi*|w.im|) := by
  have hi : ((Real.pi:ℂ)*w).im=Real.pi*w.im := by simp [Complex.mul_im]
  have hne : ((Real.pi:ℂ)*w).im≠0 := by
    rw [hi]; exact mul_ne_zero Real.pi_ne_zero hw
  simpa [hi,abs_mul,abs_of_pos Real.pi_pos] using cot_norm_height hne

-- Actual left contour address, with the original natural parity.
theorem cot_norm_left_edge (n κ : ℕ) (t : ℝ) :
    ‖Complex.cot ((Real.pi:ℂ)*(((-(n:ℂ)-1/2+(t:ℂ)*I)+(κ:ℂ))/2))‖ = 1 := by
  apply cot_norm_quarter
  have he : 2*((Real.pi:ℂ)*(((-(n:ℂ)-1/2+(t:ℂ)*I)+(κ:ℂ))/2)).re =
      -(Real.pi/2)+(((κ:ℤ)-(n:ℤ)):ℝ)*Real.pi := by
    simp [Complex.mul_re,Complex.div_ofNat_re]
    ring
  rw [he,Real.cos_add_int_mul_pi,Real.cos_neg,Real.cos_pi_div_two,mul_zero]

private theorem log_norm_right {z : ℂ} (hz : 0<z.re) (hn : 1≤‖z‖) :
    ‖Complex.log z‖ ≤ Real.log ‖z‖+Real.pi/2 := by
  have ha := Complex.abs_arg_le_pi_div_two_iff.mpr hz.le
  have hlog := Real.log_nonneg hn
  calc
    _ ≤ |(Complex.log z).re|+|(Complex.log z).im| :=
      Complex.norm_le_abs_re_add_abs_im _
    _ ≤ _ := by rw [Complex.log_re,Complex.log_im,abs_of_nonneg hlog]; linarith

private theorem digamma_norm_height {z : ℂ} (hz : 0<z.re)
    (hn : 1≤‖z‖) (ht : 0<|z.im|) :
    ‖Complex.digamma z‖ ≤ Real.log ‖z‖+Real.pi/2+Real.pi/(2*|z.im|) := by
  have h := norm_add_le (Complex.digamma z-Complex.log z) (Complex.log z)
  rw [sub_add_cancel] at h
  linarith [digamma_log_height_sharp hz ht,log_norm_right hz hn]

-- Direct actual reflected logarithmic derivative, before the final
-- scalar comparison with the original Lemma26 constants.
theorem reflected_norm_height {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : 1<q) (hp : χ.IsPrimitive) {s : ℂ} (hs : s.re < -1)
    (ht : 2 < |s.im|) :
    let w := (s+(parity χ:ℂ))/2
    let z := (1-s+(parity χ:ℂ))/2
    ‖logDeriv χ.LFunction s‖ ≤
      |Real.log q-Real.log Real.pi|+
      (Real.log ‖1-w‖+Real.log ‖z‖)/2+
      1+Real.pi+(Real.pi+1)/|s.im| := by
  dsimp
  let w := (s+(parity χ:ℂ))/2
  let z := (1-s+(parity χ:ℂ))/2
  have hpar : 0≤(parity χ:ℝ) := Nat.cast_nonneg _
  have hpar1 : (parity χ:ℝ)≤1 := by
    exact_mod_cast parity_le_one' χ
  have hwre : 0<(1-w).re := by
    simp [w,Complex.div_ofNat_re]; linarith
  have hzre : 0<z.re := by
    simp [z,Complex.div_ofNat_re]; linarith
  have hwi : w.im=s.im/2 := by simp [w,Complex.div_ofNat_im]
  have hzi : z.im= -s.im/2 := by simp [z,Complex.div_ofNat_im]
  have hwa : |(1-w).im|=|s.im|/2 := by
    simp [hwi,abs_div]
  have hza : |z.im|=|s.im|/2 := by rw [hzi,abs_div,abs_neg]; norm_num
  have hwN : 1≤‖1-w‖ := by
    have h := Complex.abs_im_le_norm (1-w)
    rw [hwa] at h; linarith
  have hzN : 1≤‖z‖ := by
    have h := Complex.abs_im_le_norm z
    rw [hza] at h; linarith
  have hwp := digamma_norm_height hwre hwN (by rw [hwa]; linarith)
  have hzp := digamma_norm_height hzre hzN (by rw [hza]; linarith)
  rw [hwa] at hwp
  rw [hza] at hzp
  have ht0 : 0<|s.im| := by linarith
  have hs0 : s.im≠0 := abs_pos.mp ht0
  have hw0 : w.im≠0 := by rw [hwi]; exact div_ne_zero hs0 (by norm_num)
  have hcot := cot_norm_pi_height hw0
  rw [hwi,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at hcot
  have hni : χ⁻¹≠1 := by simpa using ne_one_of_primitive hq hp
  have hr := logDeriv_sharp_right χ⁻¹ hni (c:=1-s.re) (by linarith) (-s.im)
  have he : ((1-s.re:ℝ):ℂ)+((-s.im:ℝ):ℂ)*I = 1-s := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  rw [he] at hr
  have hr1 : ‖logDeriv χ⁻¹.LFunction (1-s)‖ ≤ 1 := by
    apply hr.trans
    have hh : 0<1-s.re-1 := by linarith
    apply (div_le_iff₀ hh).2
    linarith
  have href := reflected_L_nonreal χ hq hp (s:=s) (by linarith) hs0
  change logDeriv χ.LFunction s =
      -logDeriv χ⁻¹.LFunction (1-s)-(Real.log q:ℂ)+(Real.log Real.pi:ℂ)-
      (Complex.digamma (1-w)+Complex.digamma z)/2+
      (Real.pi:ℂ)*Complex.cot ((Real.pi:ℂ)*w)/2 at href
  have hscalar : ‖(-(Real.log q:ℂ)+(Real.log Real.pi:ℂ))‖ =
      |Real.log q-Real.log Real.pi| := by
    rw [← Complex.ofReal_neg,← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs]
    rw [show -Real.log q+Real.log Real.pi = -(Real.log q-Real.log Real.pi) by ring,abs_neg]
  have hD : ‖(Complex.digamma (1-w)+Complex.digamma z)/2‖ ≤
      (‖Complex.digamma (1-w)‖+‖Complex.digamma z‖)/2 := by
    rw [norm_div,Complex.norm_two]
    exact div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
  have hC : ‖(Real.pi:ℂ)*Complex.cot ((Real.pi:ℂ)*w)/2‖ ≤
      Real.pi/2+1/|s.im| := by
    rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,Complex.norm_two]
    have hh := mul_le_mul_of_nonneg_left hcot Real.pi_pos.le
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).2
    have heq : Real.pi*(1+1/(Real.pi*(|s.im|/2))) =
        (Real.pi/2+1/|s.im|)*2 := by
      field_simp [Real.pi_ne_zero,ne_of_gt ht0] <;> ring
    linarith [heq]
  have hW : Real.pi/(2*(|s.im|/2)) = Real.pi/|s.im| := by ring_nf
  rw [hW] at hwp hzp
  rw [href,show -logDeriv χ⁻¹.LFunction (1-s)-(Real.log q:ℂ)+(Real.log Real.pi:ℂ) =
    -logDeriv χ⁻¹.LFunction (1-s)+(-(Real.log q:ℂ)+(Real.log Real.pi:ℂ)) by ring]
  have h1 := norm_add_le (-logDeriv χ⁻¹.LFunction (1-s))
      (-(Real.log q:ℂ)+(Real.log Real.pi:ℂ))
  rw [norm_neg,hscalar] at h1
  have h2 := norm_sub_le
      (-logDeriv χ⁻¹.LFunction (1-s)+(-(Real.log q:ℂ)+(Real.log Real.pi:ℂ)))
      ((Complex.digamma (1-w)+Complex.digamma z)/2)
  have h3 := norm_add_le
      (-logDeriv χ⁻¹.LFunction (1-s)+(-(Real.log q:ℂ)+(Real.log Real.pi:ℂ))-
        (Complex.digamma (1-w)+Complex.digamma z)/2)
      ((Real.pi:ℂ)*Complex.cot ((Real.pi:ℂ)*w)/2)
  change ‖-logDeriv χ⁻¹.LFunction (1-s)+(-(Real.log q:ℂ)+(Real.log Real.pi:ℂ))-
      (Complex.digamma (1-w)+Complex.digamma z)/2+
      (Real.pi:ℂ)*Complex.cot ((Real.pi:ℂ)*w)/2‖ ≤ _
  have heq : (Real.pi+1)/|s.im| = Real.pi/|s.im|+1/|s.im| := by ring
  rw [heq]
  linarith

#print axioms cot_norm_height
#print axioms cot_norm_left_edge
#print axioms reflected_norm_height


-- Transfer the reflected argument 1-w back to the original EP
-- argument w. This is the stronger ordinary bound immediately
-- preceding Lemma26 in GRHEPTheorem29DirectMass20261207.md.
theorem reflected_norm_original_shape {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1<q) (hp : χ.IsPrimitive)
    {s : ℂ} (hs : s.re < -1) (ht : 2 < |s.im|) :
    let w := (s+(parity χ:ℂ))/2
    let z := (1-s+(parity χ:ℂ))/2
    ‖logDeriv χ.LFunction s‖ ≤
      |Real.log q-Real.log Real.pi|+
      (Real.log ‖w‖+Real.log ‖z‖)/2+
      1+Real.pi+(Real.pi+2)/|s.im| := by
  dsimp
  let w := (s+(parity χ:ℂ))/2
  let z := (1-s+(parity χ:ℂ))/2
  have h := reflected_norm_height χ hq hp hs ht
  change ‖logDeriv χ.LFunction s‖ ≤
      |Real.log q-Real.log Real.pi|+
      (Real.log ‖1-w‖+Real.log ‖z‖)/2+
      1+Real.pi+(Real.pi+1)/|s.im| at h
  have hi : |w.im|=|s.im|/2 := by
    simp [w,Complex.div_ofNat_im,abs_div]
  have hN := Complex.abs_im_le_norm w
  rw [hi] at hN
  have hw : 0<‖w‖ := by linarith
  have hw' : 0<‖1-w‖ := by
    have h' := Complex.abs_im_le_norm (1-w)
    have he : |(1-w).im|=|w.im| := by simp
    rw [he,hi] at h'
    linarith
  have htri : ‖1-w‖≤1+‖w‖ := by simpa using norm_sub_le (1:ℂ) w
  have hlog : Real.log ‖1-w‖ ≤ Real.log (1+‖w‖) :=
    Real.log_le_log hw' htri
  have hratio := Real.log_le_sub_one_of_pos
    (div_pos (by positivity : 0<1+‖w‖) hw)
  rw [Real.log_div (by positivity : (1+‖w‖)≠0) hw.ne'] at hratio
  have hEq : (1+‖w‖)/‖w‖-1=1/‖w‖ := by
    field_simp [hw.ne'] <;> ring
  rw [hEq] at hratio
  have hh : 0<|s.im|/2 := by linarith
  have hInv := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤1) hh hN
  have hEq' : 1/(|s.im|/2)=2/|s.im| := by ring
  rw [hEq'] at hInv
  have hc : Real.log ‖1-w‖ ≤ Real.log ‖w‖+2/|s.im| := by linarith
  have he : (Real.pi+2)/|s.im| =
      (Real.pi+1)/|s.im|+1/|s.im| := by ring
  rw [he]
  linarith

#print axioms reflected_norm_original_shape


-- Use the entire reciprocal Gamma, not Gamma's total value at a pole.
-- This recursion isolates exactly one linear zero at the specified
-- negative integer. Mathlib Gamma/Beta owns the global recurrence.
def gammaPoleUnit : ℕ → ℂ → ℂ
  | 0 => fun z => (Complex.Gamma (z+1))⁻¹
  | n+1 => fun z => z*gammaPoleUnit n (z+1)

theorem gammaPoleUnit_factor (n : ℕ) (z : ℂ) :
    (Complex.Gamma z)⁻¹ = (z+(n:ℂ))*gammaPoleUnit n z := by
  induction n generalizing z with
  | zero =>
    simpa [gammaPoleUnit] using
      Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one z
  | succ n ih =>
    rw [Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one z,ih (z+1)]
    simp only [gammaPoleUnit,Nat.cast_succ]
    ring

theorem gammaPoleUnit_analytic (n : ℕ) (z : ℂ) :
    AnalyticAt ℂ (gammaPoleUnit n) z := by
  induction n generalizing z with
  | zero =>
    change AnalyticAt ℂ (fun w => (Complex.Gamma (w+1))⁻¹) z
    exact (Complex.differentiable_one_div_Gamma.analyticAt (z+1)).comp
      (by fun_prop)
  | succ n ih =>
    change AnalyticAt ℂ (fun w => w*gammaPoleUnit n (w+1)) z
    exact analyticAt_id.mul ((ih (z+1)).comp (by fun_prop))

theorem gammaPoleUnit_ne (n : ℕ) : gammaPoleUnit n (-(n:ℂ)) ≠ 0 := by
  induction n with
  | zero => simp [gammaPoleUnit,Complex.Gamma_one]
  | succ n ih =>
    simp only [gammaPoleUnit,Nat.cast_succ]
    have he : -((n:ℂ)+1)+1=-(n:ℂ) := by ring
    rw [he]
    apply mul_ne_zero _ ih
    exact neg_ne_zero.mpr (by exact_mod_cast (Nat.succ_ne_zero n))

-- Recover the literal entire L as the completed source times the
-- reciprocal of its archimedean factor, including at trivial zeros.
def archReciprocal (q κ : ℕ) (s : ℂ) : ℂ :=
    ((q:ℂ)^(s/2))⁻¹ *
    ((Real.pi:ℂ)^(-(s+(κ:ℂ))/2))⁻¹

theorem archReciprocal_analytic (q κ : ℕ) [NeZero q] (s : ℂ) :
    AnalyticAt ℂ (archReciprocal q κ) s := by
  have hq : (q:ℂ)≠0 := by exact_mod_cast NeZero.ne q
  have hp : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
  have h1 : Differentiable ℂ (fun z : ℂ => (q:ℂ)^(z/2)) :=
    fun z => DifferentiableAt.const_cpow (by fun_prop) (Or.inl hq)
  have h2 : Differentiable ℂ (fun z : ℂ => (Real.pi:ℂ)^(-(z+(κ:ℂ))/2)) :=
    fun z => DifferentiableAt.const_cpow (by fun_prop) (Or.inl hp)
  have h1n : (q:ℂ)^(s/2)≠0 := q_cpow_ne_zero q s
  have h2n : (Real.pi:ℂ)^(-(s+(κ:ℂ))/2)≠0 := by
    simp [Complex.cpow_eq_zero_iff,hp]
  exact ((h1.analyticAt s).inv h1n).mul ((h2.analyticAt s).inv h2n)

theorem archReciprocal_ne (q κ : ℕ) [NeZero q] (s : ℂ) :
    archReciprocal q κ s≠0 := by
  have hp : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
  unfold archReciprocal
  exact mul_ne_zero (inv_ne_zero (q_cpow_ne_zero q s))
    (inv_ne_zero (by simp [Complex.cpow_eq_zero_iff,hp]))

theorem actual_L_reciprocal {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1<q) (s : ℂ) :
    χ.LFunction s = completedLSym χ s * archReciprocal q (parity χ) s *
      (Complex.Gamma ((s+(parity χ:ℂ))/2))⁻¹ := by
  rw [actual_L_quotient χ hq]
  simp only [Pi.div_apply,archChi,archReciprocal,div_eq_mul_inv,mul_inv]
  ring

-- Address all Gamma poles by p=-κ-2n, so even origin is n=0,
-- odd first negative zero is n=0. This removes parity reindexing
-- ambiguity in the explicit-formula trivial residue sum.
theorem actual_gamma_zero_order {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1<q) (hp : χ.IsPrimitive)
    (n : ℕ) :
    analyticOrderAt χ.LFunction (-(parity χ:ℂ)-2*(n:ℂ)) = 1 := by
  let p : ℂ := -(parity χ:ℂ)-2*(n:ℂ)
  let w : ℂ → ℂ := fun s => (s+(parity χ:ℂ))/2
  let h : ℂ → ℂ := fun s => completedLSym χ s *
    archReciprocal q (parity χ) s * gammaPoleUnit n (w s) / 2
  have hL := DirichletCharacter.differentiable_LFunction (ne_one_of_primitive hq hp)
  have hcomp := differentiable_completedLSym (ne_one_of_primitive hq hp)
  have hw : w p = -(n:ℂ) := by dsimp [w,p]; ring
  have hp0 : p.re≤0 := by
    simp [p,Complex.mul_re]
    linarith [Nat.cast_nonneg (α:=ℝ) (parity χ),Nat.cast_nonneg (α:=ℝ) n]
  have hcn := completed_ne_of_re_outside χ hq hp (Or.inl hp0)
  have ha : AnalyticAt ℂ h p := by
    exact (((hcomp.analyticAt p).mul (archReciprocal_analytic q (parity χ) p)).mul
      ((gammaPoleUnit_analytic n (w p)).comp (by unfold w; fun_prop))).div
      analyticAt_const (by norm_num)
  have hn : h p≠0 := by
    dsimp only [h]
    rw [hw]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hcn (archReciprocal_ne q (parity χ) p))
      (gammaPoleUnit_ne n)) (by norm_num)
  have he : ∀ s : ℂ, χ.LFunction s = (s-p)^1 • h s := by
    intro s
    rw [actual_L_reciprocal χ hq, gammaPoleUnit_factor n]
    simp only [pow_one,smul_eq_mul]
    dsimp [h,w,p]
    ring
  change analyticOrderAt χ.LFunction p=1
  exact ((hL.analyticAt p).analyticOrderAt_eq_natCast (n:=1)).2
    ⟨h,ha,hn,Filter.Eventually.of_forall he⟩

theorem actual_origin_order {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1<q) (hp : χ.IsPrimitive) :
    analyticOrderNatAt χ.LFunction 0 = 1-parity χ := by
  have hk := parity_le_one' χ
  have hL := DirichletCharacter.differentiable_LFunction (ne_one_of_primitive hq hp)
  have hcn := completed_ne_of_re_outside χ hq hp (z:= (0:ℂ)) (Or.inl (by simp))
  rcases (show parity χ=0 ∨ parity χ=1 by omega) with h0 | h1
  · have h := actual_gamma_zero_order χ hq hp 0
    simp [h0] at h
    simp [analyticOrderNatAt,h,h0]
  · have hn : χ.LFunction 0≠0 := by
      rw [actual_L_reciprocal χ hq,h1]
      apply mul_ne_zero (mul_ne_zero hcn (archReciprocal_ne q 1 0))
      apply inv_ne_zero
      apply Complex.Gamma_ne_zero
      intro n he
      have hr := congrArg Complex.re he
      simp [Complex.div_ofNat_re] at hr
      linarith [Nat.cast_nonneg (α:=ℝ) n]
    have ho := (hL.analyticAt 0).analyticOrderAt_eq_zero.mpr hn
    simp [analyticOrderNatAt,ho,h1]

theorem actual_negative_trivial_order {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1<q) (hp : χ.IsPrimitive)
    (n : ℕ) (hn : 1≤n) :
    analyticOrderNatAt χ.LFunction ((parity χ:ℂ)-2*(n:ℂ)) = 1 := by
  have hk := parity_le_one' χ
  have hm : parity χ≤n := le_trans hk hn
  have he : (parity χ:ℂ)-2*(n:ℂ) =
      -(parity χ:ℂ)-2*((n-parity χ:ℕ):ℂ) := by
    rw [Nat.cast_sub hm]
    ring
  rw [he,analyticOrderNatAt,actual_gamma_zero_order χ hq hp]
  rfl

#print axioms gammaPoleUnit_factor
#print axioms actual_gamma_zero_order
#print axioms actual_origin_order
#print axioms actual_negative_trivial_order


-- The quarter address avoids integer Gamma arguments for every
-- ordinate, including zero. No distance-to-pole hypothesis.
theorem leftEdge_gamma_off_integer (n κ : ℕ) (t : ℝ) (m : ℤ) :
    ((-(n:ℂ)-1/2+(t:ℂ)*I)+(κ:ℂ))/2 ≠ (m:ℂ) := by
  intro he
  have hr := congrArg Complex.re he
  simp [Complex.div_ofNat_re,Complex.mul_re] at hr
  have hR : 2*(κ:ℝ)-2*(n:ℝ)-1=4*(m:ℝ) := by linarith
  have hZ : 2*(κ:ℤ)-2*(n:ℤ)-1=4*m := by exact_mod_cast hR
  omega

private theorem digamma_norm_realpart {z : ℂ} (hz : 1≤z.re) :
    ‖Complex.digamma z‖ ≤ ‖z‖+Real.pi/2 := by
  have hz0 : 0<z.re := by linarith
  have hn : 1≤‖z‖ := hz.trans (Complex.re_le_norm z)
  have hlog := Real.log_le_sub_one_of_pos (show 0<‖z‖ by linarith)
  have hrec : 1/z.re≤1 := (div_le_iff₀ hz0).2 (by linarith)
  have h := norm_add_le (Complex.digamma z-Complex.log z) (Complex.log z)
  rw [sub_add_cancel] at h
  linarith [digamma_log_norm_sharp hz0,log_norm_right hz0 hn]

-- A deliberately weaker linear majorant is enough for the fixed
-- height left-edge limit: division by |s| cancels its linear growth.
-- Do not reuse it for the sharp horizontal Lemma26 coefficient.
theorem actual_leftEdge_norm {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1<q) (hp : χ.IsPrimitive)
    (n : ℕ) (hn : 2≤n) (t : ℝ) :
    ‖logDeriv χ.LFunction (-(n:ℂ)-1/2+(t:ℂ)*I)‖ ≤
      (n:ℝ)+1/2+|t|+|Real.log q-Real.log Real.pi|+Real.pi+4 := by
  let U : ℝ := (n:ℝ)+1/2
  let s : ℂ := -(n:ℂ)-1/2+(t:ℂ)*I
  let w := (s+(parity χ:ℂ))/2
  let z := (1-s+(parity χ:ℂ))/2
  have hU : 2≤U := by
    have h : (2:ℝ)≤n := by exact_mod_cast hn
    dsimp [U]; linarith
  have hsr : s.re = -U := by simp [s,U]; ring
  have hsi : s.im=t := by simp [s]
  have hpar : (0:ℝ)≤parity χ := Nat.cast_nonneg _
  have hpar1 : (parity χ:ℝ)≤1 := by exact_mod_cast parity_le_one' χ
  have hwre : (1-w).re=1+(U-(parity χ:ℝ))/2 := by
    simp [w,Complex.div_ofNat_re,hsr]; ring
  have hzre : z.re=(1+U+(parity χ:ℝ))/2 := by
    simp [z,Complex.div_ofNat_re,hsr]; ring
  have hwi : (1-w).im= -t/2 := by simp [w,Complex.div_ofNat_im,hsi]
  have hzi : z.im= -t/2 := by simp [z,Complex.div_ofNat_im,hsi]
  have hw1 : 1≤(1-w).re := by rw [hwre]; linarith
  have hz1 : 1≤z.re := by rw [hzre]; linarith
  have hwN : ‖1-w‖≤U/2+1+|t|/2 := by
    calc
      _ ≤ |(1-w).re|+|(1-w).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ _ := by
        rw [abs_of_nonneg (by linarith),hwre,hwi,abs_div,abs_neg,
          abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
        linarith
  have hzN : ‖z‖≤U/2+1+|t|/2 := by
    calc
      _ ≤ |z.re|+|z.im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ _ := by
        rw [abs_of_nonneg (by linarith),hzre,hzi,abs_div,abs_neg,
          abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
        linarith
  have hdw := digamma_norm_realpart hw1
  have hdz := digamma_norm_realpart hz1
  have hcot : ‖Complex.cot ((Real.pi:ℂ)*w)‖=1 :=
    cot_norm_left_edge n (parity χ) t
  have hni : χ⁻¹≠1 := by simpa using ne_one_of_primitive hq hp
  have hR := logDeriv_sharp_right χ⁻¹ hni (c:=1+U) (by linarith) (-t)
  have he : ((1+U:ℝ):ℂ)+((-t:ℝ):ℂ)*I=1-s := by
    apply Complex.ext <;> simp [hsr,hsi]
  rw [he] at hR
  have hR1 : ‖logDeriv χ⁻¹.LFunction (1-s)‖≤1 := by
    apply hR.trans
    have h : 0<1+U-1 := by linarith
    apply (div_le_iff₀ h).2
    linarith
  have hF := reflected_L_logDeriv χ hq hp (s:=s)
    (by rw [hsr]; linarith) (leftEdge_gamma_off_integer n (parity χ) t)
  change logDeriv χ.LFunction s =
    -logDeriv χ⁻¹.LFunction (1-s)-(Real.log q:ℂ)+(Real.log Real.pi:ℂ)-
    (Complex.digamma (1-w)+Complex.digamma z)/2+
    (Real.pi:ℂ)*Complex.cot ((Real.pi:ℂ)*w)/2 at hF
  have hscalar : ‖(-(Real.log q:ℂ)+(Real.log Real.pi:ℂ))‖ =
      |Real.log q-Real.log Real.pi| := by
    rw [← Complex.ofReal_neg,← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs]
    rw [show -Real.log q+Real.log Real.pi=-(Real.log q-Real.log Real.pi) by ring,abs_neg]
  have hD : ‖(Complex.digamma (1-w)+Complex.digamma z)/2‖ ≤
      (‖Complex.digamma (1-w)‖+‖Complex.digamma z‖)/2 := by
    rw [norm_div,Complex.norm_two]
    exact div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
  have hC : ‖(Real.pi:ℂ)*Complex.cot ((Real.pi:ℂ)*w)/2‖=Real.pi/2 := by
    rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos Real.pi_pos,Complex.norm_two,hcot,mul_one]
  let A := -logDeriv χ⁻¹.LFunction (1-s)
  let B := -(Real.log q:ℂ)+(Real.log Real.pi:ℂ)
  let D := (Complex.digamma (1-w)+Complex.digamma z)/2
  let C := (Real.pi:ℂ)*Complex.cot ((Real.pi:ℂ)*w)/2
  have hAB := norm_add_le A B
  have hABD := norm_sub_le (A+B) D
  have hABDC := norm_add_le (A+B-D) C
  have hA : ‖A‖≤1 := by dsimp [A]; rwa [norm_neg]
  change ‖logDeriv χ.LFunction s‖≤U+|t|+|Real.log q-Real.log Real.pi|+Real.pi+4
  rw [hF,show -logDeriv χ⁻¹.LFunction (1-s)-(Real.log q:ℂ)+(Real.log Real.pi:ℂ)-D+C
      = A+B-D+C by dsimp [A,B]; ring]
  change ‖A+B-D+C‖≤_
  change ‖B‖=_ at hscalar
  change ‖D‖≤_ at hD
  change ‖C‖=_ at hC
  linarith [Real.pi_pos]

#print axioms leftEdge_gamma_off_integer
#print axioms actual_leftEdge_norm


-- Actual zero partition from the original completed source and
-- reciprocal Gamma. No enumeration assumption, no zero symmetry.
theorem actual_L_zero_iff {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1<q) (hp : χ.IsPrimitive) (s : ℂ) :
    χ.LFunction s=0 ↔ IsNontrivialZeroL χ s ∨
      ∃ n : ℕ, s= -(parity χ:ℂ)-2*(n:ℂ) := by
  rw [actual_L_reciprocal χ hq]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with hC | hG
    · rcases mul_eq_zero.mp hC with hZ | hA
      · exact Or.inl ((completedLSym_eq_zero_iff hq hp).mp hZ)
      · exact False.elim (archReciprocal_ne q (parity χ) s hA)
    · have hG0 : Complex.Gamma ((s+(parity χ:ℂ))/2)=0 := inv_eq_zero.mp hG
      by_contra h
      have hnon : ∀ n : ℕ, (s+(parity χ:ℂ))/2≠-(n:ℂ) := by
        intro n he
        apply h
        exact Or.inr ⟨n,by linear_combination 2*he⟩
      exact Complex.Gamma_ne_zero hnon hG0
  · rintro (h | ⟨n,hn⟩)
    · rw [(completedLSym_eq_zero_iff hq hp).mpr h,zero_mul,zero_mul]
    · rw [hn]
      have he : (-(parity χ:ℂ)-2*(n:ℂ)+(parity χ:ℂ))/2=-(n:ℂ) := by ring
      rw [he,Complex.Gamma_neg_nat_eq_zero,inv_zero,mul_zero]

-- The fixed left edge has no actual zero: completed zeros are
-- strictly inside the critical strip; Gamma addresses are integral.
theorem actual_leftEdge_nonzero {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1<q) (hp : χ.IsPrimitive)
    (n : ℕ) (t : ℝ) :
    χ.LFunction (-(n:ℂ)-1/2+(t:ℂ)*I)≠0 := by
  intro H
  rcases (actual_L_zero_iff χ hq hp _).mp H with h | ⟨j,hj⟩
  · have hr := h.2.1
    simp [Complex.mul_re] at hr
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  · have h : ((-(n:ℂ)-1/2+(t:ℂ)*I)+(parity χ:ℂ))/2 =
        (-(j:ℤ):ℂ) := by
      rw [hj]
      push_cast
      ring
    exact leftEdge_gamma_off_integer n (parity χ) t (-(j:ℤ)) h

-- On nonreal lines outside the critical strip, the only possible
-- Gamma zeros (real addresses) have already been excluded.
theorem actual_L_nonreal_outside {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1<q) (hp : χ.IsPrimitive)
    {s : ℂ} (ht : s.im≠0) (hs : s.re≤0 ∨ 1≤s.re) : χ.LFunction s≠0 := by
  intro h
  rcases (actual_L_zero_iff χ hq hp s).mp h with hZ | ⟨j,hj⟩
  · rcases hs with hs | hs <;> linarith [hZ.2.1,hZ.2.2]
  · apply ht
    rw [hj]
    simp [Complex.mul_im]

#print axioms actual_L_zero_iff
#print axioms actual_leftEdge_nonzero


-- The original Lemma26 allowance can in fact be reached without an
-- Euler-constant lower bound. At heights <=4 use the surplus in 8/h;
-- at heights >=4 use the surplus in the two logarithms.
-- This preserves the original reflected proof and its hypotheses.
open Dashi.GRHEPScalarIntervalExact

theorem actual_lemma26_no_gamma {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1<q) (hp : χ.IsPrimitive)
    {s : ℂ} (hs : s.re < -1) (ht : 2<|s.im|) :
    let w := (s+(parity χ:ℂ))/2
    let z := (1-s+(parity χ:ℂ))/2
    ‖logDeriv χ.LFunction s‖ ≤
      |Real.log q-Real.log Real.pi|+
      1.5*(Real.log ‖w‖+Real.log ‖z‖)+3.570+8/|s.im| := by
  dsimp
  let w := (s+(parity χ:ℂ))/2
  let z := (1-s+(parity χ:ℂ))/2
  let H := |s.im|
  have hH : 0<H := by dsimp [H]; linarith
  have hw : H/2≤‖w‖ := by
    have he := Complex.abs_im_le_norm w
    have hi : |w.im|=H/2 := by simp [w,H,Complex.div_ofNat_im,abs_div]
    rw [hi] at he
    exact he
  have hz : H/2≤‖z‖ := by
    have he := Complex.abs_im_le_norm z
    have hi : |z.im|=H/2 := by simp [z,H,Complex.div_ofNat_im,abs_div]
    rw [hi] at he
    exact he
  have hw1 : 1≤‖w‖ := by dsimp [H] at hw; linarith
  have hz1 : 1≤‖z‖ := by dsimp [H] at hz; linarith
  have hlogs : 0≤Real.log ‖w‖+Real.log ‖z‖ :=
    add_nonneg (Real.log_nonneg hw1) (Real.log_nonneg hz1)
  have hpib : Real.pi≤3.142 := ib_pi.2.trans (by norm_num)
  have Hraw := reflected_norm_original_shape χ hq hp hs ht
  change ‖logDeriv χ.LFunction s‖≤
      |Real.log q-Real.log Real.pi|+
      (Real.log ‖w‖+Real.log ‖z‖)/2+1+Real.pi+(Real.pi+2)/H at Hraw
  apply Hraw.trans
  change |Real.log q-Real.log Real.pi|+
      (Real.log ‖w‖+Real.log ‖z‖)/2+1+Real.pi+(Real.pi+2)/H ≤
      |Real.log q-Real.log Real.pi|+
      1.5*(Real.log ‖w‖+Real.log ‖z‖)+3.570+8/H
  have hsurplus : 0≤(6-Real.pi)/H := div_nonneg (by linarith) hH.le
  have he : 8/H-(Real.pi+2)/H=(6-Real.pi)/H := by ring
  by_cases hsmall : H≤4
  · have hpay : (2.858:ℝ)/4≤(6-Real.pi)/H := by
      calc
        _ ≤ (2.858:ℝ)/H :=
          div_le_div_of_nonneg_left (by norm_num) hH hsmall
        _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hH.le
    linarith
  · have hlarge : 4≤H := le_of_lt (lt_of_not_ge hsmall)
    have hw2 : 2≤‖w‖ := by linarith
    have hz2 : 2≤‖z‖ := by linarith
    have h2 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    have hwl := Real.log_le_log (by norm_num : (0:ℝ)<2) hw2
    have hzl := Real.log_le_log (by norm_num : (0:ℝ)<2) hz2
    norm_num at h2
    linarith

#print axioms actual_lemma26_no_gamma

#print axioms reflected_L_logDeriv
end Dashi.GRHEPFarLeftExact
