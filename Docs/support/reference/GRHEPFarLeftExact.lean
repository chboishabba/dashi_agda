import GRHEPActualReflectionExact
import GRHEPShiftedWidthMassExact
import Zeta23.ThmE.FullLineChiProof
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Tactic

/-! Johl Brown / DASHI. Original EP far-left functional-equation
transport. Mathlib already supplies Complex.digamma_one_sub (not a
new reflection axiom), global LFunction_eq_completed_div_gammaFactor,
Gamma differentiation and zeta23 completedLSym_one_sub.
Mathlib and original zeta23/PNT+ authorship, Apache-2.0 retained.
Source-written, unelaborated. -/
noncomputable section
namespace Dashi.GRHEPFarLeftExact
open Complex Zeta23 Zeta23.ThmE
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

#print axioms reflected_L_logDeriv
end Dashi.GRHEPFarLeftExact
