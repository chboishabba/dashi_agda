import PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.HadamardFactorization.Order
import Zeta23.ThmE.CountByIntegralChi
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Tactic

/-! Version-matched integration candidate: PNT+ pin
471f10c8164d59ed782680c5cd5d884e632e43c9 (Matteo Cipollina and
contributors, Apache-2.0), zeta23 (Alpöge–Furman / Anthropic,
Apache-2.0). DASHI supplies actual completed-L specialization.
Not an assertion that the two upstream Lake packages already coexist. -/
noncomputable section
namespace Dashi.GRHEPActualHadamardExact
open Complex Complex.Hadamard Set Zeta23 Zeta23.ThmE

-- The origin is regular for the actual completed primitive nonprincipal actor.
theorem completed_origin_ne {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1 < q) (hp : χ.IsPrimitive) :
    completedLSym χ 0 ≠ 0 := by
  intro hz
  have h := (completedLSym_eq_zero_iff hq hp).mp hz
  have h' := h.2.1
  norm_num at h'

theorem completed_divisor_mult {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1 < q) (hp : χ.IsPrimitive)
    {r : ℂ} (hr : IsNontrivialZeroL χ r) :
    Int.toNat (MeromorphicOn.divisor (completedLSym χ) Set.univ r) =
      zeroMultL χ r := by
  have hd := differentiable_completedLSym (ne_one_of_primitive hq hp)
  rw [divisor_univ_eq_analyticOrderNatAt_int hd r,Int.toNat_natCast]
  exact analyticOrderNatAt_completedLSym hq (ne_one_of_primitive hq hp) hr.2.1

-- Every divisor index projects to an actual nontrivial L-zero.
theorem completed_index_zero {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1 < q) (hp : χ.IsPrimitive)
    (p : divisorZeroIndex₀ (completedLSym χ) Set.univ) :
    IsNontrivialZeroL χ (divisorZeroIndex₀_val p) := by
  apply (completedLSym_eq_zero_iff hq hp).mp
  by_contra hn
  have hd := differentiable_completedLSym (ne_one_of_primitive hq hp)
  have ho : analyticOrderAt (completedLSym χ) (divisorZeroIndex₀_val p) = 0 :=
    (hd.analyticAt _).analyticOrderAt_eq_zero.mpr hn
  have hv := divisorZeroIndex₀_val_mem_divisor_support p
  rw [divisor_univ_eq_analyticOrderNatAt_int hd,analyticOrderNatAt,ho] at hv
  simp at hv

-- Direct actual divisor-indexed application. The order hypothesis is
-- intentionally explicit; no independent entire function or zero list.
theorem completed_factorization {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1 < q) (hp : χ.IsPrimitive)
    (ho : EntireOfOrderAtMost 1 (completedLSym χ)) :
    ∃ A B : ℂ, ∀ z : ℂ,
      completedLSym χ z =
        Complex.exp (A*z+B)*divisorCanonicalProduct 1 (completedLSym χ) Set.univ z := by
  have hn := completed_origin_ne χ hq hp
  obtain ⟨P,hP,hfac⟩ := hadamard_factorization_of_order
    (f := completedLSym χ) (ρ := 1) (by norm_num) ⟨0,hn⟩ ho
  have hP' : P.degree ≤ 1 := by simpa using hP
  have hz : analyticOrderNatAt (completedLSym χ) 0 = 0 := by
    unfold analyticOrderNatAt
    rw [(ho.differentiable.analyticAt 0).analyticOrderAt_eq_zero.mpr hn]
    simp
  refine ⟨P.coeff 1,P.coeff 0,fun z => ?_⟩
  have H := hfac z
  rw [hz] at H
  have he : P.eval z = P.coeff 1*z+P.coeff 0 := by
    conv_lhs => rw [Polynomial.eq_X_add_C_of_degree_le_one hP']
    simp
  simpa [he] using H

-- Use the upstream *actual* infinite logarithmic derivative, not a
-- supplied derivative premise or a newly introduced product theorem.
theorem completed_logDeriv_divisor {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1 < q) (hp : χ.IsPrimitive)
    (ho : EntireOfOrderAtMost 1 (completedLSym χ)) :
    ∃ A : ℂ, ∀ z : ℂ, completedLSym χ z ≠ 0 →
      logDeriv (completedLSym χ) z =
        A + ∑' p : divisorZeroIndex₀ (completedLSym χ) Set.univ,
          (1/(z-divisorZeroIndex₀_val p)+1/divisorZeroIndex₀_val p) := by
  obtain ⟨A,B,hfac⟩ := completed_factorization χ hq hp ho
  have hs := ho.summable_norm_inv_pow_divisorZeroIndex₀
    (by norm_num : (0:ℝ) ≤ 1) ⟨0,completed_origin_ne χ hq hp⟩
  have hs' : Summable (fun p : divisorZeroIndex₀ (completedLSym χ) Set.univ =>
    ‖divisorZeroIndex₀_val p‖⁻¹ ^ (2:ℕ)) := by simpa using hs
  refine ⟨A,fun z hz => ?_⟩
  let E : ℂ → ℂ := fun w => Complex.exp (A*w+B)
  let C : ℂ → ℂ := divisorCanonicalProduct 1 (completedLSym χ) Set.univ
  have he : E z ≠ 0 := Complex.exp_ne_zero _
  have hc : C z ≠ 0 := by
    intro H
    apply hz
    rw [hfac z]
    change E z*C z = 0
    rw [H,mul_zero]
  have hder : HasDerivAt E (E z*A) z := by
    exact (((hasDerivAt_id z).const_mul A).add_const B).cexp
  have hlog : logDeriv E z = A := by
    rw [logDeriv_apply,hder.deriv]
    field_simp [he]
  have havo : ∀ p : divisorZeroIndex₀ (completedLSym χ) Set.univ,
    z ≠ divisorZeroIndex₀_val p := by
    intro p H
    apply hz
    rw [H]
    exact (completedLSym_eq_zero_iff hq hp).mpr (completed_index_zero χ hq hp p)
  have hC := logDeriv_divisorCanonicalProduct_one_eq_tsum hs' havo hc
  have hf : completedLSym χ = E*C := funext hfac
  calc
    logDeriv (completedLSym χ) z = logDeriv (E*C) z :=
      congrArg (fun g : ℂ → ℂ => logDeriv g z) hf
    _ = logDeriv E z + logDeriv C z := logDeriv_mul z he hc hder.differentiableAt
      (differentiableAt_divisorCanonicalProduct_univ 1 (completedLSym χ) hs' z)
    _ = _ := by rw [hlog]; exact congrArg (fun v => A+v) hC

-- Direct paired identity on the donor's real divisor index, retaining
-- each multiplicity slot. The final grouping to Zeta23.LZeros is separate.
theorem completed_paired_divisor {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1 < q) (hp : χ.IsPrimitive)
    (ho : EntireOfOrderAtMost 1 (completedLSym χ))
    {s w : ℂ} (hs : completedLSym χ s ≠ 0) (hw : completedLSym χ w ≠ 0) :
    logDeriv (completedLSym χ) s-logDeriv (completedLSym χ) w =
      ∑' p : divisorZeroIndex₀ (completedLSym χ) Set.univ,
        (1/(s-divisorZeroIndex₀_val p)-1/(w-divisorZeroIndex₀_val p)) := by
  obtain ⟨A,hA⟩ := completed_logDeriv_divisor χ hq hp ho
  let I := divisorZeroIndex₀ (completedLSym χ) Set.univ
  have hsum : Summable (fun p : I => ‖divisorZeroIndex₀_val p‖⁻¹ ^ (2:ℕ)) := by
    simpa [I] using ho.summable_norm_inv_pow_divisorZeroIndex₀
      (by norm_num : (0:ℝ) ≤ 1) ⟨0,completed_origin_ne χ hq hp⟩
  have havo (z : ℂ) (hz : completedLSym χ z ≠ 0) (p : I) :
      z ≠ divisorZeroIndex₀_val p := by
    intro H
    apply hz
    rw [H]
    exact (completedLSym_eq_zero_iff hq hp).mpr (completed_index_zero χ hq hp p)
  have h1 := summable_logDerivTerms_divisorZeroIndex₀_of_summable_inv_sq hsum (havo s hs)
  have h2 := summable_logDerivTerms_divisorZeroIndex₀_of_summable_inv_sq hsum (havo w hw)
  rw [hA s hs,hA w hw]
  rw [show (A + (∑' p : I, (1/(s-divisorZeroIndex₀_val p)+1/divisorZeroIndex₀_val p))) -
    (A + (∑' p : I, (1/(w-divisorZeroIndex₀_val p)+1/divisorZeroIndex₀_val p))) =
    (∑' p : I, (1/(s-divisorZeroIndex₀_val p)+1/divisorZeroIndex₀_val p)) -
    (∑' p : I, (1/(w-divisorZeroIndex₀_val p)+1/divisorZeroIndex₀_val p)) by ring]
  rw [← h1.tsum_sub h2]
  apply tsum_congr
  intro p
  ring

end Dashi.GRHEPActualHadamardExact
