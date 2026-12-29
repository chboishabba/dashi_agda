import GRHAllCharacterSharpBudgetExact
import GRHEPParityExact
import GRHEPScalarExact

/-! Johl Brown / DASHI. Actual finite all-character assembly with a single
Euler-factor correction and the original parity census. EP pp.37–40,
Mathlib and zeta23 attribution retained. Source-written, unelaborated.
The input primitive half-jump estimate is the actual outstanding analytic
contour/spectral/Laurent result, not a new inverse assumption. -/
noncomputable section
namespace Dashi.GRHEPUniformCharacterAssemblyExact
open Dashi.GRHDirichletWeightedPrimeExact
open Dashi.GRHAllCharacterSharpBudgetExact
open Dashi.GRHEPParityExact
open scoped BigOperators

theorem even_charge {q : ℕ} [NeZero q] (hq : 3 ≤ q) (L : ℝ) :
    (∑ χ : DirichletCharacter ℂ q, if χ.Odd then 0 else L) =
      (q.totient : ℝ)*L/2 := by
  classical
  have hc := odd_character_card hq
  have hcard : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  have hcR : 2*((Finset.univ.filter (fun χ : DirichletCharacter ℂ q =>
      χ.Odd)).card:ℝ) = (q.totient:ℝ) := by exact_mod_cast hc
  simp_rw [show ∀ χ : DirichletCharacter ℂ q,
      (if χ.Odd then 0 else L) = L-(if χ.Odd then L else 0) from
      fun χ => by by_cases h : χ.Odd <;> simp [h]]
  rw [Finset.sum_sub_distrib,← Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,hcard]
  nlinarith only [hcR, show 2*((Finset.univ.filter
      (fun χ : DirichletCharacter ℂ q => χ.Odd)).card:ℝ)*L =
      (q.totient:ℝ)*L by rw [hcR]]

-- Pay the original missing Euler mass for EVERY character exactly once.
-- No principal/nonprincipal duplicated correction, no q=6 special case.
theorem uniform_character_assembly {q : ℕ} [NeZero q]
    (hq : 3 ≤ q) (a : ZMod q) (ha : IsUnit a)
    (x : ℕ) (hx : 2 ≤ x) {P B : ℝ} (hP0 : 0 ≤ P) (hB0 : 0 ≤ B)
    (hprincipal : |Chebyshev.psi (x:ℝ)-(x:ℝ)| ≤ P)
    (hprimitive : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero (NeZero.ne q)⟩
      ‖charPsiHalf χ.primitiveCharacter x‖ ≤
        B+(if χ.Odd then 0 else Real.log x)) :
    |psi a x-(x:ℝ)/(q.totient:ℝ)| ≤
      P/(q.totient:ℝ)+Real.log q*Real.log x/Real.log 2+B+Real.log x := by
  classical
  let L := Real.log (x:ℝ)
  let M := Real.log (q:ℝ)*L/Real.log 2
  let E := fun χ : DirichletCharacter ℂ q =>
    M+B+L/2+(if χ.Odd then 0 else L)+(if χ=1 then P else 0)
  have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (show 1 ≤ x by omega))
  have hE : ∀ χ, ‖charPsi χ x-principalTerm χ x‖ ≤ E χ := by
    intro χ
    have hM := primitive_difference_le_scalar χ (show 1 ≤ x by omega)
    have htri : ‖charPsi χ x-principalTerm χ x‖ ≤
        ‖charPsi χ x-primitivePsi χ x‖+
          ‖primitivePsi χ x-principalTerm χ x‖ := by
      rw [show charPsi χ x-principalTerm χ x =
        (charPsi χ x-primitivePsi χ x)+(primitivePsi χ x-principalTerm χ x) by ring]
      exact norm_add_le _ _
    rw [norm_sub_rev (charPsi χ x) (primitivePsi χ x)] at htri
    by_cases hχ : χ=1
    · have hd : χ.conductor=1 :=
        (DirichletCharacter.eq_one_iff_conductor_eq_one
          (χ := χ) (NeZero.ne q)).1 hχ
      have hp : ‖primitivePsi χ x-principalTerm χ x‖ ≤ P := by
        rw [primitivePsi_conductor_one χ x hd,principalTerm,if_pos hχ,
          ← Complex.ofReal_natCast,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
        exact hprincipal
      have he : 0 ≤ (if χ.Odd then 0 else L) := by split_ifs <;> linarith
      dsimp [E,M,L] at *
      rw [if_pos hχ]
      linarith
    · letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero (NeZero.ne q)⟩
      have hhalf := charPsi_half_jump χ.primitiveCharacter x
      have hprim := hprimitive χ hχ
      have hp : ‖primitivePsi χ x-principalTerm χ x‖ ≤
          B+(if χ.Odd then 0 else L)+L/2 := by
        rw [principalTerm,if_neg hχ,sub_zero]
        change ‖charPsi χ.primitiveCharacter x‖ ≤ _
        have ht : ‖charPsi χ.primitiveCharacter x‖ ≤
            ‖charPsi χ.primitiveCharacter x-charPsiHalf χ.primitiveCharacter x‖+
              ‖charPsiHalf χ.primitiveCharacter x‖ := by
          rw [show charPsi χ.primitiveCharacter x =
            (charPsi χ.primitiveCharacter x-charPsiHalf χ.primitiveCharacter x)+
               charPsiHalf χ.primitiveCharacter x by ring]
          exact norm_add_le _ _
        dsimp [L]
        linarith
      dsimp [E,M,L] at *
      rw [if_neg hχ]
      linarith
  have hs := character_error_assembly a ha x E hE
  have hc : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  have heven := even_charge hq L
  have hsum : (∑ χ : DirichletCharacter ℂ q, E χ) =
      (q.totient:ℝ)*(M+B+L)+P := by
    unfold E
    simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
      Finset.card_univ,hc,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    rw [heven]
    ring
  have hqpos : 0 < (q.totient:ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (show 0 < q by omega)
  rw [hsum] at hs
  calc
    _ ≤ ((q.totient:ℝ)*(M+B+L)+P)/(q.totient:ℝ) := hs
    _ = _ := by dsimp [M,L]; field_simp [hqpos.ne']; ring

-- Exact rational rounding of the combined log charge.
theorem combined_log_charge {Q L c : ℝ}
    (hQ : 1 ≤ Q) (hL : 0 ≤ L) (hc : c+1/2 ≤ 2.015) :
    (c*Q+1)*L ≤ (2.015*Q+0.5)*L := by
  apply mul_le_mul_of_nonneg_right _ hL
  nlinarith [mul_nonneg (show 0 ≤ 2.015-c by linarith)
    (show 0 ≤ Q-1 by linarith)]

def uniformR : ℝ → ℝ := fun Q => 3.81*Q+101

theorem uniformR_le_previous {Q : ℝ} (hQ : 0 ≤ Q) :
    uniformR Q ≤ 4.179*Q+108.563 := by
  unfold uniformR
  linarith

end Dashi.GRHEPUniformCharacterAssemblyExact
