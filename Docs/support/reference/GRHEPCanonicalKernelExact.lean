import GRHEPPerronPairedExact
import Zeta23.ThmE.FullLineChi
import Zeta23.WeilEF.ZeroSummability

/-! Recover the original reciprocal-square summability owner, rather than
introducing another zero enumeration. Alpöge–Furman / Anthropic zeta23
and Mathlib contributors retain attribution (Apache-2.0); DASHI supplies
the canonical-product kernel comparison. Source-written, unelaborated. -/
noncomputable section
namespace Dashi.GRHEPCanonicalKernelExact
open Complex Set Filter Zeta23 Zeta23.ThmE Zeta23.WeilEF
open Dashi.GRHEPPerronPairedExact

theorem primitive_weight_summable {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1 < q) (hp : χ.IsPrimitive) :
    Summable (fun ρ : (LZeros (LSeam_of hq hp)).carrier =>
      ((LZeros (LSeam_of hq hp)).mult ρ : ℝ) /
        (1 + Complex.normSq (gammaOf ρ))) := by
  obtain ⟨A,hA,hloc⟩ := localCountChi hq hp
  apply zero_sum_inv_sq_gen (LZeros (LSeam_of hq hp)) hA
  intro t
  rw [LZeros_N]
  exact hloc t

def canonicalKernel (s r : ℂ) : ℂ := (s-r)⁻¹+r⁻¹

theorem canonical_eq_paired (s r : ℂ) :
    canonicalKernel s r = (s-r)⁻¹-((0:ℂ)-r)⁻¹ := by
  simp [canonicalKernel]

theorem canonical_difference (s w r : ℂ) :
    canonicalKernel s r-canonicalKernel w r =
      (s-r)⁻¹-(w-r)⁻¹ := by
  unfold canonicalKernel
  ring

-- Uniform comparison outside a single compact ordinate window. Neither
-- the critical-line hypothesis nor distinct-zero counting is required.
theorem paired_compact_weight {s w r : ℂ} {R : ℝ}
    (hR : 0 ≤ R) (hs : ‖s‖ ≤ R) (hw : ‖w‖ ≤ R)
    (hr : 0 ≤ r.re ∧ r.re ≤ 1)
    (ht : 2*R+2 ≤ |r.im|) :
    ‖(s-r)⁻¹-(w-r)⁻¹‖ ≤
      16*R/(1+Complex.normSq (gammaOf r)) := by
  let y := |r.im|
  have hy : 2 ≤ y := by dsimp [y]; linarith
  have hri : y ≤ ‖r‖ := Complex.abs_im_le_norm _
  have hd : y/2 ≤ ‖s-r‖ := by
    have H := norm_le_norm_sub_add r s
    rw [norm_sub_rev r s] at H
    dsimp [y] at *
    linarith
  have he : y/2 ≤ ‖w-r‖ := by
    have H := norm_le_norm_sub_add r w
    rw [norm_sub_rev r w] at H
    dsimp [y] at *
    linarith
  have hc : ‖w-s‖ ≤ 2*R := (norm_sub_le _ _).trans (by linarith)
  have hg : 1+Complex.normSq (gammaOf r) ≤ 2*y^2 := by
    rw [Complex.normSq_apply,gammaOf_re,gammaOf_im]
    dsimp [y] at *
    rw [sq_abs]
    have h1 : (1/2-r.re)^2 ≤ (1/4:ℝ) := by
      nlinarith [mul_nonneg hr.1 (sub_nonneg.mpr hr.2)]
    nlinarith [sq_abs r.im, sq_nonneg (|r.im|-2)]
  have hpos : 0 < 1+Complex.normSq (gammaOf r) := by
    linarith [Complex.normSq_nonneg (gammaOf r)]
  calc
    _ ≤ (2*R)/((y/2)*(y/2)) :=
      paired_norm_bound (by linarith) (by linarith) hd he hc
    _ = 8*R/y^2 := by field_simp [show y ≠ 0 by linarith] <;> ring
    _ ≤ _ := by
      apply (div_le_div_iff₀ (by positivity : 0 < y^2) hpos).2
      nlinarith [mul_le_mul_of_nonneg_left hg (show 0 ≤ 8*R by positivity)]

theorem canonical_compact_weight {s r : ℂ} {R : ℝ}
    (hR : 0 ≤ R) (hs : ‖s‖ ≤ R)
    (hr : 0 ≤ r.re ∧ r.re ≤ 1)
    (ht : 2*R+2 ≤ |r.im|) :
    ‖canonicalKernel s r‖ ≤ 16*R/(1+Complex.normSq (gammaOf r)) := by
  rw [canonical_eq_paired]
  exact paired_compact_weight hR hs (by simpa using hR) hr ht

-- Same actual carrier, with a finite exceptional window. The donor
-- summability theorem is applied directly; no GRH or BMOR premise.
theorem primitive_canonical_summable {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1 < q) (hp : χ.IsPrimitive)
    (s : ℂ) :
    Summable (fun ρ : (LZeros (LSeam_of hq hp)).carrier =>
      (((LZeros (LSeam_of hq hp)).mult ρ : ℂ))*canonicalKernel s ρ) := by
  classical
  let Z := LZeros (LSeam_of hq hp)
  let R : ℝ := ‖s‖
  let B : ℝ := 2*R+2
  have hR : 0 ≤ R := norm_nonneg _
  have hB : 0 < B := by dsimp [B]; linarith
  have hweight := (primitive_weight_summable χ hq hp).mul_left (16*R)
  refine Summable.of_norm_bounded_eventually hweight ?_
  have hfin : (Z.window (-B) B).Finite := Z.finite_window _ _
  have hf : ((fun ρ : Z.carrier => (ρ : ℂ)) ⁻¹' (Z.window (-B) B)).Finite :=
    hfin.preimage Subtype.val_injective.injOn
  filter_upwards [hf.compl_mem_cofinite] with ρ hρ
  simp only [Set.mem_compl_iff, Set.mem_preimage, ZeroConfig.window,
    Set.mem_inter_iff, Set.mem_setOf_eq, not_and, not_le] at hρ
  have ht : B ≤ |(ρ:ℂ).im| := by
    by_contra h
    rw [not_le,abs_lt] at h
    exact absurd (hρ ρ.2 h.1) (not_lt.mpr h.2.le)
  have H := canonical_compact_weight hR (show ‖s‖ ≤ R from le_rfl)
    (Z.strip _ ρ.2) ht
  rw [norm_mul,Complex.norm_natCast]
  calc
    _ ≤ (Z.mult ρ : ℝ)*(16*R/(1+Complex.normSq (gammaOf ρ))) :=
      mul_le_mul_of_nonneg_left H (Nat.cast_nonneg _)
    _ = 16*R*((Z.mult ρ : ℝ)/(1+Complex.normSq (gammaOf ρ))) := by ring

-- Constant cancellation at two regular points after canonical sums are
-- admitted. The actual Hadamard identity is a separate source weld.
theorem primitive_paired_tsum {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1 < q) (hp : χ.IsPrimitive)
    (s w : ℂ) :
    (∑' ρ : (LZeros (LSeam_of hq hp)).carrier,
      ((LZeros (LSeam_of hq hp)).mult ρ : ℂ)*canonicalKernel s ρ) -
    (∑' ρ : (LZeros (LSeam_of hq hp)).carrier,
      ((LZeros (LSeam_of hq hp)).mult ρ : ℂ)*canonicalKernel w ρ) =
    ∑' ρ : (LZeros (LSeam_of hq hp)).carrier,
      ((LZeros (LSeam_of hq hp)).mult ρ : ℂ)*
        ((s-(ρ:ℂ))⁻¹-(w-(ρ:ℂ))⁻¹) := by
  rw [← (primitive_canonical_summable χ hq hp s).tsum_sub
    (primitive_canonical_summable χ hq hp w)]
  apply tsum_congr
  intro ρ
  rw [← mul_sub,canonical_difference]

end Dashi.GRHEPCanonicalKernelExact
