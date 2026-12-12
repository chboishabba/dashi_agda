/-!
Literal upstream module-lattice realization of the existing classical
binary Golay Leech chart. Anthropic formal-math/lattices (Apache-2.0)
pinned 487d55985d80f85f6b749248c513ec43eae38336.
The degree-one action is minus identity; no higher cyclotomic claim.
Reuse scaled integral-unimodular semistability at weight one.
-/
import LeechGolayFullChartExact
import AnthropicScaledUnimodularFiltrationExact
import QL.LinAlg.Euclid.Norm

namespace DASHI.AnthropicLeechFiltrationExact
open Matrix QL QL.Euclid QL.ModuleLattices QL.P01
open DASHI.LeechGolayFullChartExact
open scoped BigOperators

abbrev Ambient := EuclideanSpace ℝ (Fin 24)

noncomputable def physicalBasis (j : Fin 24) : Ambient :=
  WithLp.toLp 2 (fun i => (basis8 i j : ℝ) / Real.sqrt 8)

def gramQ : Matrix (Fin 24) (Fin 24) ℚ :=
  gramMatrix.map (Int.castRingHom ℚ)

theorem sqrt_pos : 0 < Real.sqrt (8 : ℝ) := Real.sqrt_pos.2 (by norm_num)

theorem physical_gram_eq :
    Matrix.gram ℝ physicalBasis = gramQ.map (fun x => (x : ℝ)) := by
  ext i j
  rw [Matrix.gram_apply, inner_eq_dot]
  change (∑ k : Fin 24, (basis8 k i : ℝ) / Real.sqrt 8 *
      ((basis8 k j : ℝ) / Real.sqrt 8)) = (gramMatrix i j : ℝ)
  calc
    _ = (∑ k : Fin 24, (basis8 k i : ℝ) * (basis8 k j : ℝ)) / 8 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k _
      rw [div_mul_div_comm, ← pow_two, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)]
    _ = _ := by
      have h := congrFun (congrFun physical_gram i) j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
        zsmul_eq_mul] at h
      have hR : (∑ k : Fin 24, (basis8 k i : ℝ) * (basis8 k j : ℝ)) =
          8 * (gramMatrix i j : ℝ) := by exact_mod_cast h
      rw [hR]
      ring

-- Independence by the explicit inverse, not by enumerating permutations.
theorem physical_independent : LinearIndependent ℝ physicalBasis := by
  apply Fintype.linearIndependent_iff.2
  intro c hc i
  let B := basis8.map (Int.castRingHom ℝ)
  let N := inverseNumerator.map (Int.castRingHom ℝ)
  have hB : B *ᵥ c = 0 := by
    funext j
    have hj := congrArg (fun v : Ambient => v.ofLp j) hc
    have hsum : (∑ k : Fin 24, c k * ((basis8 j k : ℝ) / Real.sqrt 8)) = 0 := by
      simpa [physicalBasis, Finset.sum_apply, smul_eq_mul] using hj
    simp only [mul_div_assoc, ← Finset.sum_div] at hsum
    have hz : (∑ k : Fin 24, c k * (basis8 j k : ℝ)) = 0 := by
      exact (div_eq_zero_iff.mp hsum).resolve_right sqrt_pos.ne'
    simpa [B, Matrix.mulVec, dotProduct, mul_comm] using hz
  have hNB : N * B = 8 • (1 : Matrix (Fin 24) (Fin 24) ℝ) := by
    have h := congrArg (fun M : Matrix (Fin 24) (Fin 24) ℤ =>
      M.map (Int.castRingHom ℝ)) inverse_left
    simpa [N, B, Matrix.map_mul] using h
  have hv : (8 : ℝ) • c = 0 := by
    calc
      _ = (N * B) *ᵥ c := by rw [hNB]; simp
      _ = N *ᵥ (B *ᵥ c) := by rw [mulVec_mulVec]
      _ = 0 := by rw [hB]; simp
  have hi := congrFun hv i
  change (8 : ℝ) * c i = 0 at hi
  linarith

theorem physical_isGram : IsGram gramQ physicalBasis :=
  ⟨physical_gram_eq, physical_independent⟩

-- The integer inverse shows determinant ±1. Positivity is obtained
-- from the actual real Gram realization, hence the sign is +1.
theorem gram_det : gramMatrix.det = 1 := by
  have hprod : gramMatrix.det * inverseGram.det = 1 := by
    simpa only [Matrix.det_mul, Matrix.det_one] using
      congrArg Matrix.det gram_inverse
  have hcast : (gramQ.det : ℝ) = (gramMatrix.det : ℝ) := by
    unfold gramQ
    rw [← Int.cast_det]
    norm_cast
  have hp := pow_pos (physical_isGram.isLat ⊤).covol_pos 2
  rw [physical_isGram.covol_top_sq, hcast] at hp
  have hpZ : 0 < gramMatrix.det := by exact_mod_cast hp
  have hi : 0 < inverseGram.det := by
    by_contra! hn
    have h := mul_nonpos_of_nonneg_of_nonpos hpZ.le hn
    omega
  have hle := mul_le_mul_of_nonneg_left
    (show (1 : ℤ) ≤ inverseGram.det by omega) hpZ.le
  omega

noncomputable def leechModule : ModuleLattice where
  n := 1
  k := 24
  r := 24
  b := physicalBasis
  G := gramQ
  Z := -1
  pow_two := ⟨0, by decide⟩
  one_le := by decide
  rank := by decide
  isGram := physical_isGram
  integral := by
    intro i j
    refine ⟨-(1 : Matrix (Fin 24) (Fin 24) ℤ) i j, ?_⟩
    simp [Matrix.one_apply]
  isometry := by simp
  root := by simp

theorem same_data : leechModule.data = (gramQ, -1) := rfl

theorem leech_semistable : Semistable (latOf physicalBasis ⊤) := by
  have hg : IsGram ((1 : ℚ) • gramMatrix.map (Int.castRingHom ℚ))
      physicalBasis := by simpa [gramQ] using physical_isGram
  have hn : latOf physicalBasis ⊤ ≠ ⊥ := by
    rw [physical_isGram.latOf_eq_bot_iff]
    exact top_ne_bot
  exact (DASHI.AnthropicScaledUnimodularFiltrationExact.scaled_block
    1 (by norm_num) gramMatrix gram_det hg hn).1

theorem leech_filtrationOf : filtrationOf gramQ = [⊥, ⊤] :=
  physical_isGram.semistable_iff.2 leech_semistable

noncomputable def writtenChain : List (List (Fin 24 → ℤ)) :=
  ([⊥, ⊤] : List (Submodule ℤ (Fin 24 → ℤ))).map basisRows

theorem writtenChain_exact : IsWrittenFiltration leechModule writtenChain := by
  constructor
  · intro W hW
    obtain ⟨U, _, rfl⟩ := List.mem_map.mp hW
    exact isHNF_basisRows U
  · change leechModule.HasFiltration writtenChain
    apply leechModule.hasFiltration_iff.2
    change writtenChain.map (listSpan ℤ) = filtrationOf gramQ
    unfold writtenChain
    rw [map_listSpan_basisRows, leech_filtrationOf]

-- Same integer coefficients give the same physical lattice point;
-- ties the real realization to the standard-chart owner.
theorem physical_point (c : Z24) (i : Fin 24) :
    (latticePoint physicalBasis c).ofLp i = (write c i : ℝ) / Real.sqrt 8 := by
  simp [latticePoint_apply, physicalBasis, write, Matrix.mulVec, dotProduct,
    Finset.sum_div, mul_div_assoc, mul_comm, Int.cast_sum]

#print axioms physical_gram_eq
#print axioms physical_independent
#print axioms gram_det
#print axioms leechModule
#print axioms physical_point
#print axioms writtenChain_exact
end DASHI.AnthropicLeechFiltrationExact
