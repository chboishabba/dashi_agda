/-!
Scaled integral-unimodular block filtration on supplied lattice data.
Uses Anthropic formal-math/lattices (Apache-2.0), pinned
487d55985d80f85f6b749248c513ec43eae38336. Classical Gram determinant,
orthogonal quotient and semistability arguments; reuse actual predicates.
No claim of a general block discovery algorithm.
-/
import AnthropicE8ModuleFiltrationExact
import QL.Lattice.Euclid.Sub.Quot
import QL.Lattice.Filtration.Canonical

namespace DASHI.AnthropicScaledUnimodularFiltrationExact
open Matrix QL QL.Euclid QL.ModuleLattices QL.P01
open scoped BigOperators

section
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {r : ℕ}
  {b : Fin r → F}

-- Exact integer HNF Gram factor at any rank (including the empty basis).
theorem scaled_gram_det (w : ℚ) (G : Matrix (Fin r) (Fin r) ℤ)
    (W : Submodule ℤ (Fin r → ℤ)) :
    (gramOf (w • G.map (Int.castRingHom ℚ)) W).det =
      w ^ Module.finrank ℤ W *
      ((hnfOf W * G * (hnfOf W)ᵀ).det : ℤ) := by
  have h : gramOf (w • G.map (Int.castRingHom ℚ)) W =
      w • (hnfOf W * G * (hnfOf W)ᵀ).map (Int.castRingHom ℚ) := by
    rw [gramOf, rowsGram_eq]
    simp [Matrix.map_mul, Matrix.transpose_map, Matrix.mul_smul, Matrix.smul_mul]
  rw [h, Matrix.det_smul, Fintype.card_fin, ← Int.cast_det]

theorem scaled_covol (w : ℚ) (G : Matrix (Fin r) (Fin r) ℤ)
    (hb : IsGram (w • G.map (Int.castRingHom ℚ)) b)
    (W : Submodule ℤ (Fin r → ℤ)) :
    covolume (latOf b W) ^ 2 =
      (w : ℝ) ^ Module.finrank ℤ W *
      ((hnfOf W * G * (hnfOf W)ᵀ).det : ℤ) := by
  rw [hb.covol_sq, scaled_gram_det]
  push_cast
  rfl

theorem scaled_covol_lower (w : ℚ) (hw : 0 < w) (G : Matrix (Fin r) (Fin r) ℤ)
    (hb : IsGram (w • G.map (Int.castRingHom ℚ)) b)
    (W : Submodule ℤ (Fin r → ℤ)) :
    (w : ℝ) ^ latticeRank (latOf b W) ≤ covolume (latOf b W) ^ 2 := by
  have hp := pow_pos (hb.isLat W).covol_pos 2
  rw [scaled_covol w G hb W] at hp
  have hwR : 0 < (w : ℝ) := by exact_mod_cast hw
  have hf : 0 < (w : ℝ) ^ Module.finrank ℤ W := pow_pos hwR _
  have hi : 0 < (hnfOf W * G * (hnfOf W)ᵀ).det := by
    by_contra! hn
    have hnR : ((hnfOf W * G * (hnfOf W)ᵀ).det : ℝ) ≤ 0 := by exact_mod_cast hn
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hf.le hnR)) hp
  have hone : (1 : ℝ) ≤ ((hnfOf W * G * (hnfOf W)ᵀ).det : ℤ) := by
    exact_mod_cast (show 1 ≤ (hnfOf W * G * (hnfOf W)ᵀ).det by omega)
  rw [hb.rk_latOf, scaled_covol w G hb W]
  exact le_mul_of_one_le_right hf.le hone

theorem full_scaled_covol (w : ℚ) (G : Matrix (Fin r) (Fin r) ℤ)
    (hg : G.det = 1) (hb : IsGram (w • G.map (Int.castRingHom ℚ)) b) :
    covolume (latOf b ⊤) ^ 2 = (w : ℝ) ^ latticeRank (latOf b ⊤) := by
  rw [hb.covol_top_sq, Matrix.det_smul, Fintype.card_fin, ← Int.cast_det, hg,
    Int.cast_one, mul_one, hb.rk_latOf]
  simp

-- A positive scaled integral unimodular block has nd=sqrt(w)
-- and is semistable, with the same actual ambient lattice.
theorem scaled_block (w : ℚ) (hw : 0 < w) (G : Matrix (Fin r) (Fin r) ℤ)
    (hg : G.det = 1) (hb : IsGram (w • G.map (Int.castRingHom ℚ)) b)
    (hne : latOf b ⊤ ≠ ⊥) :
    Semistable (latOf b ⊤) ∧ normalizedDet (latOf b ⊤) = Real.sqrt w := by
  have hwR : 0 < (w : ℝ) := by exact_mod_cast hw
  have hs : 0 < Real.sqrt (w : ℝ) := Real.sqrt_pos.2 hwR
  have sq : Real.sqrt (w : ℝ) ^ 2 = w := Real.sq_sqrt hwR.le
  have hL := hb.isLat ⊤
  have cmp := hL.nd_le_iff_pow hne hs (a := 1) le_rfl
  have he : normalizedDet (latOf b ⊤) = Real.sqrt w := by
    apply le_antisymm
    · apply cmp.1.2
      simpa [sq] using (full_scaled_covol w G hg hb).le
    · apply cmp.2.2
      simpa [sq] using (full_scaled_covol w G hg hb).ge
  refine ⟨(hL.semistable_iff_forall hne).2 ?_, he⟩
  intro W leW neW
  let U := W.comap (latticePoint b)
  have hu : latOf b U = W := by
    change (W.comap (latticePoint b)).map (latticePoint b) = W
    apply Submodule.map_comap_eq_self
    rw [← Submodule.map_top, ← latOf]
    exact leW
  rw [he]
  apply ((hL.mono leW).nd_le_iff_pow neW hs (a := 1) le_rfl).2.2
  rw [← hu]
  simpa [sq] using scaled_covol_lower w hw G hb U

end

section
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

-- The actual orthogonal-projection quotient deletes the prefix and
-- fixes its orthogonal next summand, with no approximation.
theorem orthogonal_quotient (M N : Submodule ℤ F)
    (orth : ∀ x ∈ N, x ∈ (linearSpan M)ᗮ) :
    quotientLattice M (M ⊔ N) = N := by
  rw [along_sup_left]
  ext y
  rw [mem_along]
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [projAlong_of_orth (orth x hx)]
    exact hx
  · intro hy
    exact ⟨y,hy,projAlong_of_orth (orth y hy)⟩

-- Reverse from the literal stable chain and its written output. The
-- saturation certificate is still supplied; it must be derived from the
-- native unimodular coordinate partition in the concrete adapter.
theorem stable_from_orthogonal_groups
    {L : Submodule ℤ F} {Y N : ℕ → Submodule ℤ F} {s : ℕ}
    (sat : IsSaturatedChain L Y s)
    (join : ∀ i < s, Y (i+1) = Y i ⊔ N i)
    (orth : ∀ i < s, ∀ x ∈ N i, x ∈ (linearSpan (Y i))ᗮ)
    (stable : ∀ i < s, Semistable (N i))
    (rise : ∀ i, i+1 < s → normalizedDet (N i) < normalizedDet (N (i+1))) :
    IsStableChain L Y s := by
  have q : ∀ i < s, quotientLattice (Y i) (Y (i+1)) = N i := by
    intro i hi
    rw [join i hi, orthogonal_quotient _ _ (orth i hi)]
  exact { toIsSaturatedChain := sat
          semistable := fun i hi => (q i hi).symm ▸ stable i hi
          rises := fun i hi => by rw [q i (by omega), q (i+1) hi]; exact rise i hi }

theorem canonical_from_groups {L : Submodule ℤ F} {Y N : ℕ → Submodule ℤ F} {s : ℕ}
    (hL : IsDiscreteLattice L)
    (sat : IsSaturatedChain L Y s)
    (join : ∀ i < s, Y (i+1) = Y i ⊔ N i)
    (orth : ∀ i < s, ∀ x ∈ N i, x ∈ (linearSpan (Y i))ᗮ)
    (stable : ∀ i < s, Semistable (N i))
    (rise : ∀ i, i+1 < s → normalizedDet (N i) < normalizedDet (N (i+1))) :
    IsCanonical L Y s :=
  (isCanonical_iff_isStableChain hL).2
    (stable_from_orthogonal_groups sat join orth stable rise)

end
#print axioms scaled_block
#print axioms canonical_from_groups
end DASHI.AnthropicScaledUnimodularFiltrationExact
