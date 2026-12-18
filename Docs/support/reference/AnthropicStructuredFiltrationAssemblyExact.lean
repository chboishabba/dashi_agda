/-!
Assemble the admitted orthogonal scaled-unimodular filtration, using
original upstream definitions. Supplied basis and group certificates,
not arbitrary lattice discovery. Anthropic formal-math pinned
487d55985d80f85f6b749248c513ec43eae38336.
-/
import AnthropicIntegralPrefixExact
import AnthropicFiltrationStageTransport
import QL.LinAlg.Span.Comb
import QL.LinAlg.Hermite.Ring

namespace DASHI.AnthropicStructuredFiltrationAssemblyExact
open Matrix QL QL.Euclid QL.ModuleLattices QL.P01
open DASHI.AnthropicIntegralPrefixExact
open DASHI.AnthropicScaledUnimodularFiltrationExact
open scoped BigOperators

section
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {r : ℕ} {b : Fin r → F}

-- Native columns U correspond to rows of U transpose.
theorem changed_basis_independent (hb : LinearIndependent ℝ b)
    (U V : Matrix (Fin r) (Fin r) ℤ) (huv : U * V = 1) :
    LinearIndependent ℝ (fun i => latticePoint b (Uᵀ i)) := by
  have e : (Vᵀ.map (Int.castRingHom ℝ)) * (Uᵀ.map (Int.castRingHom ℝ)) = 1 := by
    rw [← Matrix.map_mul, ← Matrix.transpose_mul, huv, Matrix.transpose_one]
    simp
  have hd : IsUnit (Uᵀ.map (Int.castRingHom ℝ)).det := by
    have h := congrArg Matrix.det e
    rw [Matrix.det_mul, Matrix.det_one] at h
    exact isUnit_of_mul_eq_one _ (mul_comm _ _ ▸ h)
  have hi := Matrix.linearIndependent_comb_of_isUnit (U := Uᵀ.map (Int.castRingHom ℝ)) hd hb
  rw [Matrix.map_intCast_comb] at hi
  exact hi

theorem stage_as_span (b : Fin r → F) (I : Set (Fin r)) :
    stage b I = Submodule.span ℤ (b '' I) := by
  classical
  apply le_antisymm
  · rintro _ ⟨z,hz,rfl⟩
    rw [latticePoint_apply]
    apply Submodule.sum_mem
    intro i _
    by_cases hi : i ∈ I
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,hi,rfl⟩)
    · rw [show z i = 0 from hz i hi, zero_smul]
      exact Submodule.zero_mem _
  · apply Submodule.span_le.2
    rintro _ ⟨i,hi,rfl⟩
    refine ⟨Pi.single i 1, ?_, ?_⟩
    · intro j hj
      have hji : j ≠ i := fun e => hj (e.symm ▸ hi)
      simp [Pi.single_apply, hji, Ne.symm hji]
    · simp [latticePoint_apply, Pi.single_apply]

theorem stage_union (b : Fin r → F) (I J : Set (Fin r)) :
    stage b (I ∪ J) = stage b I ⊔ stage b J := by
  rw [stage_as_span, stage_as_span, stage_as_span, Set.image_union, Submodule.span_union]

theorem stage_empty (b : Fin r → F) : stage b ∅ = ⊥ := by
  simp [stage_as_span]

theorem stage_full (b : Fin r → F) : stage b Set.univ = latOf b ⊤ := by
  rw [stage_as_span, Set.image_univ, latOf_top]

theorem stage_strict {G : Matrix (Fin r) (Fin r) ℚ}
    (hb : IsGram G b) {I J : Set (Fin r)} (h : I ⊂ J) :
    stage b I < stage b J := by
  classical
  apply lt_of_le_of_ne
  · apply latOf_mono
    intro z hz j hj
    exact hz j (fun hi => hj (h.le hi))
  · intro eq
    have he := hb.latOf_injective eq
    obtain ⟨i,hiJ,hiI⟩ := Set.exists_of_ssubset h
    have hj : Pi.single i (1 : ℤ) ∈ supportGroup J := by
      intro j hj
      have hji : j ≠ i := fun e => hj (e.symm ▸ hiJ)
      simp [Pi.single_apply, hji, Ne.symm hji]
    rw [← he] at hj
    have hz := hj i hiI
    simpa using hz

-- Cross-block zeros in the actual Gram imply orthogonal subspaces,
-- even when the entries within a block are not diagonal.
theorem stage_orthogonal (b : Fin r → F) (I J : Set (Fin r))
    (cross : ∀ i ∈ I, ∀ j ∈ J, inner ℝ (b i) (b j) = 0) :
    ∀ x ∈ stage b J, x ∈ (linearSpan (stage b I))ᗮ := by
  rw [stage_as_span b J, stage_as_span b I, linearSpan, Submodule.span_span_of_tower]
  apply Submodule.span_le.2
  rintro _ ⟨j,hj,rfl⟩
  rw [Submodule.mem_orthogonal_span]
  exact Set.forall_mem_image.2 fun i hi => cross i hi j hj

-- From supplied increasing sets of coordinates and the actual group
-- Gram witnesses. The group hypothesis is exactly scaled_block, not a
-- new assumed canonical filtration.
theorem canonical_support_chain {G : Matrix (Fin r) (Fin r) ℚ}
    (hb : IsGram G b) (I : ℕ → Set (Fin r)) (s : ℕ)
    (zero : I 0 = ∅) (last : I s = Set.univ)
    (grow : ∀ i < s, I i ⊂ I (i+1))
    (cross : ∀ i < s, ∀ a ∈ I i, ∀ j ∈ I (i+1) \ I i,
      inner ℝ (b a) (b j) = 0)
    (weight : ℕ → ℚ)
    (group : ∀ i < s, Semistable (stage b (I (i+1) \ I i)) ∧
      normalizedDet (stage b (I (i+1) \ I i)) = Real.sqrt (weight i))
    (rise : ∀ i, i+1 < s → Real.sqrt (weight i) < Real.sqrt (weight (i+1))) :
    IsCanonical (latOf b ⊤) (fun i => stage b (I i)) s := by
  apply canonical_from_groups (hb.isLat ⊤)
      (N := fun i => stage b (I (i+1) \ I i))
  · exact ⟨by rw [zero, stage_empty], by rw [last, stage_full],
      fun i _ => stage_saturated b hb.linearIndependent (I i),
      fun i hi => stage_strict hb (grow i hi)⟩
  · intro i hi
    rw [← stage_union]
    congr 1
    exact (Set.union_diff_cancel (grow i hi).le).symm
  · intro i hi
    exact stage_orthogonal b _ _ (cross i hi)
  · intro i hi
    exact (group i hi).1
  · intro i hi
    rw [(group i (by omega)).2, (group (i+1) hi).2]
    exact rise i hi

end

-- Exactly the four pivot checks of the existing JS HNF verifier.
theorem native_pivots_HNF {a r : ℕ} (H : Matrix (Fin a) (Fin r) ℤ)
    (pivot : Fin a → Fin r)
    (mono : StrictMono pivot)
    (zero : ∀ i j, j < pivot i → H i j = 0)
    (pos : ∀ i, 0 < H i (pivot i))
    (above : ∀ i j, j < i → 0 ≤ H j (pivot i) ∧ H j (pivot i) < H i (pivot i)) :
    IsHNF H :=
  (show IsHNFWith H pivot from ⟨mono,zero,pos,above⟩).isHNF

-- Output endpoint: actual stage equality and HNF, not only slope/rank.
theorem written_from_stages (L : ModuleLattice)
    (Y Z : List (List (Fin L.r → ℤ)))
    (canonical : IsFiltrationOf L Y)
    (same : Y.map (sublattice L.b) = Z.map (sublattice L.b))
    (hnf : ∀ W ∈ Z, IsHNF (.of W.get)) :
    IsWrittenFiltration L Z :=
  written_filtration_transport L Y Z canonical same hnf

#print axioms changed_basis_independent
#print axioms canonical_support_chain
#print axioms native_pivots_HNF
#print axioms written_from_stages
end DASHI.AnthropicStructuredFiltrationAssemblyExact
