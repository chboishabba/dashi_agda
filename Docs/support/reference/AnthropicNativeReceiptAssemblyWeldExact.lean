/-!
Bind the existing finite group rows and stage list to the original
canonical-filtration predicate. All input data are supplied.
Anthropic formal-math pinned 487d55985d80f85f6b749248c513ec43eae38336.
-/
import AnthropicNativeReceiptEndpointExact

namespace DASHI.AnthropicNativeReceiptAssemblyWeldExact

open Matrix QL QL.Euclid QL.ModuleLattices QL.P01
open DASHI.AnthropicScaledUnimodularFiltrationExact
open DASHI.AnthropicNativeReceiptEndpointExact

section
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {r : ℕ} {b : Fin r → F}
  {G : Matrix (Fin r) (Fin r) ℚ}

-- The actual row Gram is the group's scaled integral Gram. No new
-- semistability hypothesis is needed once these data are certified.
theorem scaled_group_from_rows (hb : IsGram G b)
    {g : ℕ} (B : Matrix (Fin g) (Fin r) ℤ)
    (ind : LinearIndependent ℤ B.row)
    (w : ℚ) (hw : 0 < w)
    (Q : Matrix (Fin g) (Fin g) ℤ) (detOne : Q.det = 1)
    (exactGram : rowsGram G B = w • Q.map (Int.castRingHom ℚ))
    (hne : latOf b (rowSpan B) ≠ ⊥) :
    Semistable (latOf b (rowSpan B)) ∧
      normalizedDet (latOf b (rowSpan B)) = Real.sqrt w := by
  have hgb : IsGram (w • Q.map (Int.castRingHom ℚ))
      (fun i => latticePoint b (B i)) := exactGram ▸ hb.rows ind
  have he : latOf (fun i => latticePoint b (B i)) ⊤ = latOf b (rowSpan B) := by
    rw [latOf_top, latOf_rowSpan]
  rw [← he]
  exact scaled_block w hw Q detOne hgb (by rw [he]; exact hne)

-- The two inverse matrices give a genuine transformed IsGram witness,
-- using the literal upstream rows theorem.
theorem transformed_gram (hb : IsGram G b)
    (U V : Matrix (Fin r) (Fin r) ℤ) (vu : V * U = 1) :
    IsGram (rowsGram G Uᵀ) (fun i => latticePoint b (Uᵀ i)) := by
  have e : Uᵀ * Vᵀ = 1 := by
    rw [← Matrix.transpose_mul, vu, Matrix.transpose_one]
  have hd : IsUnit Uᵀ.det := isUnit_det_of_right_inverse e
  exact hb.rows (linearIndependent_rows_of_isUnit ((isUnit_iff_isUnit_det Uᵀ).2 hd))

-- Bound all getD indices used in the definition of IsCanonicalList.
theorem canonical_list_from_chain (L : Submodule ℤ F)
    (Y : ℕ → Submodule ℤ F) (s : ℕ) (h : IsCanonical L Y s)
    (Z : List (Submodule ℤ F)) (len : Z.length = s + 1)
    (same : ∀ i ≤ s, Z.getD i L = Y i) :
    IsCanonicalList L Z := by
  refine ⟨?_, ?_⟩
  · intro hz
    simp [hz] at len
  · have hl : Z.length - 1 = s := by omega
    rw [hl]
    refine { toIsSaturatedChain := ⟨?_, ?_, ?_, ?_⟩
             destabilizing := ?_ }
    · rw [same 0 (by omega), h.zero]
    · rw [same s le_rfl, h.last]
    · intro i hi
      rw [same i hi]
      exact h.isSat i hi
    · intro i hi
      rw [same i (by omega), same (i+1) (by omega)]
      exact h.lt i hi
    · intro i hi
      rw [same i (by omega), same (i+1) (by omega)]
      exact h.destabilizing i hi

end

theorem receipt_written_from_chain (L : ModuleLattice)
    (rows : List (RowReceipt L.r))
    (Y : ℕ → Submodule ℤ (EuclideanSpace ℝ (Fin L.r)))
    (s : ℕ) (h : IsCanonical (spannedLattice L.b) Y s)
    (len : rows.length = s + 1)
    (same : ∀ i ≤ s,
      ((rows.map RowReceipt.inputRows).map (sublattice L.b)).getD i
        (spannedLattice L.b) = Y i) :
    IsWrittenFiltration L (rows.map RowReceipt.outputRows) := by
  apply receipt_written L rows
  exact canonical_list_from_chain _ Y s h _ (by simpa using len) same

#print axioms scaled_group_from_rows
#print axioms transformed_gram
#print axioms receipt_written_from_chain
end DASHI.AnthropicNativeReceiptAssemblyWeldExact
