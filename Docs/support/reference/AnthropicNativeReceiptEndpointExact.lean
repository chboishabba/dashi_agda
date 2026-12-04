/-!
Same-input certificate transport for the public structured filtration.
Anthropic formal-math (Apache-2.0) pinned
487d55985d80f85f6b749248c513ec43eae38336.
No solver claim; exact row certificates are sufficient for the
original output predicate once the canonical stage list is certified.
-/
import AnthropicStructuredFiltrationAssemblyExact
import AnthropicLeechCyclotomicExact
import AnthropicLatticeBaseline
namespace DASHI.AnthropicNativeReceiptEndpointExact
open Matrix QL QL.Euclid QL.ModuleLattices QL.P01
open DASHI.AnthropicStructuredFiltrationAssemblyExact

-- All rows are in the ORIGINAL input coordinates.
structure RowReceipt (r : ℕ) where
  a : ℕ
  A H : Matrix (Fin a) (Fin r) ℤ
  T V : Matrix (Fin a) (Fin a) ℤ
  forward : T * A = H
  backward : V * H = A
  pivot : Fin a → Fin r
  mono : StrictMono pivot
  zero : ∀ i j, j < pivot i → H i j = 0
  pos : ∀ i, 0 < H i (pivot i)
  above : ∀ i j, j < i → 0 ≤ H j (pivot i) ∧ H j (pivot i) < H i (pivot i)

def RowReceipt.inputRows {r} (c : RowReceipt r) : List (Fin r → ℤ) :=
  List.ofFn c.A

def RowReceipt.outputRows {r} (c : RowReceipt r) : List (Fin r → ℤ) :=
  List.ofFn c.H

theorem row_span_list {r a : ℕ} (M : Matrix (Fin a) (Fin r) ℤ) :
    listSpan ℤ (List.ofFn M) = rowSpan M := by
  rw [listSpan_ofFn]
  rfl

theorem row_hnf {r} (c : RowReceipt r) : IsHNF (.of c.outputRows.get) := by
  have h := native_pivots_HNF c.H c.pivot c.mono c.zero c.pos c.above
  unfold RowReceipt.outputRows
  convert h
  exacts [List.length_ofFn, (Fin.heq_fun_iff List.length_ofFn).2 fun i => List.get_ofFn ..]

theorem row_same (L : ModuleLattice) (c : RowReceipt L.r) :
    sublattice L.b c.inputRows = sublattice L.b c.outputRows := by
  rw [sublattice_eq, sublattice_eq, RowReceipt.inputRows, RowReceipt.outputRows,
    row_span_list, row_span_list]
  exact DASHI.AnthropicIntegralPrefixExact.rowSpan_transport L.b c.A c.H c.T c.V
    c.forward c.backward

theorem receipt_written (L : ModuleLattice) (rows : List (RowReceipt L.r))
    (h : IsFiltrationOf L (rows.map RowReceipt.inputRows)) :
    IsWrittenFiltration L (rows.map RowReceipt.outputRows) := by
  apply written_from_stages L (rows.map RowReceipt.inputRows)
  · exact h
  · simp only [List.map_map]
    apply List.map_congr_left
    intro c _
    exact row_same L c
  · intro W hW
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hW
    exact row_hnf c

-- Existing literal upstream predicates give uniqueness of stages,
-- independent of the algorithm that produced their certificates.
theorem same_canonical_stages (L : ModuleLattice)
    (Y Z : List (List (Fin L.r → ℤ)))
    (hy : IsWrittenFiltration L Y) (hz : IsWrittenFiltration L Z) :
    Y.map (sublattice L.b) = Z.map (sublattice L.b) := by
  have hy' : L.HasFiltration Y := hy.2
  have hz' : L.HasFiltration Z := hz.2
  have eq := (L.hasFiltration_iff.1 hy').trans (L.hasFiltration_iff.1 hz').symm
  simpa only [List.map_map, sublattice_eq] using congrArg (List.map (latOf L.b)) eq

#print axioms receipt_written
#print axioms same_canonical_stages
end DASHI.AnthropicNativeReceiptEndpointExact
