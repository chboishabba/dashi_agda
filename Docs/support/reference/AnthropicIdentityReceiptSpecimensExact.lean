/-!
Concrete zero/full identity-row receipts from the committed E8 and Leech
comparison. Uses original upstream predicates, pinned formal-math
487d55985d80f85f6b749248c513ec43eae38336. Not a new discovery procedure.
-/
import AnthropicNativeReceiptAssemblyWeldExact
import AnthropicE8ModuleFiltrationExact
import AnthropicLeechCyclotomicExact

namespace DASHI.AnthropicIdentityReceiptSpecimensExact
open Matrix QL QL.Euclid QL.ModuleLattices QL.P01
open DASHI.AnthropicNativeReceiptEndpointExact

def zeroReceipt (r : ℕ) : RowReceipt r where
  a := 0
  A := 0
  H := 0
  T := 1
  V := 1
  forward := by simp
  backward := by simp
  pivot := Fin.elim0
  mono := by intro i; exact Fin.elim0 i
  zero := fun i => Fin.elim0 i
  pos := fun i => Fin.elim0 i
  above := fun i => Fin.elim0 i

def fullReceipt (r : ℕ) : RowReceipt r where
  a := r
  A := 1
  H := 1
  T := 1
  V := 1
  forward := by simp
  backward := by simp
  pivot := id
  mono := fun _ _ h => h
  zero := by
    intro i j hj
    simp [Matrix.one_apply, ne_of_gt hj, ne_of_lt hj]
  pos := by intro i; simp [Matrix.one_apply]
  above := by
    intro i j hj
    simp [Matrix.one_apply, ne_of_lt hj, ne_of_gt hj]

def receipts (r : ℕ) : List (RowReceipt r) := [zeroReceipt r, fullReceipt r]

theorem full_span (r : ℕ) :
    listSpan ℤ (fullReceipt r).inputRows = ⊤ := by
  rw [RowReceipt.inputRows, listSpan_ofFn]
  apply Submodule.eq_top_iff'.2
  intro z
  apply (Submodule.mem_span_range_iff_exists_fun ℤ).2
  refine ⟨z, ?_⟩
  funext i
  simp [fullReceipt, Matrix.one_apply, Finset.sum_apply, smul_eq_mul]

theorem input_spans (r : ℕ) :
    ((receipts r).map RowReceipt.inputRows).map (listSpan ℤ) = [⊥, ⊤] := by
  change [listSpan ℤ (zeroReceipt r).inputRows,
    listSpan ℤ (fullReceipt r).inputRows] = [⊥, ⊤]
  rw [full_span]
  simp [RowReceipt.inputRows, zeroReceipt]

theorem written_of_two_stage (L : ModuleLattice)
    (h : filtrationOf L.G = [⊥, ⊤]) :
    IsWrittenFiltration L ((receipts L.r).map RowReceipt.outputRows) := by
  apply receipt_written L (receipts L.r)
  change L.HasFiltration _
  apply L.hasFiltration_iff.2
  rw [input_spans, h]

theorem e8_native_written :
    IsWrittenFiltration DASHI.AnthropicE8ModuleFiltrationExact.e8Module
      ((receipts 8).map RowReceipt.outputRows) :=
  written_of_two_stage _ DASHI.AnthropicE8ModuleFiltrationExact.e8_filtrationOf

theorem leech_native_written :
    IsWrittenFiltration DASHI.AnthropicLeechCyclotomicExact.leechModule2
      ((receipts 24).map RowReceipt.outputRows) :=
  written_of_two_stage _ DASHI.AnthropicLeechFiltrationExact.leech_filtrationOf

#print axioms e8_native_written
#print axioms leech_native_written
end DASHI.AnthropicIdentityReceiptSpecimensExact
