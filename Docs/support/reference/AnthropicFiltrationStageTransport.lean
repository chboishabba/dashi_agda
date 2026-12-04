/-!
Source-level adapter in the upstream Lake environment.
Anthropic PBC, formal-math, Apache-2.0, pinned revision
487d55985d80f85f6b749248c513ec43eae38336.
No reimplementation of their canonical-filtration theorem.
-/
import PaperDefs.P01.PartTwo

namespace QL.P01
open Crypto Matrix Real ModuleLattices

-- Two integral generating lists give the same actual Euclidean stage
-- when each supplied generator belongs to the opposite integral span.
theorem stage_eq_of_mutual_mem (L : ModuleLattice)
    (A B : List (Fin L.r → ℤ))
    (ab : ∀ x ∈ A, latticePoint L.b x ∈ sublattice L.b B)
    (ba : ∀ x ∈ B, latticePoint L.b x ∈ sublattice L.b A) :
    sublattice L.b A = sublattice L.b B := by
  apply le_antisymm
  · unfold sublattice
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    exact ab x hx
  · unfold sublattice
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    exact ba x hx

-- Literal original IsFiltrationOf predicate, no substitute.
theorem filtration_transport_stages (L : ModuleLattice)
    (Y Z : List (List (Fin L.r → ℤ)))
    (same : Y.map (sublattice L.b) = Z.map (sublattice L.b)) :
    IsFiltrationOf L Y ↔ IsFiltrationOf L Z := by
  unfold IsFiltrationOf
  rw [same]

theorem written_filtration_transport (L : ModuleLattice)
    (Y Z : List (List (Fin L.r → ℤ)))
    (hy : IsFiltrationOf L Y)
    (same : Y.map (sublattice L.b) = Z.map (sublattice L.b))
    (hnf : ∀ W ∈ Z, IsHNF (.of W.get)) :
    IsWrittenFiltration L Z :=
  ⟨hnf, (filtration_transport_stages L Y Z same).mp hy⟩

#print axioms stage_eq_of_mutual_mem
#print axioms written_filtration_transport
end QL.P01
