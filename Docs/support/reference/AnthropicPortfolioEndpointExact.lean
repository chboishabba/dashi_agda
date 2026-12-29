/-!
One canonical endpoint for the existing geometric admission routes.
Anthropic formal-math/lattices, Apache-2.0, pinned
487d55985d80f85f6b749248c513ec43eae38336 owns the original predicates,
named verifier, and certificate existence theorem.

The route-specific canonical input-stage proof is required. Existence of
an original accepted certificate is not a serializer or a producer of its
bits, and the native JS receipt is not that certificate. Uncompiled.
-/
import AnthropicNativeReceiptEndpointExact
import AnthropicCollectiveSemistabilityExact
import QL.Named.Papers01Filtration

namespace DASHI.AnthropicPortfolioEndpointExact

open QL QL.Euclid QL.P01 QL.ModuleLattices
open DASHI.AnthropicNativeReceiptEndpointExact

/-- Two independently justified route receipts agree on actual Euclidean
canonical stages. No assumption that their coordinate searches agree. -/
theorem route_agreement (L : ModuleLattice)
    (a b : List (RowReceipt L.r))
    (ha : IsFiltrationOf L (a.map RowReceipt.inputRows))
    (hb : IsFiltrationOf L (b.map RowReceipt.inputRows)) :
    (a.map RowReceipt.outputRows).map (sublattice L.b) =
      (b.map RowReceipt.outputRows).map (sublattice L.b) :=
  same_canonical_stages L _ _ (receipt_written L a ha) (receipt_written L b hb)

/-- Use the exact upstream named theorem's certificate-existence field.
The type is inferred from the original declaration, not a substitute
certificate predicate. This theorem supplies no executable bit string. -/
theorem named_original_certificate_exists (L : ModuleLattice)
    (rows : List (RowReceipt L.r))
    (h : IsFiltrationOf L (rows.map RowReceipt.inputRows)) :=
  ModuleLattices.theoremA_named.verifier.certificate
    L (rows.map RowReceipt.outputRows) (receipt_written L rows h).2

/-- Minimal public Theorem A interface, with the very same verifier in
soundness and in the existence of accepted strings for all route receipts. -/
theorem original_certificate_boundary :
    ∃ verify C, IsSoundVerifier verify C ∧
      ∀ (L : ModuleLattice) (rows : List (RowReceipt L.r)),
        IsFiltrationOf L (rows.map RowReceipt.inputRows) →
          ∃ string, IsCertificateFor verify C L
            (rows.map RowReceipt.outputRows) string := by
  obtain ⟨find, verify, C, h, cert⟩ := QL.P01.corollary_24_8
  exact ⟨verify, C, h.1, fun L rows hrows =>
    cert L _ (receipt_written L rows hrows).2⟩

section Span
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Lattice-image invariance descends to its actual real linear span. -/
theorem invariant_linear_span (W : Submodule ℤ F) (f : F →ₗ[ℝ] F)
    (h : linearImage f W = W) :
    linearSpan W ≤ (linearSpan W).comap f := by
  apply Submodule.span_le.mpr
  intro x hx
  change f x ∈ linearSpan W
  apply Submodule.subset_span
  have hm : f x ∈ linearImage f W := ⟨x, hx, rfl⟩
  rwa [h] at hm

/-- Saturation turns equality of real spans back into equality of
the original integral sublattices. -/
theorem saturated_eq_of_span_eq {W X : Submodule ℤ F}
    (sat : IsSaturated W X) (e : linearSpan W = linearSpan X) :
    W = X := by
  apply le_antisymm sat.le
  intro x hx
  apply sat.mem x hx
  rw [e]
  exact Submodule.subset_span hx

end Span

#print axioms route_agreement
#print axioms named_original_certificate_exists
#print axioms original_certificate_boundary
#print axioms invariant_linear_span
#print axioms saturated_eq_of_span_eq
end DASHI.AnthropicPortfolioEndpointExact
