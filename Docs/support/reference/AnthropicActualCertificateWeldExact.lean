/-!
Actual certificate writer and verifier, not a substitute format.
Anthropic formal-math/lattices, Apache-2.0, pinned
487d55985d80f85f6b749248c513ec43eae38336.
Upstream owns Construction 24.6, Proposition 24.1, the encoding, and
machine correctness. DASHI only connects existing row receipts.

The higher-rank claim acquisition is explicitly supplied. Empty certificate
is valid only for transformed Hermitian rank one, not every module rank-one
lattice. Source-written; kernel and executable acceptance not performed.
-/
import AnthropicPortfolioEndpointExact
import QL.P01.Exact.Query
import QL.P01.Zero.Trusted.Filtration
import QL.Named.PartThree

namespace DASHI.AnthropicActualCertificateWeldExact
open QL QL.P01 QL.ModuleLattices QL.Euclid QL.Echelon QL.Given
open DASHI.AnthropicNativeReceiptEndpointExact

/-- Use precisely the upstream program, not a new implementation of Verify.
The extraction argument is the one used in the upstream verifier_spec. -/
theorem named_isVerify : IsVerify verifier verifyConst := by
  rw [verifier_eq]
  named exists_verify using fun h => h _ (le_max_left ..)

section
variable [Part3.Apps]

/-- An accepted string is reusable for any generating lists with exactly
the same integral submodule spans on the same original input. -/
theorem verify_transport (L : ModuleLattice)
    (Y Z : List (List (Fin L.r → ℤ))) (π : List Bool)
    (same : Y.map (listSpan ℤ) = Z.map (listSpan ℤ)) :
    L.Verify (Y, π) ↔ L.Verify (Z, π) := by
  unfold ModuleLattice.Verify
  simp only
  rw [same]

/-- Literal upstream output constructor for the trivial transformed-rank
branch. No external geometric receipt or canonicality premise is needed. -/
noncomputable def rankOneOutput (L : ModuleLattice) : L.Output :=
  L.plain ([L.valid.under ⊥, L.valid.under ⊤], [])

theorem rankOneOutput_verified (L : ModuleLattice)
    (hδ : overRank L.query.r L.query.n = 1) :
    L.Verify (rankOneOutput L) := by
  unfold rankOneOutput
  apply L.verify_plain
  simp [FiltQuery.Valid.Verify, LatData.Verify, hδ]

theorem rankOneOutput_certificate (L : ModuleLattice)
    (hδ : overRank L.query.r L.query.n = 1) :
    IsWrittenFiltration L (rankOneOutput L).1 ∧
      IsCertificateFor verifier verifyConst L (rankOneOutput L).1
        (rankOneOutput L).2 := by
  have v := rankOneOutput_verified L hδ
  refine ⟨⟨L.isHNF_plain _, v.hasFiltration⟩, ?_⟩
  exact ⟨by simp [rankOneOutput, ModuleLattice.plain],
    named_isVerify.accepts ⟨L, rankOneOutput L⟩ v⟩

/-- Genuine empty-certificate branch of Construction 24.6. The row receipt
must already be canonical; the rank guard is on the transformed lattice. -/
theorem rank_one_receipt_verify (L : ModuleLattice)
    (rows : List (RowReceipt L.r))
    (h : IsFiltrationOf L (rows.map RowReceipt.inputRows))
    (hδ : overRank L.query.r L.query.n = 1) :
    L.Verify (rows.map RowReceipt.outputRows, []) := by
  have hw := receipt_written L rows h
  have hs := L.hasFiltration_iff.1 hw.2
  change L.valid.overO.Verify L.valid.under
    ((rows.map RowReceipt.outputRows).map (listSpan ℤ)) [] 
  rw [LatData.Verify, if_pos hδ, hs, ← L.valid.map_under,
    LatData.termSpans_of_eq_one L.valid.overO hδ]
  simp

/-- The actual published machine accepts the empty bit string in this
branch, including its length condition. This is a proof interface,
not a report of an executed machine run. -/
theorem rank_one_receipt_certificate (L : ModuleLattice)
    (rows : List (RowReceipt L.r))
    (h : IsFiltrationOf L (rows.map RowReceipt.inputRows))
    (hδ : overRank L.query.r L.query.n = 1) :
    IsCertificateFor verifier verifyConst L (rows.map RowReceipt.outputRows) [] := by
  exact ⟨by simp, named_isVerify.accepts
    ⟨L, (rows.map RowReceipt.outputRows, [])⟩
    (rank_one_receipt_verify L rows h hδ)⟩

/-- Actual writer Claim.written, with claims accepted by the upstream
verifier for EVERY proper residue subspace in its original order.
Soundness of the original construction identifies its result with the
unique filtration, hence with the independently certified row receipt. -/
theorem claims_receipt_verify (L : ModuleLattice)
    (rows : List (RowReceipt L.r))
    (h : IsFiltrationOf L (rows.map RowReceipt.inputRows))
    (hδ : overRank L.query.r L.query.n ≠ 1)
    (claims : List (Claim (EN (halfLog L.query.n)) (overRank L.query.r L.query.n)))
    (hc : List.Forall₂ (fun A c =>
        c.Accepted (L.valid.overO.modif A) (etaU (halfLog L.query.n)))
        (proper (overRank L.query.r L.query.n)) claims) :
    L.Verify (rows.map RowReceipt.outputRows, Claim.written claims) := by
  have v := LatData.verify_written L.valid.overO L.valid.under hδ hc
  have eq := LatData.Verify.eq L.valid.overO L.valid.under
    (L.valid.one_le_overRank L.one_le_k) v
  have hw := receipt_written L rows h
  have hs := L.hasFiltration_iff.1 hw.2
  change L.valid.overO.Verify L.valid.under
    ((rows.map RowReceipt.outputRows).map (listSpan ℤ)) (Claim.written claims)
  rw [hs, ← L.valid.map_under, ← eq]
  exact v

/-- Bound the original encoded string separately from its acceptance. -/
theorem claims_receipt_certificate (L : ModuleLattice)
    (rows : List (RowReceipt L.r))
    (h : IsFiltrationOf L (rows.map RowReceipt.inputRows))
    (hδ : overRank L.query.r L.query.n ≠ 1)
    (claims : List (Claim (EN (halfLog L.query.n)) (overRank L.query.r L.query.n)))
    (hc : List.Forall₂ (fun A c =>
        c.Accepted (L.valid.overO.modif A) (etaU (halfLog L.query.n)))
        (proper (overRank L.query.r L.query.n)) claims)
    (short : (Claim.written claims).length ≤
      (2 * L.k * L.n) ^ (verifyConst * L.k ^ 2) * bitSize L.data ^ verifyConst) :
    IsCertificateFor verifier verifyConst L (rows.map RowReceipt.outputRows)
      (Claim.written claims) :=
  ⟨short, named_isVerify.accepts
    ⟨L, (rows.map RowReceipt.outputRows, Claim.written claims)⟩
    (claims_receipt_verify L rows h hδ claims hc)⟩

end

#print axioms named_isVerify
#print axioms verify_transport
#print axioms rankOneOutput_certificate
#print axioms rank_one_receipt_certificate
#print axioms claims_receipt_certificate
end DASHI.AnthropicActualCertificateWeldExact
