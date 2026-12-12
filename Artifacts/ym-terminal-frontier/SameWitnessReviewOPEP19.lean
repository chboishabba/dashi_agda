import CombinedAcceptance
import OPECheck

/-!
DASHI / Johl Brown: P.19 same-witness application of the existing review
OPE adapter. Compile in the October review package (checks/), using its
pinned upstream Lean source and dependencies. This does not rechoose C,
S, F or the OPE reader. All mathematics in the two imported review
theorems retains its original attribution. Source written, not replayed.
-/
set_option autoImplicit false
noncomputable section
namespace DASHI.YMSameWitnessReview
open YM YM.Table

variable {g : YangMills.GaugeGroup} {C : Family g.core}
variable {o : Extraction.Order} {S : Table C.book}
variable {hg : g.IsSimple}

/-- The very hierarchy retained by the combined acceptance witness
already has the source OPE property. Apply A8's universal adapter to
that property, rather than invoking A8's separate existential theorem. -/
theorem sameAcceptedOPE (F : Spec.Final C o S)
    (h : YMReview.Acceptance.Accepted hg F) :
    ∃ Q : YM.OPE.Orbits.Reader F.sector.derivatives F.sector.turns F.room.kernel.spin,
      (YangMills.hierarchy F Q).Properties o.per ∧
      YMReview.OPE.CommonOPE (YangMills.hierarchy F Q) := by
  obtain ⟨L, Q, M, X, hprops, hcontacts, hcore, hrest⟩ := h.source
  exact ⟨Q, hprops, YMReview.OPE.from_source hprops.ope⟩

/-- Keep the original combined witness and the same-hierarchy OPE check
together, for every requested extraction order. No extra analytic premise. -/
theorem combinedWithSameOPE (g : YangMills.GaugeGroup) (hg : g.IsSimple)
    (b : ℝ) (hb : 0 < b) :
    ∃ C : Family g.core, C.path.levels.clock.kernel.penalty = b ∧
      ∀ p : Extraction.Order, ∃ (q : Extraction.Order) (S : Table C.book)
        (F : Spec.Final C (p.refine q) S),
        YMReview.Acceptance.Accepted hg F ∧
        ∃ Q : YM.OPE.Orbits.Reader F.sector.derivatives F.sector.turns F.room.kernel.spin,
          (YangMills.hierarchy F Q).Properties (p.refine q).per ∧
          YMReview.OPE.CommonOPE (YangMills.hierarchy F Q) := by
  obtain ⟨C, hbC, horders⟩ := YMReview.Acceptance.combined_acceptance g hg b hb
  refine ⟨C, hbC, fun p => ?_⟩
  obtain ⟨q, S, F, hF⟩ := horders p
  exact ⟨q, S, F, hF, sameAcceptedOPE F hF⟩

end DASHI.YMSameWitnessReview

#print axioms DASHI.YMSameWitnessReview.sameAcceptedOPE
#print axioms DASHI.YMSameWitnessReview.combinedWithSameOPE
