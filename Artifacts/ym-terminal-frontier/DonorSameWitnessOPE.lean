/- Same-F OPE composition. Copy into the pinned donor checks environment:
   yang-mills-group/YM@55ba9fc36293b3f4d52c6b1f813169a0be76ee98
   submissions/openai-20261028/checks.
   Original construction and OPE proofs belong to their authors.
   DASHI: source-signature composition only, not kernel-checked here. -/
import CombinedAcceptance
import OPECheck

set_option autoImplicit false
noncomputable section
namespace YMReview.Acceptance
open YM YM.Table

theorem commonOPE_of_accepted
    {g : YangMills.GaugeGroup} {C : Family g.core}
    {o : Extraction.Order} {S : Table C.book}
    {hg : g.IsSimple} {F : Spec.Final C o S}
    (h : Accepted hg F) :
    ∃ Q : YM.OPE.Orbits.Reader F.sector.derivatives
        F.sector.turns F.room.kernel.spin,
      (YangMills.hierarchy F Q).Properties o.per ∧
      YMReview.OPE.CommonOPE (YangMills.hierarchy F Q) := by
  obtain ⟨L, Q, M, X, hpublic, hcontacts, hcore, hrest⟩ := h.source
  exact ⟨Q, hpublic, YMReview.OPE.from_source hpublic.ope⟩

theorem combined_acceptance_with_commonOPE
    (g : YangMills.GaugeGroup) (hg : g.IsSimple)
    (b : ℝ) (hb : 0 < b) :
    ∃ C : Family g.core, C.path.levels.clock.kernel.penalty = b ∧
      ∀ p : Extraction.Order, ∃ (q : Extraction.Order) (S : Table C.book)
        (F : Spec.Final C (p.refine q) S),
        Accepted hg F ∧
        ∃ Q : YM.OPE.Orbits.Reader F.sector.derivatives
            F.sector.turns F.room.kernel.spin,
          (YangMills.hierarchy F Q).Properties (p.refine q).per ∧
          YMReview.OPE.CommonOPE (YangMills.hierarchy F Q) := by
  obtain ⟨C, hpenalty, horders⟩ := combined_acceptance g hg b hb
  refine ⟨C, hpenalty, fun p => ?_⟩
  obtain ⟨q, S, F, hF⟩ := horders p
  exact ⟨q, S, F, hF, commonOPE_of_accepted hF⟩

#print axioms YMReview.Acceptance.commonOPE_of_accepted
#print axioms YMReview.Acceptance.combined_acceptance_with_commonOPE
end YMReview.Acceptance
