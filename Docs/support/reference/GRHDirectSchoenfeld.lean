import Main
import Schoenfeld

/-! Principal-character RH estimate donor, not the full progression estimate.
Isolated 4.36 source only. -/
namespace Dashi.GRHDirectSchoenfeld

theorem principal_estimate : Schoenfeld.SchoenfeldPsi :=
  Schoenfeld.schoenfeldPsi_of_RH _root_.riemannHypothesis

-- Statement-identical handoff; do not import the mixed-version consumer here.
theorem principal_source_exact :
    ∀ t : ℝ, 73.2 ≤ t →
      |Chebyshev.psi t-t| < (1/(8*Real.pi))*(Real.sqrt t*(Real.log t)^2) := by
  exact principal_estimate

#print axioms principal_estimate
#print axioms principal_source_exact

end Dashi.GRHDirectSchoenfeld
