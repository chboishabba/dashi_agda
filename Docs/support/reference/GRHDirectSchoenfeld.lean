import Schoenfeld

/-! Principal-character RH estimate donor, not the full progression estimate.
Schoenfeld (1976), Theorem 10, and senamakel/schoenfeld-rh
0d24a0c5eac14301655ed2c65163404560e07892, Schoenfeld/Rosser.lean
2fc23e8f42501d3ec75f63e7c69ef83a358193c7; original attribution retained.
Isolated Lean 4.36 / Mathlib fc4f59e5 source. The upstream README
reports native_decide dependencies in the sharp finite certificates;
local proof/axiom acceptance is not claimed.

Keep the conditional EP3 dependency on RH explicit. Do not import Main
or require admission of an unconditional RH proof to use this donor.
-/
namespace Dashi.GRHDirectSchoenfeld

theorem principal_estimate (hRH : RiemannHypothesis) : Schoenfeld.SchoenfeldPsi :=
  Schoenfeld.schoenfeldPsi_of_RH hRH

-- Statement-identical handoff; do not import the mixed-version consumer here.
theorem principal_source_exact (hRH : RiemannHypothesis) :
    ∀ t : ℝ, 73.2 ≤ t →
      |Chebyshev.psi t-t| < (1/(8*Real.pi))*(Real.sqrt t*(Real.log t)^2) :=
  principal_estimate hRH

#print axioms principal_estimate
#print axioms principal_source_exact

end Dashi.GRHDirectSchoenfeld
