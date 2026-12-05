import Main
import Schoenfeld

/-! Principal-character RH estimate donor, not the full progression estimate.
Isolated 4.36 source only. -/
namespace Dashi.GRHDirectSchoenfeld

theorem principal_estimate : Schoenfeld.SchoenfeldPsi :=
  Schoenfeld.schoenfeldPsi_of_RH _root_.riemannHypothesis

#print axioms principal_estimate

end Dashi.GRHDirectSchoenfeld
