import Main
import LLS.Bach2.Main2
import LLS.Nonresidue

/-! Consume the actual original Bach/LLS theorem types, not a restated
algorithm or a security conclusion. Isolated 4.36 source only. -/
namespace Dashi.GRHDirectLLS

theorem original_authority : Erdos985.DirichletLNonvanishingRightOfHalf :=
  _root_.LFunction_ne_zero_of_half_lt_re

theorem subgroup_bound : Ankeny.BachSubgroupBound 2 :=
  LLS.bach2_of_GRH original_authority

theorem miller_correct : Miller.MillerStatement 2 :=
  LLS.miller2_of_GRH original_authority

theorem nonresidue_bound : Ankeny.LeastNonresidueBound 2 :=
  LLS.leastNonresidue2_of_GRH original_authority

theorem nonresidue_sharp : LLS.LeastNonresidueBelowLogSq :=
  LLS.leastNonresidueBelowLogSq_of_GRH original_authority

theorem public_nonresidue (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ Real.log q ^ 2 ∧
      ¬ IsSquare (n : ZMod q) :=
  nonresidue_sharp q hq hq5

#print axioms original_authority
#print axioms subgroup_bound
#print axioms miller_correct
#print axioms nonresidue_bound
#print axioms public_nonresidue

end Dashi.GRHDirectLLS
