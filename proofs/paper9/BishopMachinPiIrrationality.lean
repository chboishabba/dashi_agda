import Integration.BishopVendoredMachinPiSemantics
import Mathlib.Analysis.Real.Pi.Irrational

/-!
Paper 9 companion: compile in the matching dashi_lean4 Integration
environment (Mathlib v4.28 theorem verified by source inspection).
Bhavik Mehta / Mathlib formalization of Cartwright's proof; John Machin
identity; DASHI contribution is the existing source semantic transport.
This is not an Agda proof-term import or a constructed serialized receipt.
-/

namespace Integration.BishopMachinPiIrrationality

open Integration.BishopVendoredRealEvaluation
open Integration.BishopVendoredOrderConvergenceEvaluation
open Integration.BishopVendoredExponentialSemantics
open Integration.BishopVendoredTrigSemantics
open Integration.BishopVendoredMachinPiSemantics

theorem mirrorIrrational
    (A : VendoredArithmeticMirror)
    (M : VendoredMachinSourceMirror A) :
    Irrational (eval (machinPiB A M)) := by
  rw [eval_machinPi_eq_real_pi A M]
  exact irrational_pi

theorem rationalBoundarySeparation
    (A : VendoredArithmeticMirror)
    (M : VendoredMachinSourceMirror A)
    (q : ℚ) :
    0 < |eval (machinPiB A M) - (q : ℝ)| := by
  exact abs_pos.mpr (sub_ne_zero.mpr ((mirrorIrrational A M).ne_rat q))

theorem rationalBoundaryGap
    (A : VendoredArithmeticMirror)
    (M : VendoredMachinSourceMirror A)
    (q : ℚ) :
    ∃ ε : ℚ, 0 < ε ∧ (ε : ℝ) < |eval (machinPiB A M) - (q : ℝ)| := by
  obtain ⟨ε, hlo, hhi⟩ := exists_rat_btwn (rationalBoundarySeparation A M q)
  exact ⟨ε, by exact_mod_cast hlo, hhi⟩

end Integration.BishopMachinPiIrrationality

#print axioms Integration.BishopMachinPiIrrationality.mirrorIrrational
#print axioms Integration.BishopMachinPiIrrationality.rationalBoundaryGap
