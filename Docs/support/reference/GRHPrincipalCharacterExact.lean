import GRHDirichletWeightedPrimeExact

/-! Literal principal-character source shared by the sharp and EP routes.
Extracted unchanged from GRHAllCharacterSharpBudgetExact (blob e0b323d6a3ead2f920a1ea14921005eedb621754).
The namespace and theorem names remain unchanged. Schoenfeld/Mathlib
attribution retained; no new analytic proposition or proof premise. -/
noncomputable section
namespace Dashi.GRHAllCharacterSharpBudgetExact
open Complex Dashi.GRHDirichletWeightedPrimeExact
open scoped BigOperators ArithmeticFunction

private theorem level_one_value {d : ℕ} (hd : d = 1)
    (χ : DirichletCharacter ℂ d) (n : ℕ) : χ (n : ZMod d) = 1 := by
  subst d
  have he : (n : ZMod 1) = 1 := Subsingleton.elim _ _
  rw [he,map_one]

theorem primitivePsi_conductor_one {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (x : ℕ) (hd : χ.conductor = 1) :
    primitivePsi χ x = (Chebyshev.psi (x:ℝ) : ℂ) := by
  unfold primitivePsi
  rw [Chebyshev.psi_eq_sum_Icc]
  simp only [Nat.floor_natCast]
  have he : Finset.Icc 0 x = Finset.range (x+1) := by
    ext n
    simp only [Finset.mem_Icc,Finset.mem_range,Nat.zero_le,true_and]
    omega
  rw [he]
  push_cast
  apply Finset.sum_congr rfl
  intro n hn
  rw [level_one_value hd χ.primitiveCharacter n,mul_one]

-- Exact original Schoenfeld threshold, with a small-range unconditional
-- fallback. This input is a proposition about the actual Chebyshev.psi.
def PrincipalSource : Prop :=
  ∀ t : ℝ, 73.2 ≤ t →
    |Chebyshev.psi t-t| < (1/(8*Real.pi))*(Real.sqrt t*(Real.log t)^2)

end Dashi.GRHAllCharacterSharpBudgetExact
