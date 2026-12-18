import Mathlib

/-!
Conditional security-ledger algebra for ProveKit/Zook.
External prior art: WHIR (Arnon, Chiesa, Fenzi, Yogev), Zook, ArkLib
contributors (RSCode.isMCAGenerator_univariatePowersGenerator),
Soundcalc and Soundcalc Lean contributors (parameter ledger).
No imported external protocol theorem is asserted here. The numerical
budget composes only after each event bound has been independently paid.
Source-written; kernel acceptance pending.
-/
namespace WorldZookLedger

-- Exact rational budget, not floating-point log comparison.
def dyadic (bits : ℕ) : ℚ := 1 / (2 : ℚ)^bits

theorem total_budget {ι : Type*} [Fintype ι]
    (err cap : ι → ℚ) (target : ℕ)
    (h : ∀ i, err i ≤ cap i)
    (allocation : (∑ i, cap i) ≤ dyadic target) :
    (∑ i, err i) ≤ dyadic target :=
  (Finset.sum_le_sum (fun i _ => h i)).trans allocation

theorem equal_allocation {ι : Type*} [Fintype ι]
    (err : ι → ℚ) (target reserve : ℕ)
    (h : ∀ i, err i ≤ dyadic (target+reserve))
    (hc : Fintype.card ι ≤ 2^reserve) :
    (∑ i, err i) ≤ dyadic target := by
  apply total_budget err (fun _ => dyadic (target+reserve)) target h
  have hcq : (Fintype.card ι : ℚ) ≤ (2 : ℚ)^reserve := by exact_mod_cast hc
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, dyadic]
  rw [pow_add]
  have hp : 0 < (2 : ℚ)^target := by positivity
  have hr : 0 < (2 : ℚ)^reserve := by positivity
  calc
    _ ≤ (2 : ℚ)^reserve * (1 / (2^target * 2^reserve)) :=
      mul_le_mul_of_nonneg_right hcq (by positivity)
    _ = 1 / (2 : ℚ)^target := by field_simp

-- Sumcheck mask reconciliation and scale preservation.
section Algebra
variable {F : Type*} [Field F]
theorem reconcile (γ δ v : F) (hγ : γ ≠ 0) :
    ((δ + γ*v) - δ) * γ⁻¹ = v := by
  rw [add_sub_cancel_left]
  field_simp

theorem scaled_terminal_unique (s a b : F) (hs : s ≠ 0)
    (h : s*a = s*b) : a = b := by
  have hz : s*(a-b) = 0 := by rw [mul_sub, h, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hs)

-- A deferred contribution added now gets multiplied by every later
-- scale, not by scales that preceded its introduction.
def step (s c state : F) : F := s*state+c

theorem two_round_transport (a b c d initial : F) :
    step b d (step a c initial) = (b*a)*initial + b*c+d := by
  simp [step]
  ring

-- Zero scale requires its own rejection or soundness event.
theorem zero_scale_nonidentifying (a b : F) : (0:F)*a = 0*b := by simp

end Algebra
-- PoW discount is NOT a theorem of this file. Only an applicable
-- interactive/ROM/QROM reduction can supply adjusted event bounds.
-- The external union or RBR composition theorem must connect the
-- accepted transcript to the error events; total_budget is arithmetic.
end WorldZookLedger
