import Mathlib

/-! JMD/DASHI: acoustic row-envelope mathematics.
    Linear superposition and interval propagation are classical.
    Source written; kernel acceptance remains pending. -/
namespace DASHI.Acoustic

-- Universal cancellation of a shared partial, pointwise for all t.
theorem cancellation (c g : ℝ) : (c + g) + (-g) = c := by ring

theorem waveform_collision (c g : ℝ → ℝ) :
    (fun t => (c t + g t) + (-g t)) = c := by
  funext t
  exact cancellation (c t) (g t)

-- For any declared nonnegative row, isolate one source and bound the rest.
-- These inequalities are the exact real producer for the outward integer
-- floor/ceiling used in the native receiver.
theorem row_envelope (a x rest lo hi L U : ℝ)
    (ha : 0 < a) (hx : 0 ≤ x)
    (hrL : L ≤ rest) (hrU : rest ≤ U)
    (hmL : lo ≤ a*x + rest) (hmU : a*x + rest ≤ hi) :
    max 0 ((lo-U)/a) ≤ x ∧ x ≤ (hi-L)/a := by
  constructor
  · apply max_le hx
    apply (div_le_iff₀ ha).2
    linarith
  · apply (le_div_iff₀ ha).2
    linarith

-- Other source bounds really do compose across arbitrary finite rows.
theorem nonnegative_row_sum_bounds {n : ℕ} (a x l u : Fin n → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hl : ∀ i, l i ≤ x i)
    (hu : ∀ i, x i ≤ u i) :
    (∑ i, a i*l i) ≤ (∑ i, a i*x i) ∧
    (∑ i, a i*x i) ≤ (∑ i, a i*u i) := by
  constructor
  · exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hl i) (ha i))
  · exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hu i) (ha i))

-- A second measurement is useful only if it actually distinguishes the fibre.
theorem two_row_unique (x y : ℝ) (h₁ : x+y=6) (h₂ : x=4) :
    x=4 ∧ y=2 := by
  exact ⟨h₂, by linarith⟩

-- Disjoint predicted intervals cannot both contain the acquired value.
theorem disjoint_reference (l₁ u₁ l₂ u₂ z : ℝ)
    (h : u₁ < l₂) (h₁ : l₁ ≤ z ∧ z ≤ u₁)
    (h₂ : l₂ ≤ z ∧ z ≤ u₂) : False := by
  linarith [h₁.2, h₂.1]

end DASHI.Acoustic
