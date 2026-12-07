import Mathlib

/-! JMD/DASHI: acoustic row-envelope mathematics.
    Linear superposition and interval propagation are classical.
    Source written; kernel acceptance remains pending. -/
open scoped BigOperators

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

-- The actual finite endpoint sweep: every nonempty family of intervals
-- active at z remains active at one of its own lower endpoints.
-- Hence counting distinct labels cannot decrease when moving there.
theorem active_at_endpoint {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (hs : s.Nonempty) (l u : ι → ℝ) (z : ℝ)
    (h : ∀ i ∈ s, l i ≤ z ∧ z ≤ u i) :
    ∃ k ∈ s, ∀ i ∈ s, l i ≤ l k ∧ l k ≤ u i := by
  obtain ⟨k, hk, hm⟩ := Finset.exists_max_image s l hs
  refine ⟨k, hk, ?_⟩
  intro i hi
  exact ⟨hm i hi, (h k hk).1.trans (h i hi).2⟩

-- Bounds are rounded outward, even for nonintegral physical amplitudes.
theorem outward_grid (lo x hi : ℝ) (hl : lo ≤ x) (hu : x ≤ hi) :
    (⌊lo⌋ : ℝ) ≤ x ∧ x ≤ (⌈hi⌉ : ℝ) := by
  exact ⟨(Int.floor_le lo).trans hl, hu.trans (Int.le_ceil hi)⟩

-- Closed observation intervals can be represented by widened predictions
-- of the reported centre. Merely counting point overlaps without widening
-- would be an invalid guarantee for a nonzero report radius.
theorem report_overlap (l u z left right : ℝ) :
    (l ≤ z + right ∧ z - left ≤ u) ↔
    (l - right ≤ z ∧ z ≤ u + left) := by
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

end DASHI.Acoustic
