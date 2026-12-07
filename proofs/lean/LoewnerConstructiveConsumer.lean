import Mathlib

/-! JMD/DASHI: actual comparison-free directional observer and finite report
    partition seams for the stationary bounded receiver.
    Classical interval arithmetic and Lipschitz estimates retain credit.
    Source-written; analytic inverse derivative bounds and kernel run separate. -/

namespace DASHI.Loewner

def readA (a b : ℝ) : ℝ := max a b - max b 0
def readB (a b : ℝ) : ℝ := max a b - max a 0

theorem max_error (a b c d e : ℝ)
    (ha : |a-c| ≤ e) (hb : |b-d| ≤ e) :
    |max a b - max c d| ≤ e := by
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  have h₁ : max a b ≤ max c d + e := by
    apply max_le
    · linarith [le_max_left c d, ha'.2]
    · linarith [le_max_right c d, hb'.2]
  have h₂ : max c d ≤ max a b + e := by
    apply max_le
    · linarith [le_max_left a b, ha'.1]
    · linarith [le_max_right a b, hb'.1]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem directional_error (a b c d e : ℝ)
    (he : 0 ≤ e) (ha : |a-c| ≤ e) (hb : |b-d| ≤ e) :
    |readA a b - readA c d| ≤ 2*e ∧
    |readB a b - readB c d| ≤ 2*e := by
  have hz : |(0:ℝ)-0| ≤ e := by simpa using he
  have htop := abs_le.mp (max_error a b c d e ha hb)
  have hbottomB := abs_le.mp (max_error b 0 d 0 e hb hz)
  have hbottomA := abs_le.mp (max_error a 0 c 0 e ha hz)
  constructor
  · unfold readA
    exact abs_le.mpr ⟨by linarith [htop.1, hbottomB.2],
      by linarith [htop.2, hbottomB.1]⟩
  · unfold readB
    exact abs_le.mpr ⟨by linarith [htop.1, hbottomA.2],
      by linarith [htop.2, hbottomA.1]⟩

-- The actual action-report scalar may carry an independent admitted error.
theorem report_error (actual predicted reported e noise : ℝ)
    (h : |actual-predicted| ≤ e) (hn : |reported-actual| ≤ noise) :
    predicted-(e+noise) ≤ reported ∧ reported ≤ predicted+(e+noise) := by
  have h' := abs_le.mp h
  have hn' := abs_le.mp hn
  exact ⟨by linarith [h'.1, hn'.1], by linarith [h'.2, hn'.2]⟩

-- On an open interval containing no report endpoint, membership is constant.
-- Closed endpoints are tested separately by the actual finite planner.
theorem report_open_cell (l u a b x y : ℝ)
    (hx : a < x ∧ x < b) (hy : a < y ∧ y < b)
    (hl : l ≤ a ∨ b ≤ l) (hu : u ≤ a ∨ b ≤ u) :
    (l ≤ x ∧ x ≤ u) ↔ (l ≤ y ∧ y ≤ u) := by
  rcases hl with hl | hl <;> rcases hu with hu | hu
  all_goals constructor <;> intro h <;> constructor <;>
    linarith [hx.1, hx.2, hy.1, hy.2, h.1, h.2]

-- Actual scalar consumer closure: all retained values lie in a common hull.
theorem hull_closes (lo hi x y tol : ℝ)
    (hx : lo ≤ x ∧ x ≤ hi) (hy : lo ≤ y ∧ y ≤ hi)
    (h : hi-lo ≤ tol) : |x-y| ≤ tol := by
  exact abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩

-- Algebraic seam of the normalized history diameter: the analytic producer
-- supplies the inverse derivative estimate, not an assumed exact history.
theorem normalized_bound (r delta m d : ℝ)
    (hr : 0 < r) (hm : 0 < m)
    (h : d ≤ 8*r*delta/m) :
    d/r ≤ 8*delta/m := by
  apply (div_le_iff₀ hr).2
  calc
    d ≤ 8*r*delta/m := h
    _ = (8*delta/m)*r := by ring


-- Exact lower/upper enclosure for one signed coordinate difference.
theorem interval_difference_upper (l u p q x y : ℝ)
    (hx : l ≤ x ∧ x ≤ u) (hy : p ≤ y ∧ y ≤ q) :
    |x-y| ≤ max (u-p) (q-l) := by
  exact abs_le.mpr ⟨by linarith [hx.1, hy.2, le_max_right (u-p) (q-l)],
    by linarith [hx.2, hy.1, le_max_left (u-p) (q-l)]⟩

-- Every point of a cell is within half the cell width of an endpoint.
-- d is the actual distance, u,v certified endpoint upper bounds.
theorem history_cell_upper (a b r u v d L : ℝ)
    (hr : a ≤ r ∧ r ≤ b) (hL : 0 ≤ L)
    (ha : d ≤ u+L*(r-a)) (hb : d ≤ v+L*(b-r)) :
    d ≤ max u v + L*(b-a)/2 := by
  by_cases h : r-a ≤ (b-a)/2
  · calc
      d ≤ u+L*(r-a) := ha
      _ ≤ max u v + L*((b-a)/2) :=
        add_le_add (le_max_left u v) (mul_le_mul_of_nonneg_left h hL)
      _ = max u v + L*(b-a)/2 := by ring
  · have h' : b-r ≤ (b-a)/2 := by linarith
    calc
      d ≤ v+L*(b-r) := hb
      _ ≤ max u v + L*((b-a)/2) :=
        add_le_add (le_max_right u v) (mul_le_mul_of_nonneg_left h' hL)
      _ = max u v + L*(b-a)/2 := by ring

-- Scalar seams of the ray magnitude cutoff: the original positive
-- angular derivative supplies the strictly monotone magnitude producer.
theorem crossing_before_right (M : ℝ → ℝ) (hM : StrictMono M)
    {root right target : ℝ} (h : root < right) (hr : M right ≤ target) :
    M root < target :=
  lt_of_lt_of_le (hM h) hr

theorem crossing_after_left (M : ℝ → ℝ) (hM : StrictMono M)
    {left root target : ℝ} (h : left < root) (hl : target ≤ M left) :
    target < M root :=
  lt_of_le_of_lt hl (hM h)

end DASHI.Loewner
