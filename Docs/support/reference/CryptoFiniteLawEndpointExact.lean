/-!
Finite event-law equivalence and aggregation on public mathematical
fixtures. No secret-state inference or cryptographic sampling procedure.
-/
import Mathlib

namespace DASHI.CryptoFiniteLawEndpointExact
open scoped BigOperators

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def total (w : A → ℚ) : ℚ := ∑ x, w x
def eventMass (w : A → ℚ) (p : A → Bool) : ℚ :=
  ∑ x, if p x then w x else 0

def probability (w : A → ℚ) (p : A → Bool) : ℚ :=
  eventMass w p / total w

def push (f : A → B) (w : A → ℚ) (y : B) : ℚ :=
  ∑ x, if f x = y then w x else 0

-- Aggregate all source occurrences, not merely one representative.
theorem push_event (f : A → B) (w : A → ℚ) (p : B → Bool) :
    eventMass (push f w) p = eventMass w (fun x => p (f x)) := by
  classical
  unfold eventMass push
  calc
    (∑ y, if p y then ∑ x, if f x = y then w x else 0 else 0) =
      ∑ y, ∑ x, if p y then (if f x = y then w x else 0) else 0 := by
        apply Finset.sum_congr rfl
        intro y _
        cases p y <;> simp
    _ = ∑ x, ∑ y, if p y then (if f x = y then w x else 0) else 0 := by
        rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      calc
        _ = ∑ y : B, if y = f x then (if p y then w x else 0) else 0 := by
          apply Finset.sum_congr rfl
          intro y _
          by_cases h : y = f x <;> simp [h, eq_comm]
        _ = _ := by simp

theorem push_total (f : A → B) (w : A → ℚ) :
    total (push f w) = total w := by
  simpa [eventMass, total] using push_event f w (fun _ => true)

theorem push_probability (f : A → B) (w : A → ℚ) (p : B → Bool) :
    probability (push f w) p = probability w (fun x => p (f x)) := by
  unfold probability
  rw [push_event, push_total]

theorem scale_probability (w : A → ℚ) (k : ℚ) (hk : k ≠ 0)
    (p : A → Bool) :
    probability (fun x => k * w x) p = probability w p := by
  have he : eventMass (fun x => k * w x) p = k * eventMass w p := by
    unfold eventMass
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    cases p x <;> simp
  have ht : total (fun x => k * w x) = k * total w := by
    simp [total, Finset.mul_sum]
  unfold probability
  rw [he, ht]
  exact mul_div_mul_left _ _ hk

-- All Boolean events agree iff the normalized singleton weights agree.
theorem all_events_iff_atoms (w v : A → ℚ) :
    (∀ p, probability w p = probability v p) ↔
    (∀ x, w x / total w = v x / total v) := by
  constructor
  · intro h x
    simpa [probability, eventMass] using h (fun y => decide (y = x))
  · intro h p
    unfold probability eventMass
    rw [Finset.sum_div, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro x _
    cases p x <;> simp [h x]

-- The 2x2 residual: both margins and one retained cell determine
-- every cell, even over unbounded nonnegative integer weights.
theorem two_by_two (a b c d a' b' c' d' : ℕ)
    (hrow0 : a+b = a'+b') (hrow1 : c+d = c'+d')
    (hcol0 : a+c = a'+c') (hcell : a = a') :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by omega

#print axioms push_probability
#print axioms all_events_iff_atoms
#print axioms two_by_two
end DASHI.CryptoFiniteLawEndpointExact
