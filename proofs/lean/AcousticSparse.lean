import Mathlib

/-! JMD/DASHI: sparse nonnegative harmonic projection and interval
    temporal consumer. Cauchy-Schwarz, triangle inequalities and
    min-plus dynamic programming retain classical attribution.
    Source written; kernel execution pending. -/
open scoped BigOperators
namespace DASHI.AcousticSparse

theorem tail_bound {n : ℕ} (d y : Fin n → ℝ) (eps R : ℝ)
    (hd : ∀ i, 0 ≤ d i) (hy : ∀ i, 0 ≤ y i)
    (he : 0 ≤ eps) (hR : 0 ≤ R)
    (hD : (∑ i, (d i)^2) ≤ eps^2)
    (hY : (∑ i, (y i)^2) ≤ R^2) :
    0 ≤ (∑ i, d i*y i) ∧ (∑ i, d i*y i) ≤ eps*R := by
  have h0 : 0 ≤ ∑ i, d i*y i :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hd i) (hy i))
  have hy0 : 0 ≤ ∑ i, (y i)^2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg (y i))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ d y
  have hprod := mul_le_mul hD hY hy0 (sq_nonneg eps)
  have hsq : (∑ i, d i*y i)^2 ≤ (eps*R)^2 := by
    calc
      _ ≤ (∑ i, (d i)^2)*(∑ i, (y i)^2) := hcs
      _ ≤ eps^2*R^2 := hprod
      _ = _ := by ring
  refine ⟨h0, ?_⟩
  have hER := mul_nonneg he hR
  nlinarith

theorem robust_gap (g zlo z t c m : ℝ) (h : zlo ≤ z) :
    g-z+t*c+m*t^2/2 ≤ g-zlo+t*c+m*t^2/2 := by linarith

theorem objective_band (g zlo z zhi qlo q qhi : ℝ)
    (h1 : zlo ≤ z) (h2 : z ≤ zhi)
    (h3 : qlo ≤ q) (h4 : q ≤ qhi) :
    (qlo-2*zhi+g)/2 ≤ (q-2*z+g)/2 ∧
    (q-2*z+g)/2 ≤ (qhi-2*zlo+g)/2 := by
  constructor <;> linarith

-- Exact scalar norm geometry for a pivot source and sum of all others.
-- No nonnegative spectral mixture assumption is made about the pressure.
theorem coherent_deficit (a b : ℂ) :
    ‖a‖+‖b‖-‖a+b‖ ≤ 2*‖b‖ := by
  have h := norm_add_le (a+b) (-b)
  rw [norm_neg, add_neg_cancel_right] at h
  linarith

theorem coherent_cap (a b : ℂ) (rest cap l u : ℝ)
    (hr : ‖b‖ ≤ rest) (hc : rest ≤ cap)
    (hl : l ≤ ‖a+b‖) (hu : ‖a+b‖ ≤ u) :
    l ≤ ‖a‖+rest ∧ ‖a‖+rest ≤ u+2*cap := by
  have h := norm_add_le a b
  have hd := coherent_deficit a b
  constructor <;> linarith

-- Finite per-path costs: uncertainty cannot exclude a genuinely best path.
theorem optimal_path_retained {P : Type*} (L C U : P → ℝ)
    (hL : ∀ p, L p ≤ C p) (hU : ∀ p, C p ≤ U p)
    (p q : P) (hp : ∀ r, C p ≤ C r) :
    L p ≤ U q :=
  (hL p).trans ((hp q).trans (hU q))

-- Forward/backward through-state lower cost removes a counted emission.
theorem through_state (fl bl e left right : ℝ)
    (hf : fl ≤ left+e) (hb : bl ≤ right+e) :
    fl+bl-e ≤ left+e+right := by linarith

end DASHI.AcousticSparse
