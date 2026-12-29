import Mathlib

/-! JMD/DASHI acoustic P9 shared decision geometry.
    Finite separable score differences and quadratic square completion
    retain classical attribution. Kernel execution pending. -/
open scoped BigOperators
namespace DASHI.AcousticDecision

def term (b : Bool) (o : ℝ) : ℝ := if b then 1-o else o

def corner (b : Bool) (l u : ℝ) : ℝ := if b then u else l

-- The literal binary-template absolute cost in the admitted occupancy box.
theorem binary_cost (b : Bool) (o : ℝ) (hl : 0 ≤ o) (hu : o ≤ 1) :
    |(if b then (1:ℝ) else 0)-o| = term b o := by
  cases b
  · simp [term, abs_neg, abs_of_nonneg hl]
  · simp [term, abs_of_nonneg (sub_nonneg.mpr hu)]

-- A SINGLE favourable corner minimizes the difference against EVERY
-- competing mask. No independent-score interval approximation here.
theorem term_corner (m n : Bool) (l u o : ℝ)
    (hl : l ≤ o) (hu : o ≤ u) :
    term m (corner m l u)-term n (corner m l u) ≤ term m o-term n o := by
  cases m <;> cases n <;> simp [term, corner] <;> linarith

def score {ι : Type*} [Fintype ι] (m : ι → Bool) (o : ι → ℝ) : ℝ :=
  ∑ i, term (m i) (o i)

def favourable {ι : Type*} (m : ι → Bool) (l u : ι → ℝ) : ι → ℝ :=
  fun i => corner (m i) (l i) (u i)

theorem favourable_difference {ι : Type*} [Fintype ι]
    (m n : ι → Bool) (l u o : ι → ℝ)
    (hl : ∀ i, l i ≤ o i) (hu : ∀ i, o i ≤ u i) :
    score m (favourable m l u)-score n (favourable m l u) ≤ score m o-score n o := by
  simp only [score, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum (fun i _ => term_corner (m i) (n i) (l i) (u i) (o i) (hl i) (hu i))

-- Exact existential characterization for the rectangular occupancy box,
-- not for the possibly smaller nonlinear image of physical chroma.
theorem corner_complete {ι : Type*} [Fintype ι]
    {M : Type*} (mask : M → ι → Bool) (m : M) (l u : ι → ℝ)
    (hbox : ∀ i, l i ≤ u i) :
    (∃ o : ι → ℝ, (∀ i, l i ≤ o i ∧ o i ≤ u i) ∧
        ∀ n, score (mask m) o ≤ score (mask n) o) ↔
      ∀ n, score (mask m) (favourable (mask m) l u) ≤
        score (mask n) (favourable (mask m) l u) := by
  constructor
  · rintro ⟨o, ho, hm⟩ n
    have h := favourable_difference (mask m) (mask n) l u o
      (fun i => (ho i).1) (fun i => (ho i).2)
    linarith [hm n]
  · intro h
    refine ⟨favourable (mask m) l u, ?_, h⟩
    intro i
    unfold favourable corner
    cases mask m i <;> simp [hbox i]

-- Curvature and normal-cone comparison supply the first inequality.
-- Complete square gives the alternate strong-convexity objective bound.
theorem gap_square (gap s d lam : ℝ) (hlam : 0 < lam)
    (h : gap ≤ s*d-lam*d^2/2) :
    gap ≤ s^2/(2*lam) := by
  apply (le_div_iff₀ (mul_pos (by norm_num) hlam)).2
  have h' := mul_le_mul_of_nonneg_right h (le_of_lt (mul_pos (by norm_num : (0:ℝ)<2) hlam))
  nlinarith [sq_nonneg (lam*d-s)]

end DASHI.AcousticDecision
