import Mathlib

/-!
Johl Brown / DASHI, ChatGPT-assisted. Audit of the scalar inference in
Mir Faizal and Arshid Shabir, "Reflection-Positive Construction of a
Four-Dimensional SU(N) Yang-Mills Theory with Mass Gap and Confinement",
arXiv:2606.19362v1, printed p. 55, Theorem 5.6, (5.43)–(5.47).
https://arxiv.org/abs/2606.19362v1

The example and the proofs below are DASHI's. They concern the recurrence
alone. No claim is made that these numbers are realized by a Wilson transfer.
The strict budget used in the repair is mentioned at the end of the cited
proof but is absent from the hypotheses of the theorem.
-/
namespace DASHI.YM.GapBudget

noncomputable section

def gap (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n
def loss (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n + 1)

theorem gap_positive (n : ℕ) : 0 < gap n := by
  unfold gap
  positivity

theorem exact_step (n : ℕ) : gap (n + 1) = gap n - loss n := by
  unfold gap loss
  rw [pow_succ]
  ring

theorem loss_total : HasSum loss 1 := by
  have hg := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  have h := hg.mul_right (1 / 2 : ℝ)
  have hsum : (1 - (1 / 2 : ℝ))⁻¹ * (1 / 2) = 1 := by norm_num
  change HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) 1
  simpa only [pow_succ, hsum] using h

theorem no_positive_floor : ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ n, δ ≤ gap n := by
  rintro ⟨δ, hδ, hfloor⟩
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hδ)).exists
  exact (not_lt_of_ge (hfloor n)) hn

-- Even strictly positive gaps and geometrically decaying defects can
-- exhaust the entire starting gap.
theorem scalar_counterexample :
    0 < gap 0 ∧ (∀ n, 0 < gap n) ∧
    (∀ n, 0 ≤ loss n) ∧ (∀ n, gap (n + 1) = gap n - loss n) ∧
    HasSum loss 1 ∧ gap 0 - (∑' n, loss n) = 0 ∧
    ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ n, δ ≤ gap n := by
  refine ⟨gap_positive 0, gap_positive, fun n => (gap_positive (n + 1)).le,
    exact_step, loss_total, ?_, no_positive_floor⟩
  rw [loss_total.tsum_eq]
  norm_num [gap]

variable {Δ ε : ℕ → ℝ}

theorem finite_telescope (step : ∀ k, Δ k - ε k ≤ Δ (k + 1)) (n : ℕ) :
    Δ 0 - (∑ k ∈ Finset.range n, ε k) ≤ Δ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    linarith only [ih, step n]

-- The bound holds at every scale by finite telescoping. No inference from
-- a limit inferior to an earlier individual gap is needed.
theorem strict_budget {B : ℝ} (step : ∀ k, Δ k - ε k ≤ Δ (k + 1))
    (nonneg : ∀ k, 0 ≤ ε k) (total : HasSum ε B) (reserve : B < Δ 0) :
    0 < Δ 0 - B ∧ ∀ n, Δ 0 - B ≤ Δ n := by
  refine ⟨sub_pos.mpr reserve, fun n => ?_⟩
  have h := total.summable.sum_le_tsum (Finset.range n) (fun k _ => nonneg k)
  rw [total.tsum_eq] at h
  exact le_trans (sub_le_sub_left h _) (finite_telescope step n)

end
end DASHI.YM.GapBudget
