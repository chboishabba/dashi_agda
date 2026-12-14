import Mathlib

/-!
Johl Brown / DASHI, ChatGPT-assisted. Finite real spectral part of the
two-pin calculation. Source conventions at 5a58e8d0, Docs/physics/
YMClayP408OverlapPhysicalDual20261214.md OD2 and
YMClayP408OverlapLoopGram20261214.md OG1–OG4.

The new step uses the cross inner product of the two extensions. Its square
root on a spectral pair is the product of two half shifts. The proofs below
are finite sums and classical completion of squares. No Wilson integration,
uniform physical lower bound, or continuum limit is asserted.
-/
namespace DASHI.YM.P408.CrossTransport

noncomputable section

variable {ι : Type*} (S : Finset (ι × ι)) (s : ι → ℝ)
  (x z : ι × ι → ℝ)

-- s i = λᵢ^(b/2). The coefficient x already includes both outer pads,
-- the commutator J_b and the common inverse square root of Z.
def shift (p : ι × ι) : ℝ := s p.1 ^ 2 - s p.2 ^ 2
def half (p : ι × ι) : ℝ := s p.1 * s p.2
def midpoint (p : ι × ι) : ℝ := -(shift s p) * x p
def energy : ℝ := ∑ p ∈ S, midpoint s x p ^ 2
def response : ℝ := ∑ p ∈ S, shift s p * (half s p * x p) * z p
def cost : ℝ := ∑ p ∈ S, s p.1 ^ 2 * s p.2 ^ 2 * z p ^ 2

theorem cost_as_squares :
    cost S s z = ∑ p ∈ S, (half s p * z p) ^ 2 := by
  apply Finset.sum_congr rfl
  intro p _
  unfold half
  ring

theorem cost_nonneg : 0 ≤ cost S s z := by
  rw [cost_as_squares]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

-- The previous sum cost has an extra, explicitly measurable term.
theorem sum_cost_split :
    (∑ p ∈ S, ((s p.1 ^ 2 + s p.2 ^ 2) * z p) ^ 2) =
      4 * cost S s z + ∑ p ∈ S, (shift s p * z p) ^ 2 := by
  unfold cost shift
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  ring

theorem response_as_pairing :
    response S s x z = ∑ p ∈ S, (-midpoint s x p) * (half s p * z p) := by
  apply Finset.sum_congr rfl
  intro p _
  unfold midpoint
  ring

-- The loss of any trial probe in the unconstrained quadratic maximization.
theorem exact_loss :
    energy S s x - (2 * response S s x z - cost S s z) =
      ∑ p ∈ S, (midpoint s x p + half s p * z p) ^ 2 := by
  unfold energy
  rw [response_as_pairing, cost_as_squares, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  ring

-- Lagrange's identity includes the singular case, with no division by cost.
private theorem product_slack {α : Type*} (T : Finset α) (f g : α → ℝ) :
    2 * ((∑ i ∈ T, f i ^ 2) * (∑ i ∈ T, g i ^ 2) -
      (∑ i ∈ T, f i * g i) ^ 2) =
    ∑ i ∈ T, ∑ j ∈ T, (f i * g j - f j * g i) ^ 2 := by
  have prodSum (a b : α → ℝ) :
      (∑ i ∈ T, a i) * (∑ j ∈ T, b j) =
        ∑ i ∈ T, ∑ j ∈ T, a i * b j := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
  calc
    _ = (∑ i ∈ T, f i ^ 2) * (∑ i ∈ T, g i ^ 2) +
        (∑ i ∈ T, g i ^ 2) * (∑ i ∈ T, f i ^ 2) -
        2 * ((∑ i ∈ T, f i * g i) * (∑ i ∈ T, f i * g i)) := by ring
    _ = _ := by
      rw [prodSum, prodSum, prodSum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring

theorem sharp_cross_bound :
    response S s x z ^ 2 ≤ energy S s x * cost S s z := by
  rw [response_as_pairing, cost_as_squares]
  have hy : energy S s x = ∑ p ∈ S, (-midpoint s x p) ^ 2 := by
    simp only [energy, neg_sq]
  rw [hy]
  have h := product_slack S (fun p => -midpoint s x p) (fun p => half s p * z p)
  have hn : 0 ≤ ∑ i ∈ S, ∑ j ∈ S,
      ((-midpoint s x i) * (half s j * z j) -
        (-midpoint s x j) * (half s i * z i)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith only [h, hn]

theorem attainable (h : ∀ p ∈ S, half s p * z p = -midpoint s x p) :
    response S s x z = energy S s x ∧ cost S s z = energy S s x := by
  rw [response_as_pairing, cost_as_squares]
  unfold energy
  constructor
  · apply Finset.sum_congr rfl
    intro p hp
    rw [h p hp]
    ring
  · apply Finset.sum_congr rfl
    intro p hp
    rw [h p hp, neg_sq]

-- In a strictly positive finite spectrum every mode has an inverse half shift.
def optimizer (p : ι × ι) : ℝ := -midpoint s x p / half s p

theorem optimizer_exact (hs : ∀ i, 0 < s i) :
    response S s x (optimizer s x) = energy S s x ∧
      cost S s (optimizer s x) = energy S s x := by
  apply attainable
  intro p _
  have h : half s p ≠ 0 := (mul_pos (hs p.1) (hs p.2)).ne'
  unfold optimizer
  field_simp

-- When u,v ≥ b/2 the required half shifts are already present in x.
-- Removing those pads first gives the literal probe with no inverse,
-- including at zero eigenvalues.
theorem padded_exact (w : ι × ι → ℝ)
    (hp : ∀ p ∈ S, x p = half s p * w p) :
    response S s x (fun p => shift s p * w p) = energy S s x ∧
      cost S s (fun p => shift s p * w p) = energy S s x := by
  apply attainable
  intro p h
  unfold midpoint
  rw [hp p h]
  ring

-- Scalar obstruction at a single evaluation point. The transfer-band
-- representation, evaluation bound and existence of this point must be
-- proved for the source separately. The induction is Bernoulli's inequality.
private theorem linear_growth (u : ℝ) (hu : 1 < u) (n : ℕ) :
    1 + (n : ℝ) * (u - 1) ≤ u ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    have h := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ u)
    have hsq := mul_nonneg (by positivity : 0 ≤ (n : ℝ)) (sq_nonneg (u - 1))
    nlinarith only [h, hsq]

theorem growth_separation {A C r B : ℝ} (hA : 0 < A) (hC : 0 ≤ C)
    (hB : 0 ≤ B) (hr : B < r) :
    ∃ n : ℕ, C * B ^ n < A * r ^ n := by
  rcases hB.eq_or_lt with h | hb
  · subst B
    exact ⟨1, by simpa using mul_pos hA hr⟩
  have hu : 1 < r / B := (one_lt_div hb).mpr hr
  have hd : 0 < A * (r / B - 1) := mul_pos hA (sub_pos.mpr hu)
  obtain ⟨n, hn⟩ := exists_nat_gt (C / (A * (r / B - 1)))
  have hn' := (div_lt_iff₀ hd).mp hn
  have hlin := mul_le_mul_of_nonneg_left (linear_growth (r / B) hu n) hA.le
  have hg : C < A * (r / B) ^ n := by nlinarith only [hn', hlin, hA, hC]
  rw [div_pow, ← mul_div_assoc] at hg
  exact ⟨n, (lt_div_iff₀ (pow_pos hb n)).mp hg⟩

-- Use A = |ψ(z)|, r = |h(z)| and C = C_z ‖v₀‖.
theorem no_bounded_evaluation_orbit {A C r B : ℝ}
    (hA : 0 < A) (hC : 0 ≤ C) (hB : 0 ≤ B) (hr : B < r) :
    ¬ ∀ n : ℕ, r ^ n * A ≤ C * B ^ n := by
  intro horbit
  obtain ⟨n, hn⟩ := growth_separation hA hC hB hr
  rw [mul_comm A] at hn
  exact (not_le_of_gt hn) (horbit n)

-- TG116 WT7–8. The tangent-line error is nonnegative pointwise.
-- Integrating with q the actual mean cancels the linear term.
theorem jensen_remainder {t q : ℝ} (ht : t < 1) (hq : q < 1) :
    t / (1 - t) - q / (1 - q) - (t - q) / (1 - q) ^ 2 =
      (t - q) ^ 2 / ((1 - t) * (1 - q) ^ 2) ∧
    0 ≤ (t - q) ^ 2 / ((1 - t) * (1 - q) ^ 2) := by
  have ht' := sub_pos.mpr ht
  have hq' := sub_pos.mpr hq
  constructor
  · field_simp [ht'.ne', hq'.ne']
    <;> ring
  · exact div_nonneg (sq_nonneg _) (mul_nonneg ht'.le (sq_nonneg _))

end
end DASHI.YM.P408.CrossTransport
