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

/-!
TG172. Johl Brown / DASHI, ChatGPT-assisted. Extension of TG152 MV1,
Docs/physics/YMClayP408MidpointVirial20261214.md at a1be2302e.
At fixed pins integrate in the middle slice z with raw Haar measure.
The new algebra uses the product rule on div(H ∇(BC)). The geometric
product rule, vanishing integral on the compact group, and conditional
mean of w are analytical steps. Both possible defects are kept below.
The entries are real, or real and imaginary coordinates taken separately.
-/
namespace DASHI.YM.P408.CrossTransport.Virial

noncomputable section

-- All contractions use the same mark Hessian H. left₂ and right₂
-- are H:Hess B and H:Hess C. left₁ and right₁ contract div H with
-- ∇B and ∇C. mixed is H[∇B,∇C]. drift contracts div H with s,
-- motion with E[w|z,pins], curvature is H:E[J|z,pins].
structure Slice where
  B : ℝ
  C : ℝ
  left₂ : ℝ
  right₂ : ℝ
  left₁ : ℝ
  right₁ : ℝ
  mixed : ℝ
  drift : ℝ
  motion : ℝ
  curvature : ℝ

def divergence (x : Slice) : ℝ :=
  2 * x.mixed + x.C * (x.left₂ + x.left₁) + x.B * (x.right₂ + x.right₁)

def scoreError (β : ℝ) (x : Slice) : ℝ :=
  β * x.B * x.C * (x.motion + x.drift) - x.C * x.left₁ - x.B * x.right₁

-- Both numerators include 2β²BC. The magnetic term and the two
-- Taylor remainders are unchanged. No division by either arc.
def original (β : ℝ) (x : Slice) : ℝ :=
  -2 * x.mixed - β * x.B * x.C * (x.motion + x.curvature)

def separated (β : ℝ) (x : Slice) : ℝ :=
  x.C * x.left₂ + x.B * x.right₂ + β * x.B * x.C * (x.drift - x.curvature)

theorem pointwise_balance (β : ℝ) (x : Slice) :
    separated β x - original β x = divergence x + scoreError β x := by
  unfold separated original divergence scoreError
  ring

variable {Z : Type*} (I : (Z → ℝ) →ₗ[ℝ] ℝ) (β : ℝ) (x : Z → Slice)

-- A finite quadrature need not annihilate the divergence. Its error
-- is signed and must be propagated through both reflected copies.
theorem integrated_balance :
    I (separated β ∘ x) - I (original β ∘ x) =
      I (divergence ∘ x) + I (scoreError β ∘ x) := by
  rw [← map_sub, ← map_add]
  apply congrArg I
  funext z
  exact pointwise_balance β (x z)

theorem cancel_motion (hdiv : I (divergence ∘ x) = 0)
    (hscore : ∀ z, scoreError β (x z) = 0) :
    I (separated β ∘ x) = I (original β ∘ x) := by
  have hz : scoreError β ∘ x = 0 := funext hscore
  apply sub_eq_zero.mp
  rw [integrated_balance, hdiv, hz, map_zero, add_zero]

-- M, L, R below are already integrated and padded. M includes the
-- unchanged terms and local correction, L and R the two Hessians.
-- d includes both defects with the same normalization. This expansion
-- allows distinct marks on the two copies, including unequal pads.
def gramEntry (m l r m' l' r' : ℝ) : ℝ :=
  m * m' + l * l' + r * r' + m * l' + l * m' + m * r' + r * m' +
    l * r' + r * l'

theorem reflected_balance {P : Type*} (pins : Finset P)
    (weight m l r d m' l' r' d' : P → ℝ) :
    (∑ p ∈ pins, weight p * (m p + l p + r p - d p) *
      (m' p + l' p + r' p - d' p)) =
    ∑ p ∈ pins, weight p * (gramEntry (m p) (l p) (r p) (m' p) (l' p) (r' p)
      - d p * (m' p + l' p + r' p) - d' p * (m p + l p + r p) + d p * d' p) := by
  apply Finset.sum_congr rfl
  intro p _
  unfold gramEntry
  ring

end
end DASHI.YM.P408.CrossTransport.Virial

/-!
TG172. Finite matched thermal and direct coordinates, continuing MV1 above.
J is the centered insertion, Y the acceleration, Z the centered purity score.
The three vectors must include the same square root of the probability
weight. Orthogonality of Y and Z must be established on that law.
-/
namespace DASHI.YM.P408.CrossTransport.Matched

variable {ι : Type*} (S : Finset ι) (J Y Z : ι → ℝ) {E v D cov : ℝ}

theorem determinant_squares
    (hy : (∑ i ∈ S, Y i ^ 2) = E) (hz : (∑ i ∈ S, Z i ^ 2) = v)
    (hd : (∑ i ∈ S, J i * Y i) = D) (hc : (∑ i ∈ S, J i * Z i) = cov)
    (ho : (∑ i ∈ S, Y i * Z i) = 0) :
    (∑ i ∈ S, (E * v * J i - D * v * Y i - cov * E * Z i) ^ 2) =
    E * v * (E * v * (∑ i ∈ S, J i ^ 2) - v * D ^ 2 - E * cov ^ 2) := by
  calc
    _ = ∑ i ∈ S, ((E * v) ^ 2 * J i ^ 2 + (D * v) ^ 2 * Y i ^ 2 +
        (cov * E) ^ 2 * Z i ^ 2 - (2 * E * D * v ^ 2) * (J i * Y i) -
        (2 * E ^ 2 * cov * v) * (J i * Z i) +
        (2 * D * v * cov * E) * (Y i * Z i)) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hy, hz, hd, hc, ho]
      ring

theorem determinant_nonneg
    (hy : (∑ i ∈ S, Y i ^ 2) = E) (hz : (∑ i ∈ S, Z i ^ 2) = v)
    (hd : (∑ i ∈ S, J i * Y i) = D) (hc : (∑ i ∈ S, J i * Z i) = cov)
    (ho : (∑ i ∈ S, Y i * Z i) = 0) (he : 0 < E) (hv : 0 < v) :
    0 ≤ E * v * (∑ i ∈ S, J i ^ 2) - v * D ^ 2 - E * cov ^ 2 := by
  have h := (determinant_squares S J Y Z hy hz hd hc ho).symm
  have hn : 0 ≤ E * v * (E * v * (∑ i ∈ S, J i ^ 2) - v * D ^ 2 - E * cov ^ 2) := by
    rw [h]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_contra! hneg
  exact (not_lt_of_ge hn) (mul_neg_of_pos_of_neg (mul_pos he hv) hneg)

end DASHI.YM.P408.CrossTransport.Matched

namespace DASHI.YM.P408.ElectricCut

-- TG173 EC3. Signed placement errors in the common Hilbert space.
variable {V : Type*} [NormedAddCommGroup V]

theorem placement (x y x' y' : V) (a b : ℝ)
    (hx : ‖x - x'‖ ≤ a) (hy : ‖y - y'‖ ≤ b) :
    ‖(x - y) - (x' - y')‖ ≤ a + b := by
  rw [show x - y - (x' - y') = (x - x') - (y - y') by abel]
  exact (norm_sub_le _ _).trans (add_le_add hx hy)

theorem acceleration (x y z x' y' z' : V) (a : ℝ)
    (hx : ‖x - x'‖ ≤ a) (hy : ‖y - y'‖ ≤ a) (hz : ‖z - z'‖ ≤ a) :
    ‖((x - y) - (y - z)) - ((x' - y') - (y' - z'))‖ ≤ 4 * a := by
  have h := placement _ _ _ _ _ _ (placement _ _ _ _ _ _ hx hy)
    (placement _ _ _ _ _ _ hy hz)
  exact h.trans (by linarith)

theorem signed_reserve (x y x' y' : V) (a k : ℝ) (hk : 0 ≤ k)
    (hx : ‖x - x'‖ ≤ 2 * a) (hy : ‖y - y'‖ ≤ 4 * a)
    (h : k * (‖x'‖ + 2 * a) + 4 * a ≤ ‖y'‖) :
    k * ‖x‖ ≤ ‖y‖ := by
  have ux : ‖x‖ ≤ ‖x'‖ + 2 * a := by
    linarith [norm_sub_norm_le x x']
  have uy := norm_sub_norm_le y' y
  rw [norm_sub_rev y' y] at uy
  linarith [mul_le_mul_of_nonneg_left ux hk]

end DASHI.YM.P408.ElectricCut

namespace DASHI.YM.P408.ElectricVisits

-- TG179 EV5. First hit with ordered multiplication, no commutativity.
variable {R : Type*} [Ring R]

def firstHit (k r : R) : ℕ → R
  | 0 => 0
  | n+1 => (k-r) * k^n + r * firstHit k r n

theorem firstHit_eq (k r : R) (n : ℕ) :
    firstHit k r n = k^n - r^n := by
  induction n with
  | zero => simp [firstHit]
  | succ n ih =>
    rw [firstHit, ih, pow_succ' k, pow_succ' r]
    noncomm_ring

-- EV5, opposite orders are distinct.
theorem successive (k r s : R) (n : ℕ) :
    firstHit k s n * firstHit k r n =
    k^n * k^n - s^n * k^n - k^n * r^n + s^n * r^n := by
  rw [firstHit_eq, firstHit_eq]
  noncomm_ring

-- EV4 thermal comparison before summing the squared overlaps.
theorem resonance_weight (t z c : ℝ) (ht : 0 ≤ t) (hz : 0 ≤ z)
    (hc : t*z ≤ c) (i j : ℕ) :
    t^i * (z^i * c^j) ≤ c^(i+j) := by
  have h := mul_nonneg ht hz
  rw [← mul_assoc, ← mul_pow, pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h hc i)
    (pow_nonneg (h.trans hc) j)

end DASHI.YM.P408.ElectricVisits
