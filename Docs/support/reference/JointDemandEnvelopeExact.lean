import CostedRecoveryJointDemandExact
import Mathlib

/-! Shared finite resource geometry. The density envelope is the least
pointwise common-law candidate; the consumer kernel is the least
semantic partition. Neither is an acquisition-cost theorem. -/
namespace DASHI.JointDemandEnvelopeExact
open DASHI.CostedRecoveryJointDemandExact
open scoped BigOperators

section Envelope
variable {X C : Type*} [Fintype X] [Fintype C]

-- An explicit envelope with an attaining ensemble at every coordinate.
-- This avoids replacing a finite maximum by an uncharged search.
structure Envelope (nu : C → X → ℝ) (alpha : C → ℝ)
    (e : X → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ e x
  upper : ∀ c x, alpha c * nu c x ≤ e x
  attained : ∀ x, ∃ c, e x = alpha c * nu c x

theorem envelope_le (nu : C → X → ℝ) (alpha : C → ℝ)
    (e mu : X → ℝ) (he : Envelope nu alpha e)
    (hd : ∀ c x, alpha c * nu c x ≤ mu x) :
    ∀ x, e x ≤ mu x := by
  intro x
  obtain ⟨c,hc⟩ := he.attained x
  rw [hc]
  exact hd c x

-- Exact feasibility criterion. Fill slack with any declared normalized
-- law rho; no hidden normalization or loss of a required density.
theorem common_law_iff (nu : C → X → ℝ) (alpha : C → ℝ)
    (e rho : X → ℝ) (he : Envelope nu alpha e)
    (hr : ∀ x, 0 ≤ rho x) (hr1 : (∑ x, rho x) = 1) :
    (∃ mu : X → ℝ, (∀ x, 0 ≤ mu x) ∧ (∑ x, mu x) = 1 ∧
      (∀ c x, alpha c * nu c x ≤ mu x)) ↔ (∑ x, e x) ≤ 1 := by
  constructor
  · rintro ⟨mu,hm,hn,hd⟩
    calc
      (∑ x, e x) ≤ ∑ x, mu x :=
        Finset.sum_le_sum fun x _ => envelope_le nu alpha e mu he hd x
      _ = 1 := hn
  · intro h
    let slack := 1 - ∑ x, e x
    have hs : 0 ≤ slack := sub_nonneg.mpr h
    let mu := fun x => e x + slack * rho x
    refine ⟨mu, ?_, ?_, ?_⟩
    · intro x
      exact add_nonneg (he.nonneg x) (mul_nonneg hs (hr x))
    · change (∑ x, (e x + slack * rho x)) = 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hr1, mul_one]
      dsimp [slack]
      ring
    · intro c x
      exact (he.upper c x).trans (le_add_of_nonneg_right (mul_nonneg hs (hr x)))

-- If all ensemble laws are the same, unit weights do not pay a
-- mixture penalty. If their supports are disjoint the envelope instead
-- has total mass equal to the sum of weights.
theorem same_law_envelope [Nonempty C] (rho : X → ℝ)
    (hr : ∀ x, 0 ≤ rho x) :
    Envelope (fun _ : C => rho) (fun _ => 1) rho := by
  refine ⟨hr, ?_, ?_⟩
  · intro c x
    simp
  · intro x
    obtain ⟨c⟩ := ‹Nonempty C›
    exact ⟨c, by simp⟩

theorem envelope_demands (nu : C → X → ℝ) (alpha demand : C → ℝ)
    (e rho : X → ℝ) (J : C → X → ℝ) (clock : X → ℝ) (B : ℝ)
    (he : Envelope nu alpha e) (hr : ∀ x, 0 ≤ rho x)
    (hr1 : (∑ x, rho x) = 1) (mass : (∑ x, e x) ≤ 1)
    (ha : ∀ c, 0 ≤ alpha c) (hj : ∀ c x, 0 ≤ J c x)
    (localDemand : ∀ c, demand c ≤ expected (nu c) (J c))
    (budget : ∀ x, (∑ c, J c x) ≤ clock x)
    (bound : ∀ x, clock x ≤ B) :
    (∑ c, alpha c * demand c) ≤ B := by
  obtain ⟨mu,hm,hn,hd⟩ := (common_law_iff nu alpha e rho he hr hr1).2 mass
  exact (dominated_demands mu nu alpha demand J clock hm ha hj hd localDemand budget).trans
    (expected_le_clock mu clock B hm hn bound)
end Envelope

section Kernel
variable {X Z T Y : Type*}

-- Relative to actual side information, the only necessary distinctions
-- are pairs on the same side-information fibre with different output.
def sufficient (E : Finset X) (z : X → Z) (r : X → T) (y : X → Y) : Prop :=
  ∀ a ∈ E, ∀ b ∈ E, z a = z b → r a = r b → y a = y b

theorem decoder_iff_sufficient (E : Finset X) (z : X → Z)
    (r : X → T) (y : X → Y) (defaultValue : Y) :
    (∃ decode : Z → T → Y, ∀ x ∈ E, decode (z x) (r x) = y x) ↔
      sufficient E z r y := by
  classical
  constructor
  · rintro ⟨decode,hd⟩ a ha b hb hz hr
    rw [← hd a ha, ← hd b hb, hz, hr]
  · intro hs
    let decode : Z → T → Y := fun u v =>
      if h : ∃ x, x ∈ E ∧ z x = u ∧ r x = v
      then y (Classical.choose h) else defaultValue
    refine ⟨decode, ?_⟩
    intro x hx
    have h : ∃ a, a ∈ E ∧ z a = z x ∧ r a = r x := ⟨x,hx,rfl,rfl⟩
    have hp := Classical.choose_spec h
    change (if h' : ∃ a, a ∈ E ∧ z a = z x ∧ r a = r x
      then y (Classical.choose h') else defaultValue) = y x
    rw [dif_pos h]
    exact hs _ hp.1 x hx hp.2.1 hp.2.2

-- The joint consumer is one vector. Counting each coordinate separately
-- is not a lower bound on joint representation cardinality.
theorem joint_sufficient_iff {I : Type*} (E : Finset X)
    (z : X → Z) (r : X → T) (y : I → X → Y) :
    sufficient E z r (fun x i => y i x) ↔ ∀ i, sufficient E z r (y i) := by
  constructor
  · intro h i a ha b hb hz hr
    exact congrFun (h a ha b hb hz hr) i
  · intro h a ha b hb hz hr
    funext i
    exact h i a ha b hb hz hr

-- On a fixed side-information fibre, the joint output itself attains
-- the minimum number of receipt labels. Existence is mathematical;
-- decoding/acquisition time is NOT bounded by this construction.
theorem joint_minimum {I : Type*} [Fintype I] [DecidableEq Y]
    [DecidableEq T] (E : Finset X) (z : X → Z) (r : X → T)
    (y : I → X → Y) (z0 : Z)
    (hz : ∀ x ∈ E, z x = z0) (defaultValue : Y)
    (hs : ∀ i, sufficient E z r (y i)) :
    (E.image (fun x i => y i x)).card ≤ (E.image r).card := by
  classical
  obtain ⟨decode,hd⟩ := (decoder_iff_sufficient E z r
    (fun x i => y i x) (fun _ => defaultValue)).2
      ((joint_sufficient_iff E z r y).2 hs)
  exact decoder_fibre_capacity E z r (fun x i => y i x) decode z0 hz hd

end Kernel

#print axioms common_law_iff
#print axioms envelope_demands
#print axioms decoder_iff_sufficient
#print axioms joint_minimum


section Overlap
variable {X C : Type*} [Fintype X] [Fintype C]

-- Exact unnormalized envelope bound. Scaling by total envelope mass
-- is not an arbitrary mixture penalty: it uses the least dominating
-- measure. No sum of distinct input costs is charged to one execution.
theorem envelope_mass_bound (nu : C → X → ℝ) (alpha demand : C → ℝ)
    (e : X → ℝ) (J : C → X → ℝ) (clock : X → ℝ) (B : ℝ)
    (he : Envelope nu alpha e)
    (ha : ∀ c, 0 ≤ alpha c) (hj : ∀ c x, 0 ≤ J c x)
    (localDemand : ∀ c, demand c ≤ expected (nu c) (J c))
    (budget : ∀ x, (∑ c, J c x) ≤ clock x)
    (bound : ∀ x, clock x ≤ B) :
    (∑ c, alpha c * demand c) ≤ (∑ x, e x) * B := by
  calc
    (∑ c, alpha c * demand c) ≤ expected e clock :=
      dominated_demands e nu alpha demand J clock he.nonneg ha hj he.upper localDemand budget
    _ ≤ ∑ x, e x * B :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (bound x) (he.nonneg x)
    _ = (∑ x, e x) * B := by rw [Finset.sum_mul]

theorem overlap_lower_bound (nu : C → X → ℝ) (alpha demand : C → ℝ)
    (e : X → ℝ) (J : C → X → ℝ) (clock : X → ℝ) (B : ℝ)
    (he : Envelope nu alpha e) (hp : 0 < ∑ x, e x)
    (ha : ∀ c, 0 ≤ alpha c) (hj : ∀ c x, 0 ≤ J c x)
    (localDemand : ∀ c, demand c ≤ expected (nu c) (J c))
    (budget : ∀ x, (∑ c, J c x) ≤ clock x)
    (bound : ∀ x, clock x ≤ B) :
    (∑ c, alpha c * demand c) / (∑ x, e x) ≤ B := by
  apply (div_le_iff₀ hp).2
  simpa only [mul_comm B (∑ x, e x)] using
    envelope_mass_bound nu alpha demand e J clock B he ha hj localDemand budget bound
end Overlap

#print axioms envelope_mass_bound
#print axioms overlap_lower_bound

end DASHI.JointDemandEnvelopeExact
