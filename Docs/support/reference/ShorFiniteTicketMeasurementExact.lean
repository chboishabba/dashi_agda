import Mathlib.Probability.Distributions.Uniform
import Mathlib.Tactic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Map

/-!
Executable ticket selection for nonnegative integer weights. The explicit
random source is a uniform finite draw; a bounded sequence of fresh draws
can refuse. No claim that arbitrary complex Born probabilities are rational
or that this software sampler constitutes physical measurement.
-/
namespace DASHI.ShorFiniteTicketMeasurementExact

def pick : List ℕ → ℕ → Option ℕ
  | [], _ => none
  | c :: cs, u => if u < c then some 0 else (pick cs (u-c)).map Nat.succ

theorem pick_refusal (counts : List ℕ) (u : ℕ) :
    pick counts u = none ↔ counts.sum ≤ u := by
  induction counts generalizing u with
  | nil => simp [pick]
  | cons c cs ih =>
    by_cases h : u < c
    · simp [pick, h]
      omega
    · simp only [pick, if_neg h, List.sum_cons]
      cases hp : pick cs (u-c) with
      | none =>
        have h' := (ih (u-c)).mp hp
        simp
        omega
      | some j =>
        have h' : ¬ cs.sum ≤ u-c := by
          intro hj
          have := (ih (u-c)).mpr hj
          rw [hp] at this
          contradiction
        simp
        omega

-- Actual finite randomness law, not a free supported selector.
noncomputable def attempt (radix : ℕ) (counts : List ℕ) : PMF (Option ℕ) :=
  (PMF.uniformOfFintype (Fin (radix+1))).map (fun u => pick counts u.val)

theorem attempt_fiber (radix : ℕ) (counts : List ℕ) (out : Option ℕ) :
    attempt radix counts out =
      ∑ u : Fin (radix+1), if out = pick counts u.val
        then ((radix+1 : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
  classical
  rw [attempt, PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fin]

-- A replayable bounded independent-tape interpretation of the sampler.
def replay (counts : List ℕ) : List ℕ → Option ℕ
  | [] => none
  | u :: us => match pick counts u with
    | none => replay counts us
    | some j => some j

theorem replay_refusal (counts : List ℕ) (tape : List ℕ) :
    replay counts tape = none ↔ ∀ u ∈ tape, counts.sum ≤ u := by
  induction tape with
  | nil => simp [replay]
  | cons u us ih =>
    cases h : pick counts u with
    | none =>
      have hu := (pick_refusal counts u).mp h
      simp [replay, h, ih, hu]
    | some j =>
      have hu : ¬ counts.sum ≤ u := by
        intro hle
        have hh := (pick_refusal counts u).mpr hle
        rw [h] at hh
        contradiction
      simp [replay, h, hu]

-- Independent attempts have refusal mass r. A fixed outcome has
-- one-attempt mass p, so a bounded first-hit law is the geometric sum.
def hitMass (p r : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => p + r * hitMass p r n

theorem bounded_refusal_accounting (p r : ℝ) (n : ℕ) :
    (1-r) * hitMass p r n = p * (1-r^n) := by
  induction n with
  | zero => simp [hitMass]
  | succ n ih =>
    rw [hitMass, pow_succ]
    calc
      (1-r) * (p + r * hitMass p r n) =
          (1-r)*p + r*((1-r)*hitMass p r n) := by ring
      _ = _ := by rw [ih]; ring

theorem conditional_accepted_mass (p r : ℝ) (n : ℕ)
    (h₁ : 1-r ≠ 0) (h₂ : 1-r^n ≠ 0) :
    hitMass p r n / (1-r^n) = p / (1-r) := by
  apply (div_eq_div_iff h₂ h₁).2
  simpa only [mul_comm (hitMass p r n) (1-r)] using bounded_refusal_accounting p r n

#print axioms pick_refusal
#print axioms attempt_fiber
#print axioms replay_refusal
#print axioms conditional_accepted_mass


-- Exact half-open intervals for arbitrary real-valued cumulative cuts.
-- This uses the genuine uniform measure on [0,1), not finite rational
-- tickets masquerading as a sampler for irrational probabilities.
section RealInterval
open MeasureTheory Set
open scoped ENNReal

noncomputable def uniformUnit : Measure ℝ :=
  volume.restrict (Ico 0 1)

theorem uniformUnit_total : uniformUnit Set.univ = 1 := by
  rw [uniformUnit, Measure.restrict_apply MeasurableSet.univ]
  simp [Real.volume_Ico]

theorem uniformUnit_interval (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1) :
    uniformUnit (Ico a b) = ENNReal.ofReal (b-a) := by
  rw [uniformUnit, Measure.restrict_apply measurableSet_Ico]
  have hsub : Ico a b ⊆ Ico (0:ℝ) 1 := by
    intro x hx
    exact ⟨ha.trans hx.1, hx.2.trans_le hb⟩
  rw [Set.inter_eq_left.mpr hsub, Real.volume_Ico]

-- An independently supplied cumulative partition, with its actual
-- interval fibres, realizes the given finite probability law.
theorem interval_observation (I : Type*) [MeasurableSpace I]
    (observe : ℝ → I) (hm : Measurable observe)
    (lo hi : I → ℝ)
    (hlo : ∀ i, 0 ≤ lo i) (hhi : ∀ i, hi i ≤ 1)
    (hs : ∀ i, MeasurableSet ({i} : Set I))
    (fibres : ∀ i, (observe ⁻¹' {i}) ∩ Ico (0:ℝ) 1 = Ico (lo i) (hi i))
    (i : I) :
    uniformUnit.map observe {i} = ENNReal.ofReal (hi i-lo i) := by
  rw [Measure.map_apply hm (hs i), uniformUnit,
    Measure.restrict_apply (hm (hs i)), fibres i, Real.volume_Ico]

-- Each length-2^-b dyadic cell can be admitted only if wholly
-- contained in a single outcome interval. A straddling cell refuses.
-- The ambiguous mass at any one boundary is bounded by one cell.
theorem crossing_cell_width (a b c : ℝ) (h : 0 ≤ c)
    (ha : a ≤ b) (hb : b ≤ a+c) :
    b-a ≤ c := by linarith

theorem total_boundary_budget (B : ℕ) (width : ℝ)
    (h : 0 ≤ width) (mass : Fin B → ℝ)
    (bound : ∀ i, mass i ≤ width) :
    (∑ i, mass i) ≤ B * width := by
  calc
    (∑ i, mass i) ≤ ∑ _ : Fin B, width :=
      Finset.sum_le_sum (fun i _ => bound i)
    _ = B * width := by simp

#print axioms uniformUnit_interval
#print axioms interval_observation
#print axioms total_boundary_budget
end RealInterval

end DASHI.ShorFiniteTicketMeasurementExact
