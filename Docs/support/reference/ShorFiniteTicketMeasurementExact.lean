import Mathlib.Probability.Distributions.Uniform
import Mathlib.Tactic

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
end DASHI.ShorFiniteTicketMeasurementExact
