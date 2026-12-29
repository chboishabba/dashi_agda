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



/-! Cut 48: construct the cumulative partition, rather than assuming
its fibres. This is a mathematical real-valued observation. Finite
enclosures/entropy are an independent executable boundary. -/
section CumulativePartition
open MeasureTheory Set
noncomputable section

def cut : List ℝ → ℕ → ℝ
  | [], _ => 0
  | _ :: _, 0 => 0
  | w :: ws, n+1 => w + cut ws n

def chooseReal : List ℝ → ℝ → Option ℕ
  | [], _ => none
  | w :: ws, u =>
    if u < 0 then none
    else if u < w then some 0
    else (chooseReal ws (u-w)).map Nat.succ

theorem cut_nonnegative (ws : List ℝ) (h : ∀ w ∈ ws, 0 ≤ w) (i : ℕ) :
    0 ≤ cut ws i := by
  induction ws generalizing i with
  | nil => simp [cut]
  | cons w ws ih =>
    have hw : 0 ≤ w := h w (by simp)
    have ht : ∀ a ∈ ws, 0 ≤ a := fun a ha => h a (by simp [ha])
    cases i with
    | zero => simp [cut]
    | succ i => exact add_nonneg hw (ih ht i)

theorem cut_le_sum (ws : List ℝ) (h : ∀ w ∈ ws, 0 ≤ w) (i : ℕ) :
    cut ws i ≤ ws.sum := by
  induction ws generalizing i with
  | nil => simp [cut]
  | cons w ws ih =>
    have hw : 0 ≤ w := h w (by simp)
    have ht : ∀ a ∈ ws, 0 ≤ a := fun a ha => h a (by simp [ha])
    cases i with
    | zero =>
      simp only [cut, List.sum_cons]
      have hs : 0 ≤ ws.sum := List.sum_nonneg ht
      linarith
    | succ i =>
      simpa only [cut, List.sum_cons] using add_le_add_left (ih ht i) w

theorem cut_width (ws : List ℝ) (i : ℕ) (hi : i < ws.length) :
    cut ws (i+1) - cut ws i = ws[i] := by
  induction ws generalizing i with
  | nil => simp at hi
  | cons w ws ih =>
    cases i with
    | zero => simp [cut]
    | succ i =>
      have hi' : i < ws.length := by simpa using hi
      simp only [cut, List.getElem_cons_succ]
      linarith [ih i hi']

theorem chooseReal_fibre (ws : List ℝ) (h : ∀ w ∈ ws, 0 ≤ w)
    (i : ℕ) (u : ℝ) :
    chooseReal ws u = some i ↔
      i < ws.length ∧ cut ws i ≤ u ∧ u < cut ws (i+1) := by
  induction ws generalizing i u with
  | nil => simp [chooseReal]
  | cons w ws ih =>
    have hw : 0 ≤ w := h w (by simp)
    have ht : ∀ a ∈ ws, 0 ≤ a := fun a ha => h a (by simp [ha])
    cases i with
    | zero =>
      by_cases hn : u < 0
      · simp [chooseReal, cut, hn, not_le.mpr hn]
      · by_cases hl : u < w
        · simp [chooseReal, cut, hn, hl, le_of_not_gt hn]
        · simp [chooseReal, cut, hn, hl]
          cases he : chooseReal ws (u-w) <;> simp [he]
    | succ i =>
      have hlo := cut_nonnegative ws ht i
      by_cases hn : u < 0
      · simp only [chooseReal, if_pos hn, reduceCtorEq, List.length_cons, cut]
        constructor
        · intro hf; contradiction
        · rintro ⟨_, hl, _⟩; linarith
      · by_cases hl : u < w
        · simp only [chooseReal, if_neg hn, if_pos hl, reduceCtorEq,
            List.length_cons, cut]
          constructor
          · intro hf; contradiction
          · rintro ⟨_, hlow, _⟩; linarith
        · simp only [chooseReal, if_neg hn, if_neg hl, List.length_cons, cut]
          have hm : (chooseReal ws (u-w)).map Nat.succ = some (i+1) ↔
              chooseReal ws (u-w) = some i := by
            cases he : chooseReal ws (u-w) <;> simp [he]
          rw [hm, ih ht]
          constructor
          · rintro ⟨hlen, hlow, hhigh⟩
            exact ⟨by omega, by linarith, by linarith⟩
          · rintro ⟨hlen, hlow, hhigh⟩
            exact ⟨by omega, by linarith, by linarith⟩

theorem chooseReal_refusal (ws : List ℝ) (h : ∀ w ∈ ws, 0 ≤ w) (u : ℝ) :
    chooseReal ws u = none ↔ u < 0 ∨ ws.sum ≤ u := by
  induction ws generalizing u with
  | nil => simp [chooseReal]; linarith
  | cons w ws ih =>
    have hw : 0 ≤ w := h w (by simp)
    have ht : ∀ a ∈ ws, 0 ≤ a := fun a ha => h a (by simp [ha])
    have hs : 0 ≤ ws.sum := List.sum_nonneg ht
    by_cases hn : u < 0
    · simp [chooseReal, hn]
    · by_cases hl : u < w
      · simp [chooseReal, hn, hl, List.sum_cons]
        linarith
      · simp only [chooseReal, if_neg hn, if_neg hl, List.sum_cons]
        have hm : (chooseReal ws (u-w)).map Nat.succ = none ↔
            chooseReal ws (u-w) = none := by
          cases he : chooseReal ws (u-w) <;> simp [he]
        rw [hm, ih ht]
        constructor
        · rintro (hneg | hsum)
          · exfalso; linarith
          · exact Or.inr (by linarith)
        · rintro (hneg | hsum)
          · contradiction
          · exact Or.inr (by linarith)

theorem chooseReal_event_set (ws : List ℝ) (h : ∀ w ∈ ws, 0 ≤ w)
    (i : ℕ) (hi : i < ws.length) :
    {u | chooseReal ws u = some i} = Ico (cut ws i) (cut ws (i+1)) := by
  ext u
  simp only [Set.mem_setOf_eq, Set.mem_Ico, chooseReal_fibre ws h, hi, true_and]

theorem chooseReal_exact_mass (ws : List ℝ) (h : ∀ w ∈ ws, 0 ≤ w)
    (hnorm : ws.sum = 1) (i : ℕ) (hi : i < ws.length) :
    uniformUnit {u | chooseReal ws u = some i} = ENNReal.ofReal ws[i] := by
  rw [chooseReal_event_set ws h i hi,
    uniformUnit_interval _ _ (cut_nonnegative ws h i)
      ((cut_le_sum ws h (i+1)).trans_eq hnorm), cut_width ws i hi]

theorem normalized_no_refusal (ws : List ℝ) (h : ∀ w ∈ ws, 0 ≤ w)
    (hnorm : ws.sum = 1) {u : ℝ} (hu : u ∈ Ico (0:ℝ) 1) :
    ∃ i, chooseReal ws u = some i := by
  cases he : chooseReal ws u with
  | none =>
    rcases (chooseReal_refusal ws h u).mp he with hneg | hlarge
    · exact (not_lt_of_ge hu.1 hneg).elim
    · rw [hnorm] at hlarge
      exact (not_le_of_gt hu.2 hlarge).elim
  | some i => exact ⟨i, rfl⟩

#print axioms chooseReal_fibre
#print axioms chooseReal_exact_mass
#print axioms normalized_no_refusal
end
end CumulativePartition



-- Cut73: the native cylinder supplies an exact half-open interval of
-- integer root tickets. A uniform accepted root ticket pays its whole
-- leaf law; do not perform independent bounded rejection at each node.
section RootInterval

theorem root_interval_count (N lo w : ℕ) (h : lo+w ≤ N) :
    ((Finset.range N).filter (fun u => lo ≤ u ∧ u < lo+w)).card = w := by
  have he : (Finset.range N).filter (fun u => lo ≤ u ∧ u < lo+w) =
      Finset.Ico lo (lo+w) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [he, Nat.card_Ico]
  omega

-- Apply the EXISTING first-hit law once to the whole root ticket.
-- N valid integers among B equiprobable candidates, w in the leaf.
-- This is unconditional success mass; refusal remains an outcome.
theorem root_interval_first_hit (N B w : ℕ) (k : ℕ)
    (hN : 0 < N) (hNB : N ≤ B) :
    hitMass ((w : ℝ)/B) (1-(N : ℝ)/B) k =
      (1-(1-(N : ℝ)/B)^k) * ((w : ℝ)/N) := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  have hB : 0 < B := lt_of_lt_of_le hN hNB
  have hb : (B : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hB)
  have h := bounded_refusal_accounting ((w : ℝ)/B) (1-(N : ℝ)/B) k
  have he : 1-(1-(N : ℝ)/B) = (N : ℝ)/B := by ring
  rw [he] at h
  apply mul_left_cancel₀ (div_ne_zero hn hb)
  rw [h]
  field_simp [hn, hb] <;> ring

#print axioms root_interval_count
#print axioms root_interval_first_hit

-- Cut77: consume the exact same observer event, including its invalid
-- root tickets. This is the finite law side of the native route fibre,
-- not an assertion of Agda/Lean representation identity.
theorem root_observer_count {I : Type*} [DecidableEq I]
    (observe : ℕ → Option I) (p : I) (N B lo w : ℕ)
    (hNB : N ≤ B) (hEnd : lo+w ≤ N)
    (hEvent : ∀ u, observe u = some p ↔ lo ≤ u ∧ u < lo+w) :
    ((Finset.range B).filter (fun u => observe u = some p)).card = w := by
  have he : (Finset.range B).filter (fun u => observe u = some p) =
      (Finset.range N).filter (fun u => lo ≤ u ∧ u < lo+w) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_range, hEvent]
    omega
  rw [he, root_interval_count N lo w hEnd]

-- Input-derived common scaling cancels exactly. Only the actual
-- integer event count is used for the finite draw's one-hit mass.
theorem root_observer_scaled_first_hit {I : Type*} [DecidableEq I]
    (observe : ℕ → Option I) (p : I) (N B lo w k : ℕ)
    (S total leaf : ℝ)
    (hN : 0 < N) (hNB : N ≤ B) (hEnd : lo+w ≤ N)
    (hS : 0 < S) (hTotal : 0 < total)
    (hRoot : (N : ℝ) = S*total) (hLeaf : (w : ℝ) = S*leaf)
    (hEvent : ∀ u, observe u = some p ↔ lo ≤ u ∧ u < lo+w) :
    hitMass (((((Finset.range B).filter
      (fun u => observe u = some p)).card : ℕ) : ℝ)/B)
      (1-(N : ℝ)/B) k =
      (1-(1-(N : ℝ)/B)^k) * (leaf/total) := by
  rw [root_observer_count observe p N B lo w hNB hEnd hEvent,
    root_interval_first_hit N B w k hN hNB, hRoot, hLeaf]
  have he : S*leaf/(S*total) = leaf/total := by
    field_simp [ne_of_gt hS, ne_of_gt hTotal]
  rw [he]

#print axioms root_observer_count
#print axioms root_observer_scaled_first_hit

end RootInterval

end DASHI.ShorFiniteTicketMeasurementExact
