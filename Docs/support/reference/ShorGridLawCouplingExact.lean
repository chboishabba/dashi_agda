import ShorCertifiedIntervalObservationExact
import Mathlib

/-!
The same mathematical uniform-real input and the same finite grid law
from Cut50. No new sampler, no empirical entropy, no physical hardware
receipt. All accepted output mass is a subset of the original event.
-/
namespace DASHI.ShorGridLawCouplingExact
open MeasureTheory Set
open DASHI.ShorFiniteTicketMeasurementExact
open DASHI.ShorCertifiedIntervalObservationExact
open scoped ENNReal BigOperators

noncomputable def cell {d : ℕ} (k : Fin d) : Set ℝ :=
  Ico (gridLo d k.val : ℝ) (gridHi d k.val : ℝ)

theorem cell_subset {d : ℕ} (hd : 0 < d) (k : Fin d) :
    cell k ⊆ Ico (0:ℝ) 1 := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hl : 0 ≤ (gridLo d k.val : ℝ) := by
    simp only [gridLo, Rat.cast_div, Rat.cast_natCast]
    positivity
  have hh : (gridHi d k.val : ℝ) ≤ 1 := by
    simp only [gridHi, Rat.cast_div, Rat.cast_natCast]
    apply (div_le_iff₀ hd').2
    rw [one_mul]
    exact_mod_cast Nat.succ_le_of_lt k.isLt
  exact fun _ hu => ⟨hl.trans hu.1, hu.2.trans_le hh⟩

theorem cellAt_eq {d : ℕ} (hd : 0 < d) (k : Fin d) (u : ℝ)
    (hu : u ∈ cell k) : cellAt d u = k.val := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hunit := cell_subset hd k hu
  have hp : 0 ≤ u * (d : ℝ) := mul_nonneg hunit.1 hd'.le
  apply (Nat.floor_eq_iff hp).2
  have hl := hu.1
  have hh := hu.2
  change (gridLo d k.val : ℝ) ≤ u at hl
  change u < (gridHi d k.val : ℝ) at hh
  simp only [gridLo, Rat.cast_div, Rat.cast_natCast] at hl
  simp only [gridHi, Rat.cast_div, Rat.cast_natCast, Nat.cast_add, Nat.cast_one] at hh
  exact ⟨(div_le_iff₀ hd').1 hl, (lt_div_iff₀ hd').1 hh⟩

theorem cell_disjoint {d : ℕ} (hd : 0 < d) {k j : Fin d} (hne : k ≠ j) :
    Disjoint (cell k) (cell j) := by
  apply Set.disjoint_left.2
  intro u hk hj
  exact hne (Fin.ext ((cellAt_eq hd k u hk).symm.trans (cellAt_eq hd j u hj)))

theorem cell_measure {d : ℕ} (hd : 0 < d) (k : Fin d) :
    uniformUnit (cell k) = (d : ℝ≥0∞)⁻¹ := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hl : 0 ≤ (gridLo d k.val : ℝ) := by
    simp only [gridLo, Rat.cast_div, Rat.cast_natCast]
    positivity
  have hh : (gridHi d k.val : ℝ) ≤ 1 := by
    simp only [gridHi, Rat.cast_div, Rat.cast_natCast]
    apply (div_le_iff₀ hd').2
    rw [one_mul]
    exact_mod_cast Nat.succ_le_of_lt k.isLt
  rw [cell, uniformUnit_interval _ _ hl hh, gridWidth d hd k, one_div,
    ENNReal.ofReal_inv_of_pos hd']
  simp

noncomputable def event (n : ℕ) (b : Cuts) (d : ℕ) (out : Option ℕ) : Set ℝ :=
  {u | u ∈ Ico (0:ℝ) 1 ∧ observeAt n b d (cellAt d u) = out}

noncomputable def eventCell (n : ℕ) (b : Cuts) (d : ℕ) (out : Option ℕ)
    (k : Fin d) : Set ℝ :=
  if gridObserve n b d k = out then cell k else ∅

theorem event_union (n : ℕ) (b : Cuts) (d : ℕ) (hd : 0 < d) (out : Option ℕ) :
    event n b d out = ⋃ k ∈ (Finset.univ : Finset (Fin d)), eventCell n b d out k := by
  ext u
  constructor
  · intro hu
    obtain ⟨hunit, hout⟩ := hu
    obtain ⟨k,hk,hcell⟩ := cellAt_spec d hd u hunit
    have he : gridObserve n b d k = out := by
      simpa [gridObserve, observeAt, hk] using hout
    exact Set.mem_iUnion.2 ⟨k,Set.mem_iUnion.2 ⟨Finset.mem_univ _,by simpa [eventCell,he,cell] using hcell⟩⟩
  · intro hu
    obtain ⟨k,hk⟩ := Set.mem_iUnion.1 hu
    obtain ⟨_,hm⟩ := Set.mem_iUnion.1 hk
    by_cases he : gridObserve n b d k = out
    · have hc : u ∈ cell k := by simpa [eventCell,he] using hm
      refine ⟨cell_subset hd k hc, ?_⟩
      rw [cellAt_eq hd k u hc]
      exact he
    · simp [eventCell,he] at hm

theorem event_measure (n : ℕ) (b : Cuts) (d : ℕ) [NeZero d] (out : Option ℕ) :
    uniformUnit (event n b d out) = gridLaw n b d out := by
  classical
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  rw [event_union n b d hd out, gridLaw_exact]
  rw [measure_biUnion_finset]
  · apply Finset.sum_congr rfl
    intro k _
    by_cases he : gridObserve n b d k = out
    · simp [eventCell,he,he.symm,cell_measure hd k]
    · have hn : out ≠ gridObserve n b d k := Ne.symm he
      simp [eventCell,he,hn]
  · intro k _ j _ hne
    by_cases hk : gridObserve n b d k = out
    · by_cases hj : gridObserve n b d j = out
      · simpa [eventCell,hk,hj] using cell_disjoint hd hne
      · simp [eventCell,hj]
    · simp [eventCell,hk]
  · intro k _
    by_cases hk : gridObserve n b d k = out
    · simp [eventCell,hk,cell,measurableSet_Ico]
    · simp [eventCell,hk]

theorem refusal_law_bound (ws : List ℝ) (hw : ∀ w ∈ ws, 0 ≤ w)
    (hn : ws.sum = 1) (b : Cuts) (eps : ℝ) (hc : Certified ws b eps)
    (d : ℕ) [NeZero d] :
    gridLaw ws.length b d none ≤
      ENNReal.ofReal (2*(ws.length+1 : ℕ)*(eps+1/(d : ℝ))) := by
  rw [← event_measure]
  exact refusal_measure_bound ws hw hn b eps hc d (Nat.pos_of_ne_zero (NeZero.ne d))

-- Pointwise accepted events cannot produce more mass than the
-- original Born interval. Refusal is not silently renormalized.
theorem accepted_event_subset (ws : List ℝ) (hw : ∀ w ∈ ws, 0 ≤ w)
    (b : Cuts) (eps : ℝ) (hc : Certified ws b eps)
    (d : ℕ) (hd : 0 < d) (i : ℕ) :
    event ws.length b d (some i) ⊆ {u | chooseReal ws u = some i} := by
  intro u hu
  obtain ⟨hunit,hout⟩ := hu
  obtain ⟨k,hk,hcell⟩ := cellAt_spec d hd u hunit
  have he : observe ws.length b (gridLo d k.val) (gridHi d k.val) = some i := by
    simpa [observeAt,hk] using hout
  exact accepted_sound ws hw b eps hc _ _ i he u hcell

theorem accepted_mass_le (ws : List ℝ) (hw : ∀ w ∈ ws, 0 ≤ w)
    (hn : ws.sum = 1) (b : Cuts) (eps : ℝ) (hc : Certified ws b eps)
    (d : ℕ) [NeZero d] (i : ℕ) (hi : i < ws.length) :
    gridLaw ws.length b d (some i) ≤ ENNReal.ofReal ws[i] := by
  rw [← event_measure, ← chooseReal_exact_mass ws hw hn i hi]
  exact measure_mono (accepted_event_subset ws hw b eps hc d (Nat.pos_of_ne_zero (NeZero.ne d)) i)

#print axioms event_measure
#print axioms refusal_law_bound
#print axioms accepted_mass_le


-- Every original event not accepted by the grid belongs to its
-- refusal event, rather than being assigned to a different outcome.
theorem ideal_subset_accepted_or_refused (ws : List ℝ)
    (hw : ∀ w ∈ ws, 0 ≤ w) (hn : ws.sum = 1)
    (b : Cuts) (eps : ℝ) (hc : Certified ws b eps)
    (d : ℕ) (hd : 0 < d) (i : ℕ) :
    {u | chooseReal ws u = some i} ⊆
      event ws.length b d (some i) ∪ event ws.length b d none := by
  intro u hi
  have hf := (chooseReal_fibre ws hw i u).1 hi
  have hu : u ∈ Ico (0:ℝ) 1 :=
    ⟨(cut_nonnegative ws hw i).trans hf.2.1,
      hf.2.2.trans_le ((cut_le_sum ws hw (i+1)).trans_eq hn)⟩
  cases he : observeAt ws.length b d (cellAt d u) with
  | none => exact Or.inr ⟨hu,he⟩
  | some j =>
    have hmem : u ∈ event ws.length b d (some j) := ⟨hu,he⟩
    have hj := accepted_event_subset ws hw b eps hc d hd j hmem
    have hij : i = j := Option.some.inj (hi.symm.trans hj)
    subst j
    exact Or.inl hmem

theorem ideal_mass_le_grid_plus_refusal (ws : List ℝ)
    (hw : ∀ w ∈ ws, 0 ≤ w) (hn : ws.sum = 1)
    (b : Cuts) (eps : ℝ) (hc : Certified ws b eps)
    (d : ℕ) [NeZero d] (i : ℕ) (hi : i < ws.length) :
    ENNReal.ofReal ws[i] ≤ gridLaw ws.length b d (some i) +
      gridLaw ws.length b d none := by
  rw [← chooseReal_exact_mass ws hw hn i hi,
    ← event_measure ws.length b d (some i), ← event_measure ws.length b d none]
  exact (measure_mono (ideal_subset_accepted_or_refused ws hw hn b eps hc d
    (Nat.pos_of_ne_zero (NeZero.ne d)) i)).trans (measure_union_le _ _)

-- Literal candidate-visit metering for the original rational scan.
-- Each visited candidate has a declared budget of two comparisons.
-- This is not a bit-operation or wall-clock claim.
def scanMeter (b : Cuts) (l h : ℚ) : List ℕ → Option ℕ × ℕ
  | [] => (none,0)
  | i :: is =>
    if admissible b l h i then (some i,1)
    else let r := scanMeter b l h is; (r.1,r.2+1)

theorem scanMeter_exact (b : Cuts) (l h : ℚ) (is : List ℕ) :
    (scanMeter b l h is).1 = scan b l h is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    by_cases h' : admissible b l h i <;> simp [scanMeter,scan,h',ih]

theorem scanMeter_bound (b : Cuts) (l h : ℚ) (is : List ℕ) :
    (scanMeter b l h is).2 ≤ is.length := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    by_cases h' : admissible b l h i
    · simp [scanMeter,h']
    · simpa [scanMeter,h'] using Nat.succ_le_succ ih

theorem observeMeter_budget (n : ℕ) (b : Cuts) (l h : ℚ) :
    (scanMeter b l h (List.range n)).1 = observe n b l h ∧
      2*(scanMeter b l h (List.range n)).2 ≤ 2*n := by
  refine ⟨scanMeter_exact _ _ _ _, ?_⟩
  have hb := scanMeter_bound b l h (List.range n)
  rw [List.length_range] at hb
  omega

-- A union of original outcomes, not just a single cell or a
-- parity proxy. Map the actual certified selector through any
-- consumer predicate, including verified order recovery.
def acceptsPredicate (pred : ℕ → Bool) (out : Option ℕ) : Prop :=
  ∃ i, out = some i ∧ pred i = true

noncomputable def originalPredicateEvent (ws : List ℝ) (pred : ℕ → Bool) : Set ℝ :=
  {u | acceptsPredicate pred (chooseReal ws u)}

noncomputable def gridPredicateEvent (n : ℕ) (b : Cuts) (d : ℕ)
    (pred : ℕ → Bool) : Set ℝ :=
  {u | u ∈ Ico (0:ℝ) 1 ∧
    acceptsPredicate pred (observeAt n b d (cellAt d u))}

theorem predicate_accepted_subset (ws : List ℝ) (hw : ∀ w ∈ ws, 0 ≤ w)
    (b : Cuts) (eps : ℝ) (hc : Certified ws b eps)
    (d : ℕ) (hd : 0 < d) (pred : ℕ → Bool) :
    gridPredicateEvent ws.length b d pred ⊆ originalPredicateEvent ws pred := by
  intro u hu
  obtain ⟨hunit,i,hi,hp⟩ := hu
  exact ⟨i, accepted_event_subset ws hw b eps hc d hd i ⟨hunit,hi⟩, hp⟩

theorem predicate_ideal_subset (ws : List ℝ) (hw : ∀ w ∈ ws, 0 ≤ w)
    (hn : ws.sum = 1) (b : Cuts) (eps : ℝ) (hc : Certified ws b eps)
    (d : ℕ) (hd : 0 < d) (pred : ℕ → Bool) :
    originalPredicateEvent ws pred ⊆
      gridPredicateEvent ws.length b d pred ∪ event ws.length b d none := by
  intro u hu
  obtain ⟨i,hi,hp⟩ := hu
  rcases ideal_subset_accepted_or_refused ws hw hn b eps hc d hd i hi with ha | hr
  · exact Or.inl ⟨ha.1,i,ha.2,hp⟩
  · exact Or.inr hr

theorem predicate_mass_bracket (ws : List ℝ) (hw : ∀ w ∈ ws, 0 ≤ w)
    (hn : ws.sum = 1) (b : Cuts) (eps : ℝ) (hc : Certified ws b eps)
    (d : ℕ) [NeZero d] (pred : ℕ → Bool) :
    uniformUnit (gridPredicateEvent ws.length b d pred) ≤
      uniformUnit (originalPredicateEvent ws pred) ∧
    uniformUnit (originalPredicateEvent ws pred) ≤
      uniformUnit (gridPredicateEvent ws.length b d pred) + gridLaw ws.length b d none := by
  have hd := Nat.pos_of_ne_zero (NeZero.ne d)
  refine ⟨measure_mono (predicate_accepted_subset ws hw b eps hc d hd pred),?_⟩
  rw [← event_measure ws.length b d none]
  exact (measure_mono (predicate_ideal_subset ws hw hn b eps hc d hd pred)).trans
    (measure_union_le _ _)

-- Actual finite tape replay of the existing certified grid selector.
-- The tape is typed in Fin d; invalid integer input is refused by the
-- executable decoder before constructing such a ticket.
def replayGrid (n : ℕ) (b : Cuts) (d : ℕ) : List (Fin d) → Option ℕ
  | [] => none
  | u :: us =>
    match gridObserve n b d u with
    | none => replayGrid n b d us
    | some i => some i

theorem replayGrid_refusal (n : ℕ) (b : Cuts) (d : ℕ) (tape : List (Fin d)) :
    replayGrid n b d tape = none ↔ ∀ u ∈ tape, gridObserve n b d u = none := by
  induction tape with
  | nil => simp [replayGrid]
  | cons u us ih =>
    cases h : gridObserve n b d u <;> simp [replayGrid,h,ih]

theorem replayGrid_witness (n : ℕ) (b : Cuts) (d : ℕ) (tape : List (Fin d))
    (i : ℕ) (h : replayGrid n b d tape = some i) :
    ∃ u ∈ tape, gridObserve n b d u = some i := by
  induction tape with
  | nil => simp [replayGrid] at h
  | cons u us ih =>
    cases hu : gridObserve n b d u with
    | none =>
      obtain ⟨v,hv,he⟩ := ih (by simpa [replayGrid,hu] using h)
      exact ⟨v,by simp [hv],he⟩
    | some j =>
      have hj : j = i := by simpa [replayGrid,hu] using h
      exact ⟨u,by simp,by simpa [hj] using hu⟩

#print axioms predicate_mass_bracket
#print axioms replayGrid_refusal
#print axioms replayGrid_witness

#print axioms ideal_mass_le_grid_plus_refusal
#print axioms observeMeter_budget

end DASHI.ShorGridLawCouplingExact
