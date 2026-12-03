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
end DASHI.ShorGridLawCouplingExact
