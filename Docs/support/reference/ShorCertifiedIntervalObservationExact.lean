import ShorFiniteTicketMeasurementExact
import Mathlib

/-!
Cut 50. A finite rational comparison procedure consuming certified
real cumulative-boundary enclosures. Soundness is tied to chooseReal,
not a rational replacement law. The enclosure producer is independent;
refusal does not claim a successful sample, even on a zero-width event.
-/
namespace DASHI.ShorCertifiedIntervalObservationExact
open DASHI.ShorFiniteTicketMeasurementExact
open MeasureTheory Set

structure Cuts where
  lower upper : ℕ → ℚ

def admissible (b : Cuts) (l h : ℚ) (i : ℕ) : Prop :=
  b.upper i ≤ l ∧ h ≤ b.lower (i+1)

instance (b : Cuts) (l h : ℚ) (i : ℕ) : Decidable (admissible b l h i) :=
  inferInstanceAs (Decidable (_ ∧ _))

def scan (b : Cuts) (l h : ℚ) : List ℕ → Option ℕ
  | [] => none
  | i :: is => if admissible b l h i then some i else scan b l h is

theorem scan_some (b : Cuts) (l h : ℚ) (is : List ℕ) (j : ℕ)
    (he : scan b l h is = some j) :
    j ∈ is ∧ admissible b l h j := by
  induction is with
  | nil => simp [scan] at he
  | cons i is ih =>
    by_cases ha : admissible b l h i
    · have hh : i = j := by simpa [scan, ha] using he
      subst j
      exact ⟨by simp, ha⟩
    · have hh : scan b l h is = some j := by simpa [scan, ha] using he
      obtain ⟨hm, hd⟩ := ih hh
      exact ⟨by simp [hm], hd⟩

theorem scan_none (b : Cuts) (l h : ℚ) (is : List ℕ) :
    scan b l h is = none ↔ ∀ i ∈ is, ¬ admissible b l h i := by
  induction is with
  | nil => simp [scan]
  | cons i is ih =>
    by_cases ha : admissible b l h i
    · simp [scan, ha]
    · simp [scan, ha, ih]

def observe (wsLength : ℕ) (b : Cuts) (l h : ℚ) : Option ℕ :=
  scan b l h (List.range wsLength)

structure Certified (ws : List ℝ) (b : Cuts) (eps : ℝ) : Prop where
  eps_nonnegative : 0 ≤ eps
  lowerSound : ∀ i ≤ ws.length, (b.lower i : ℝ) ≤ cut ws i
  upperSound : ∀ i ≤ ws.length, cut ws i ≤ (b.upper i : ℝ)
  lowerTight : ∀ i ≤ ws.length, cut ws i - eps ≤ (b.lower i : ℝ)
  upperTight : ∀ i ≤ ws.length, (b.upper i : ℝ) ≤ cut ws i + eps

theorem accepted_sound (ws : List ℝ) (hw : ∀ w ∈ ws, 0 ≤ w)
    (b : Cuts) (eps : ℝ) (hc : Certified ws b eps)
    (l h : ℚ) (i : ℕ) (he : observe ws.length b l h = some i)
    (u : ℝ) (hu : (l : ℝ) ≤ u ∧ u < (h : ℝ)) :
    chooseReal ws u = some i := by
  obtain ⟨hm, ha⟩ := scan_some b l h (List.range ws.length) i he
  have hi : i < ws.length := List.mem_range.mp hm
  have hlo := hc.upperSound i hi.le
  have hhi := hc.lowerSound (i+1) (by omega)
  have hl : (b.upper i : ℝ) ≤ (l : ℝ) := by exact_mod_cast ha.1
  have hh : (h : ℝ) ≤ (b.lower (i+1) : ℝ) := by exact_mod_cast ha.2
  exact (chooseReal_fibre ws hw i u).2
    ⟨hi, hlo.trans (hl.trans hu.1), hu.2.trans_le (hh.trans hhi)⟩

-- With cell endpoints at distance at most delta, an interior point
-- separated from both true cuts by eps+delta cannot be refused.
theorem interior_accepts (ws : List ℝ) (hw : ∀ w ∈ ws, 0 ≤ w)
    (b : Cuts) (eps delta : ℝ) (hc : Certified ws b eps)
    (l h : ℚ) (i : ℕ) (hi : i < ws.length) (u : ℝ)
    (hu : (l : ℝ) ≤ u ∧ u < (h : ℝ))
    (hl : u-(l : ℝ) ≤ delta) (hh : (h : ℝ)-u ≤ delta)
    (left : cut ws i + eps + delta ≤ u)
    (right : u ≤ cut ws (i+1) - eps - delta) :
    observe ws.length b l h = some i := by
  have ha : admissible b l h i := by
    constructor
    · have ht := hc.upperTight i hi.le
      exact_mod_cast (show (b.upper i : ℝ) ≤ (l : ℝ) by linarith)
    · have ht := hc.lowerTight (i+1) (by omega)
      exact_mod_cast (show (h : ℝ) ≤ (b.lower (i+1) : ℝ) by linarith)
  cases he : observe ws.length b l h with
  | none =>
    have hn := (scan_none b l h (List.range ws.length)).mp he
    exact (hn i (List.mem_range.mpr hi) ha).elim
  | some j =>
    have hj := accepted_sound ws hw b eps hc l h j he u hu
    have hreal : chooseReal ws u = some i := by
      have hd : 0 < delta := by linarith [hu.2, hh]
      exact (chooseReal_fibre ws hw i u).2
        ⟨hi, by linarith [hc.eps_nonnegative], by linarith [hc.eps_nonnegative]⟩
    rw [hreal] at hj
    simpa using hj.symm

-- Actual rational grid endpoints, with a positive number of cells.
def gridLo (d : ℕ) (k : ℕ) : ℚ := (k : ℚ) / (d : ℚ)
def gridHi (d : ℕ) (k : ℕ) : ℚ := ((k+1 : ℕ) : ℚ) / (d : ℚ)

def gridObserve (n : ℕ) (b : Cuts) (d : ℕ) (k : Fin d) : Option ℕ :=
  observe n b (gridLo d k.val) (gridHi d k.val)

noncomputable def gridLaw (n : ℕ) (b : Cuts) (d : ℕ) [NeZero d] :
    PMF (Option ℕ) := (PMF.uniformOfFintype (Fin d)).map (gridObserve n b d)

theorem gridLaw_exact (n : ℕ) (b : Cuts) (d : ℕ) [NeZero d] (out : Option ℕ) :
    gridLaw n b d out = ∑ k : Fin d,
      if out = gridObserve n b d k then (d : ℝ≥0∞)⁻¹ else 0 := by
  classical
  rw [gridLaw, PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fin]

theorem gridWidth (d : ℕ) (hd : 0 < d) (k : Fin d) :
    (gridHi d k.val : ℝ) - (gridLo d k.val : ℝ) = 1/(d : ℝ) := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  unfold gridHi gridLo
  push_cast
  field_simp <;> ring

-- Pointwise, the only possible refusal for a normalized input lies
-- in a boundary strip of radius eps+1/d around one of its cuts.
theorem refusal_near_cut (ws : List ℝ) (hw : ∀ w ∈ ws, 0 ≤ w)
    (hn : ws.sum = 1) (b : Cuts) (eps : ℝ) (hc : Certified ws b eps)
    (d : ℕ) (hd : 0 < d) (k : Fin d) (u : ℝ)
    (hu : (gridLo d k.val : ℝ) ≤ u ∧ u < (gridHi d k.val : ℝ))
    (hunit : u ∈ Ico (0:ℝ) 1)
    (hr : gridObserve ws.length b d k = none) :
    ∃ i ≤ ws.length, |u - cut ws i| ≤ eps + 1/(d : ℝ) := by
  obtain ⟨i, hi⟩ := normalized_no_refusal ws hw hn hunit
  obtain ⟨hil, hlo, hhi⟩ := (chooseReal_fibre ws hw i u).mp hi
  have hwidth := gridWidth d hd k
  by_cases hleft : cut ws i + eps + 1/(d : ℝ) ≤ u
  · by_cases hright : u ≤ cut ws (i+1) - eps - 1/(d : ℝ)
    · have he := interior_accepts ws hw b eps (1/(d : ℝ)) hc
        (gridLo d k.val) (gridHi d k.val) i hil u hu
        (by linarith) (by linarith) hleft hright
      change observe ws.length b (gridLo d k.val) (gridHi d k.val) = none at hr
      rw [hr] at he
      contradiction
    · refine ⟨i+1, by omega, ?_⟩
      rw [abs_of_nonpos (sub_nonpos.mpr hhi.le)]
      linarith
  · refine ⟨i, hil.le, ?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
    linarith

#print axioms accepted_sound
#print axioms interior_accepts
#print axioms gridLaw_exact
#print axioms refusal_near_cut


-- Couple uniform-real input to the finite grid by its literal floor.
-- This construction is mathematical; the finite PMF above is the
-- executable-index law supplied with independent uniform randomness.
noncomputable def cellAt (d : ℕ) (u : ℝ) : ℕ := ⌊u * (d : ℝ)⌋₊

theorem cellAt_spec (d : ℕ) (hd : 0 < d) (u : ℝ)
    (hu : u ∈ Ico (0:ℝ) 1) :
    ∃ k : Fin d, k.val = cellAt d u ∧
      (gridLo d k.val : ℝ) ≤ u ∧ u < (gridHi d k.val : ℝ) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hp : 0 ≤ u * (d : ℝ) := mul_nonneg hu.1 hd'.le
  have ht : u * (d : ℝ) < (d : ℝ) := by
    nlinarith [mul_lt_mul_of_pos_right hu.2 hd']
  have hk : cellAt d u < d := (Nat.floor_lt hp).2 ht
  refine ⟨⟨cellAt d u, hk⟩, rfl, ?_, ?_⟩
  · simp only [gridLo, Rat.cast_div, Rat.cast_natCast]
    exact (div_le_iff₀ hd').2 (Nat.floor_le hp)
  · simp only [gridHi, Rat.cast_div, Rat.cast_natCast, Nat.cast_add, Nat.cast_one]
    exact (lt_div_iff₀ hd').2 (Nat.lt_floor_add_one _)

def observeAt (n : ℕ) (b : Cuts) (d k : ℕ) : Option ℕ :=
  observe n b (gridLo d k) (gridHi d k)

noncomputable def refusedReal (n : ℕ) (b : Cuts) (d : ℕ) : Set ℝ :=
  {u | u ∈ Ico (0:ℝ) 1 ∧ observeAt n b d (cellAt d u) = none}

theorem refused_subset (ws : List ℝ) (hw : ∀ w ∈ ws, 0 ≤ w)
    (hn : ws.sum = 1) (b : Cuts) (eps : ℝ) (hc : Certified ws b eps)
    (d : ℕ) (hd : 0 < d) :
    refusedReal ws.length b d ⊆
      ⋃ i : Fin (ws.length+1),
        Icc (cut ws i.val - (eps+1/(d : ℝ))) (cut ws i.val + (eps+1/(d : ℝ))) := by
  intro u hu
  obtain ⟨hunit, href⟩ := hu
  obtain ⟨k, hk, hcell⟩ := cellAt_spec d hd u hunit
  have hr : gridObserve ws.length b d k = none := by
    simpa [gridObserve, observeAt, hk] using href
  obtain ⟨i, hil, habs⟩ := refusal_near_cut ws hw hn b eps hc d hd k u hcell hunit hr
  refine Set.mem_iUnion.mpr ⟨⟨i, by omega⟩, ?_⟩
  obtain ⟨hl, hh⟩ := abs_le.mp habs
  exact ⟨by linarith, by linarith⟩

-- A finite union bound on the actual refused real-input event.
-- No claim that refusal mass is uniform across outcomes.
theorem refusal_measure_bound (ws : List ℝ) (hw : ∀ w ∈ ws, 0 ≤ w)
    (hn : ws.sum = 1) (b : Cuts) (eps : ℝ) (hc : Certified ws b eps)
    (d : ℕ) (hd : 0 < d) :
    uniformUnit (refusedReal ws.length b d) ≤
      ENNReal.ofReal (2*(ws.length+1 : ℕ)*(eps+1/(d : ℝ))) := by
  let radius := eps+1/(d : ℝ)
  let strip : Fin (ws.length+1) → Set ℝ := fun i =>
    Icc (cut ws i.val-radius) (cut ws i.val+radius)
  have hr : 0 ≤ radius := add_nonneg hc.eps_nonnegative (by positivity)
  calc
    uniformUnit (refusedReal ws.length b d) ≤ uniformUnit (⋃ i, strip i) :=
      measure_mono (refused_subset ws hw hn b eps hc d hd)
    _ ≤ ∑' i, uniformUnit (strip i) := measure_iUnion_le _
    _ = ∑ i, uniformUnit (strip i) := tsum_fintype _
    _ ≤ ∑ _ : Fin (ws.length+1), ENNReal.ofReal (2*radius) := by
      apply Finset.sum_le_sum
      intro i _
      have hle : uniformUnit (strip i) ≤ volume (strip i) :=
        Measure.le_iff'.1 (show uniformUnit ≤ (volume : Measure ℝ) from
          Measure.restrict_le_self) (strip i)
      exact hle.trans (by
        rw [strip, Real.volume_Icc]
        congr 1
        ring_nf)
    _ = ENNReal.ofReal (2*(ws.length+1 : ℕ)*(eps+1/(d : ℝ))) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg (by norm_num) hr)]
      congr 1
      simp [radius]
      ring

#print axioms cellAt_spec
#print axioms refusal_measure_bound

end DASHI.ShorCertifiedIntervalObservationExact
