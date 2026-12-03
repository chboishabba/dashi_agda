import ShorBornCumulativeWeldExact
import ShorGridLawCouplingExact
import Mathlib

/-!
Rational arithmetic from certified raw mass intervals to certified
normalized cumulative cuts of the SAME Born table. This consumes
raw-mass enclosures; it is not their algebraic root producer.
-/
namespace DASHI.ShorBornMassEnclosureExact
open DASHI.ShorCanonicalComplexCharacterExact
open DASHI.ShorBornCumulativeWeldExact
open DASHI.ShorFiniteTicketMeasurementExact
open DASHI.ShorCertifiedIntervalObservationExact
open scoped BigOperators

structure RawBounds where
  lower upper : ℕ → ℚ
  totalLower totalUpper : ℚ

def normalized (b : RawBounds) : Cuts :=
  ⟨fun i => b.lower i / b.totalUpper, fun i => b.upper i / b.totalLower⟩

theorem cut_div (raw : List ℝ) (s : ℝ) (i : ℕ) :
    cut (raw.map (fun r => r/s)) i = cut raw i / s := by
  induction raw generalizing i with
  | nil => simp [cut]
  | cons a as ih =>
    cases i with
    | zero => simp [cut]
    | succ i => simp [cut, ih, add_div]

theorem lower_ratio (l a s u : ℝ)
    (hla : l ≤ a) (ha : 0 ≤ a) (hs : 0 < s) (hsu : s ≤ u) :
    l/u ≤ a/s := by
  have hu : 0 < u := hs.trans_le hsu
  apply (div_le_div_iff₀ hu hs).2
  exact (mul_le_mul_of_nonneg_right hla hs.le).trans
    (mul_le_mul_of_nonneg_left hsu ha)

theorem upper_ratio (a h l s : ℝ)
    (hah : a ≤ h) (ha : 0 ≤ a) (hl : 0 < l) (hls : l ≤ s) :
    a/s ≤ h/l := by
  have hs : 0 < s := hl.trans_le hls
  apply (div_le_div_iff₀ hs hl).2
  exact (mul_le_mul_of_nonneg_left hls ha).trans
    (mul_le_mul_of_nonneg_right hah hs.le)

structure RawCertified (raw : List ℝ) (s : ℝ) (b : RawBounds) : Prop where
  positive : 0 < (b.totalLower : ℝ)
  totalLo : (b.totalLower : ℝ) ≤ s
  totalHi : s ≤ (b.totalUpper : ℝ)
  lo : ∀ i ≤ raw.length, (b.lower i : ℝ) ≤ cut raw i
  hi : ∀ i ≤ raw.length, cut raw i ≤ (b.upper i : ℝ)

theorem normalized_certified (raw : List ℝ) (s : ℝ) (b : RawBounds)
    (hn : ∀ r ∈ raw, 0 ≤ r) (hb : RawCertified raw s b)
    (eps : ℝ) (he : 0 ≤ eps)
    (width : ∀ i ≤ raw.length,
      ((normalized b).upper i : ℝ) - ((normalized b).lower i : ℝ) ≤ eps) :
    Certified (raw.map (fun r => r/s)) (normalized b) eps := by
  have hs := hb.positive.trans_le hb.totalLo
  have hlo : ∀ i ≤ raw.length,
      ((normalized b).lower i : ℝ) ≤ cut (raw.map (fun r => r/s)) i := by
    intro i hi
    rw [cut_div]
    simp only [normalized, Rat.cast_div]
    exact lower_ratio _ _ _ _ (hb.lo i hi) (cut_nonnegative raw hn i) hs hb.totalHi
  have hhi : ∀ i ≤ raw.length,
      cut (raw.map (fun r => r/s)) i ≤ ((normalized b).upper i : ℝ) := by
    intro i hi
    rw [cut_div]
    simp only [normalized, Rat.cast_div]
    exact upper_ratio _ _ _ _ (hb.hi i hi) (cut_nonnegative raw hn i) hb.positive hb.totalLo
  refine ⟨he, ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact hlo i (by simpa using hi)
  · intro i hi
    exact hhi i (by simpa using hi)
  · intro i hi
    have hi' : i ≤ raw.length := by simpa using hi
    linarith [hhi i hi', width i hi']
  · intro i hi
    have hi' : i ≤ raw.length := by simpa using hi
    linarith [hlo i hi', width i hi']

section Born
variable {Target : Type*} [Fintype Target]

noncomputable def rawWeights {N : ℕ+} (T : Matrix (ZMod N) Target ℂ) : List ℝ :=
  List.ofFn (fun i : Fin (N : ℕ) => rowMass T (ZMod.finEquiv N i))

theorem rawWeights_nonnegative {N : ℕ+} (T : Matrix (ZMod N) Target ℂ) :
    ∀ r ∈ rawWeights T, 0 ≤ r := by
  intro r hr
  change r ∈ List.ofFn (fun i : Fin (N : ℕ) => rowMass T (ZMod.finEquiv N i)) at hr
  rw [List.mem_ofFn'] at hr
  obtain ⟨i,rfl⟩ := hr
  exact rowMassNonnegative T _

theorem rawWeights_total {N : ℕ+} (T : Matrix (ZMod N) Target ℂ) :
    (rawWeights T).sum = totalMass T := by
  unfold rawWeights totalMass
  rw [Fin.sum_ofFn]
  exact Fintype.sum_equiv (ZMod.finEquiv N).toEquiv _ _ (fun _ => rfl)

theorem weights_from_raw {N : ℕ+} (T : Matrix (ZMod N) Target ℂ) :
    (rawWeights T).map (fun r => r/totalMass T) = weights T := by
  simp [rawWeights, weights, List.map_ofFn, Function.comp_def, probability]

theorem born_certified {N : ℕ+} (T : Matrix (ZMod N) Target ℂ)
    (b : RawBounds) (hb : RawCertified (rawWeights T) (totalMass T) b)
    (eps : ℝ) (he : 0 ≤ eps)
    (width : ∀ i ≤ (rawWeights T).length,
      ((normalized b).upper i : ℝ) - ((normalized b).lower i : ℝ) ≤ eps) :
    Certified (weights T) (normalized b) eps := by
  rw [← weights_from_raw T]
  exact normalized_certified _ _ b (rawWeights_nonnegative T) hb eps he width

end Born

#print axioms normalized_certified
#print axioms born_certified
end DASHI.ShorBornMassEnclosureExact
