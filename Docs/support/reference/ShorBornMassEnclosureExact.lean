import ShorBornCumulativeWeldExact
import ShorRationalEnclosureAlgebraExact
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

-- The actual native reachable state already has total mass one.
-- Reverse from the required cut tolerance rather than paying a second
-- denominator enclosure. This generic unit-mass consumer also applies
-- to any directly certified list of normalized Born weights.
def unitCuts (b : RawBounds) : Cuts := ⟨b.lower,b.upper⟩

theorem unitCuts_certified (ws : List ℝ) (b : RawBounds)
    (eps : ℝ) (he : 0 ≤ eps)
    (lo : ∀ i ≤ ws.length, (b.lower i : ℝ) ≤ cut ws i)
    (hi : ∀ i ≤ ws.length, cut ws i ≤ (b.upper i : ℝ))
    (width : ∀ i ≤ ws.length, (b.upper i : ℝ)-(b.lower i : ℝ) ≤ eps) :
    Certified ws (unitCuts b) eps := by
  refine ⟨he,lo,hi,?_,?_⟩
  · intro i h
    change cut ws i - eps ≤ (b.lower i : ℝ)
    linarith [hi i h,width i h]
  · intro i h
    change (b.upper i : ℝ) ≤ cut ws i + eps
    linarith [lo i h,width i h]

-- A local absolute error allocation sufficient for all prefix cuts.
-- It is intentionally independent of the sign of enclosure centers.
theorem uniform_prefix_error (n : ℕ) (eps radius : ℝ)
    (h : 2*(n:ℝ)*radius ≤ eps) (hr : 0 ≤ radius)
    (i : ℕ) (hi : i ≤ n) :
    2*(i:ℝ)*radius ≤ eps := by
  have hh : (i:ℝ) ≤ (n:ℝ) := by exact_mod_cast hi
  calc
    2*(i:ℝ)*radius ≤ 2*(n:ℝ)*radius :=
      mul_le_mul_of_nonneg_right (by linarith) hr
    _ ≤ eps := h

-- Direct unit-weight observer: build the same cumulative centers and
-- radii as unit_mass_bounds, including clipping and exact final cut.
open DASHI.ShorRationalEnclosureAlgebraExact

def prefixBall : List Ball → ℕ → Ball
  | [], _ => point 0
  | _::_, 0 => point 0
  | b::bs, i+1 => plus b (prefixBall bs i)

def totalRadius : List Ball → ℚ
  | [] => 0
  | b::bs => b.radius+totalRadius bs

theorem prefixBall_sound (bs : List Ball) (ws : List ℝ)
    (h : List.Forall₂ Contains bs ws) (i : ℕ) :
    Contains (prefixBall bs i) (cut ws i) := by
  induction h generalizing i with
  | nil => simp [prefixBall,cut,Contains,point]
  | cons hb ht ih =>
    cases i with
    | zero => simp [prefixBall,cut,Contains,point]
    | succ i => exact plus_sound hb (ih i)

theorem prefixBall_radius_le (bs : List Ball) (ws : List ℝ)
    (h : List.Forall₂ Contains bs ws) (i : ℕ) :
    (prefixBall bs i).radius ≤ totalRadius bs := by
  induction h generalizing i with
  | nil => simp [prefixBall,point,totalRadius]
  | @cons b w bs ws hb ht ih =>
    have hr : 0 ≤ b.radius := by
      exact_mod_cast (abs_nonneg _).trans hb
    cases i with
    | zero =>
      have ht0 : 0 ≤ totalRadius bs := by
        have hzero := ih 0
        cases bs <;> simpa [prefixBall,point] using hzero
      simp [prefixBall,point,totalRadius]
      exact add_nonneg hr ht0
    | succ i =>
      simp only [prefixBall,plus,totalRadius]
      exact add_le_add_left (ih i) _

theorem cut_at_length (ws : List ℝ) : cut ws ws.length = ws.sum := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [cut,ih]

def clippedUnitBounds (bs : List Ball) : RawBounds :=
  ⟨fun i => if i=bs.length then 1 else
      max 0 ((prefixBall bs i).center-(prefixBall bs i).radius),
   fun i => if i=bs.length then 1 else
      min 1 ((prefixBall bs i).center+(prefixBall bs i).radius),
   1,1⟩

theorem clippedUnit_certified (bs : List Ball) (ws : List ℝ)
    (h : List.Forall₂ Contains bs ws)
    (hw : ∀ w ∈ ws, 0 ≤ w) (hn : ws.sum=1)
    (eps : ℝ) (he : 0 ≤ eps) (pay : 2*(totalRadius bs:ℝ) ≤ eps) :
    Certified ws (unitCuts (clippedUnitBounds bs)) eps := by
  have hl : bs.length=ws.length := h.length_eq
  have hend : cut ws bs.length=1 := by rw [hl,cut_at_length,hn]
  have bounds (i : ℕ) :
      ((clippedUnitBounds bs).lower i:ℝ) ≤ cut ws i ∧
      cut ws i ≤ ((clippedUnitBounds bs).upper i:ℝ) ∧
      ((clippedUnitBounds bs).upper i:ℝ)-((clippedUnitBounds bs).lower i:ℝ) ≤ eps := by
    by_cases hi : i=bs.length
    · subst i
      simp [clippedUnitBounds,hend,he]
    · have hs := abs_le.mp (prefixBall_sound bs ws h i)
      have hr : ((prefixBall bs i).radius:ℝ) ≤ (totalRadius bs:ℝ) := by
        exact_mod_cast prefixBall_radius_le bs ws h i
      simp only [clippedUnitBounds,if_neg hi,Rat.cast_max,Rat.cast_min,
        Rat.cast_zero,Rat.cast_one,Rat.cast_sub,Rat.cast_add]
      refine ⟨max_le (cut_nonnegative ws hw i) (by linarith [hs.1]),
        le_min (by simpa [hn] using cut_le_sum ws hw i) (by linarith [hs.2]),?_⟩
      linarith [min_le_right (1:ℝ)
        ((prefixBall bs i).center+(prefixBall bs i).radius),
        le_max_right (0:ℝ)
          ((prefixBall bs i).center-(prefixBall bs i).radius)]
  exact unitCuts_certified ws _ eps he
    (fun i _ => (bounds i).1) (fun i _ => (bounds i).2.1)
    (fun i _ => (bounds i).2.2)

open DASHI.ShorGridLawCouplingExact
open scoped ENNReal

-- Quantitative observer law for the actual constructed cumulative
-- cuts. The original event predicate is arbitrary. This bounds
-- observer loss, not the intrinsic success probability of the task.
theorem clippedUnit_event_budget (bs : List Ball) (ws : List ℝ)
    (h : List.Forall₂ Contains bs ws)
    (hw : ∀ w ∈ ws, 0 ≤ w) (hn : ws.sum=1)
    (eps delta : ℝ) (he : 0 ≤ eps) (pay : 2*(totalRadius bs:ℝ) ≤ eps)
    (d : ℕ) [NeZero d]
    (precision : 4*((ws.length:ℝ)+1)*eps ≤ delta)
    (grid : 4*((ws.length:ℝ)+1)/(d:ℝ) ≤ delta)
    (pred : ℕ → Bool) :
    let c := unitCuts (clippedUnitBounds bs)
    gridLaw ws.length c d none ≤ ENNReal.ofReal delta ∧
    uniformUnit (gridPredicateEvent ws.length c d pred) ≤
      uniformUnit (originalPredicateEvent ws pred) ∧
    uniformUnit (originalPredicateEvent ws pred) ≤
      uniformUnit (gridPredicateEvent ws.length c d pred)+ENNReal.ofReal delta := by
  dsimp
  let c := unitCuts (clippedUnitBounds bs)
  have hc := clippedUnit_certified bs ws h hw hn eps he pay
  have hd : (0:ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hb : 2*((ws.length:ℝ)+1)*(eps+1/(d:ℝ)) ≤ delta := by
    have eq : 2*((ws.length:ℝ)+1)*(eps+1/(d:ℝ)) =
      (4*((ws.length:ℝ)+1)*eps+4*((ws.length:ℝ)+1)/(d:ℝ))/2 := by ring
    rw [eq]
    linarith
  have hr : gridLaw ws.length c d none ≤ ENNReal.ofReal delta := by
    apply (refusal_law_bound ws hw hn c eps hc d).trans
    apply ENNReal.ofReal_le_ofReal
    push_cast
    exact hb
  have hev := predicate_mass_bracket ws hw hn c eps hc d pred
  exact ⟨hr,hev.1,hev.2.trans (add_le_add_left hr _)⟩

#print axioms clippedUnit_event_budget

#print axioms prefixBall_sound
#print axioms prefixBall_radius_le
#print axioms clippedUnit_certified

#print axioms unitCuts_certified
#print axioms uniform_prefix_error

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


-- Quantitative reverse precision payment. No assumption that the
-- lower cumulative endpoint is nonnegative; soundness suffices.
theorem normalized_width_bound (lo hi l h : ℝ)
    (hl : 0 < l) (hlh : l ≤ h) (hlo : lo ≤ h) :
    hi/l-lo/h ≤ ((hi-lo)+(h-l))/l := by
  have hp : 0 < h := hl.trans_le hlh
  have hr : lo/h ≤ 1 := (div_le_iff₀ hp).2 (by simpa using hlo)
  have he : hi/l-lo/h = ((hi-lo)+(lo/h)*(h-l))/l := by
    field_simp [ne_of_gt hl,ne_of_gt hp] <;> ring
  rw [he]
  apply div_le_div_of_nonneg_right _ hl.le
  have hh := mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hlh)
  linarith

-- If an enclosure around positive total mass has radius at most
-- one quarter of that mass, its lower endpoint is at least half
-- the actual mass. This pays a positive-denominator certificate
-- once the earlier enclosure producer has the declared precision.
theorem positive_total_from_radius (c r M : ℝ) (hM : 0 < M)
    (contains : |M-c| ≤ r) (small : 4*r ≤ M) :
    M/2 ≤ c-r ∧ 0 < c-r := by
  have h := (abs_le.mp contains).2
  constructor <;> linarith

theorem width_from_raw (raw : List ℝ) (b : RawBounds)
    (hn : ∀ r ∈ raw, 0 ≤ r) (hb : RawCertified raw raw.sum b)
    (eps : ℝ)
    (pay : ∀ i ≤ raw.length,
      ((b.upper i : ℝ)-(b.lower i : ℝ))+
        ((b.totalUpper : ℝ)-(b.totalLower : ℝ)) ≤
          eps*(b.totalLower : ℝ)) :
    ∀ i ≤ raw.length,
      ((normalized b).upper i : ℝ) - ((normalized b).lower i : ℝ) ≤ eps := by
  intro i hi
  have hlo : (b.lower i : ℝ) ≤ (b.totalUpper : ℝ) :=
    (hb.lo i hi).trans ((cut_le_sum raw hn i).trans hb.totalHi)
  simp only [normalized,Rat.cast_div]
  exact (normalized_width_bound _ _ _ _ hb.positive
    (hb.totalLo.trans hb.totalHi) hlo).trans
      ((div_le_iff₀ hb.positive).2 (pay i hi))

section QuantitativeBorn
variable {Target : Type*} [Fintype Target]

theorem born_certified_from_precision {N : ℕ+} (T : Matrix (ZMod N) Target ℂ)
    (b : RawBounds) (hb : RawCertified (rawWeights T) (totalMass T) b)
    (eps : ℝ) (he : 0 ≤ eps)
    (pay : ∀ i ≤ (rawWeights T).length,
      ((b.upper i : ℝ)-(b.lower i : ℝ))+
        ((b.totalUpper : ℝ)-(b.totalLower : ℝ)) ≤
          eps*(b.totalLower : ℝ)) :
    Certified (weights T) (normalized b) eps := by
  apply born_certified T b hb eps he
  have hb' : RawCertified (rawWeights T) (rawWeights T).sum b := by
    rw [rawWeights_total]
    exact hb
  exact width_from_raw _ _ (rawWeights_nonnegative T) hb' eps pay
end QuantitativeBorn

#print axioms normalized_width_bound
#print axioms positive_total_from_radius
#print axioms born_certified_from_precision



-- Actual finite rational acceptance, reusing the Cut59 inequality.
-- This is a reference numerical validation step, not an acquisition
-- procedure. It checks every declared cumulative boundary, including
-- zero and the total, and refuses nonpositive denominators.
def precisionPaid (n : ℕ) (b : RawBounds) (eps : ℚ) : Prop :=
  0 < b.totalLower ∧ 0 ≤ eps ∧
    ∀ i : Fin (n+1), b.upper i.val - b.lower i.val +
      (b.totalUpper - b.totalLower) ≤ eps*b.totalLower

instance (n : ℕ) (b : RawBounds) (eps : ℚ) :
    Decidable (precisionPaid n b eps) := by
  unfold precisionPaid
  infer_instance

def acceptBounds (n : ℕ) (b : RawBounds) (eps : ℚ) : Option Cuts :=
  if precisionPaid n b eps then some (normalized b) else none

theorem acceptBounds_exact (n : ℕ) (b : RawBounds) (eps : ℚ) (c : Cuts)
    (h : acceptBounds n b eps = some c) :
    precisionPaid n b eps ∧ c = normalized b := by
  by_cases hp : precisionPaid n b eps
  · exact ⟨hp, (Option.some.inj (by simpa only [acceptBounds, if_pos hp] using h)).symm⟩
  · simp [acceptBounds,hp] at h

theorem acceptBounds_refuses (n : ℕ) (b : RawBounds) (eps : ℚ) :
    acceptBounds n b eps = none ↔ ¬ precisionPaid n b eps := by
  by_cases hp : precisionPaid n b eps <;> simp [acceptBounds,hp]

theorem paid_real (n : ℕ) (b : RawBounds) (eps : ℚ)
    (h : precisionPaid n b eps) :
    0 < (b.totalLower : ℝ) ∧ 0 ≤ (eps : ℝ) ∧
      ∀ i ≤ n,
        ((b.upper i : ℝ)-(b.lower i : ℝ))+
          ((b.totalUpper : ℝ)-(b.totalLower : ℝ)) ≤
            (eps : ℝ)*(b.totalLower : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · exact_mod_cast h.1
  · exact_mod_cast h.2.1
  · intro i hi
    have hp := h.2.2 ⟨i,Nat.lt_succ_of_le hi⟩
    exact_mod_cast hp

#print axioms acceptBounds_exact
#print axioms acceptBounds_refuses
#print axioms paid_real

end DASHI.ShorBornMassEnclosureExact
