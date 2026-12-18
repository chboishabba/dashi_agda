import ShorCanonicalComplexCharacterExact
import ShorFiniteTicketMeasurementExact
import ShorTwoLevelResourceExact
import ShorJointPermutationRealizationExact
import ShorDenseRootInterpretationExact
import ShorGridLawCouplingExact
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn

/-!
Same-table Born law -> actual cumulative real selector, using the
canonical Fin/ZMod equivalence. The real comparison is noncomputable.
No executable entropy or physical measurement claim. These two local
source modules must be on LEAN_PATH in the focused validation project.
-/
namespace DASHI.ShorBornCumulativeWeldExact
open scoped BigOperators
open MeasureTheory
open DASHI.ShorCanonicalComplexCharacterExact
open DASHI.ShorFiniteTicketMeasurementExact

noncomputable section
variable {Target : Type*} [Fintype Target]

def weights {N : ℕ+} (T : Matrix (ZMod N) Target ℂ) : List ℝ :=
  List.ofFn (fun i : Fin (N : ℕ) => probability T (ZMod.finEquiv N i))

theorem weights_nonnegative {N : ℕ+} (T : Matrix (ZMod N) Target ℂ)
    (h : 0 < totalMass T) : ∀ w ∈ weights T, 0 ≤ w := by
  intro w hw
  change w ∈ List.ofFn (fun i : Fin (N : ℕ) => probability T (ZMod.finEquiv N i)) at hw
  rw [List.mem_ofFn'] at hw
  obtain ⟨i, rfl⟩ := hw
  exact probabilityNonnegative T h _

theorem weights_normalized {N : ℕ+} (T : Matrix (ZMod N) Target ℂ)
    (h : 0 < totalMass T) : (weights T).sum = 1 := by
  unfold weights
  rw [Fin.sum_ofFn]
  calc
    _ = ∑ k : ZMod N, probability T k :=
      Fintype.sum_equiv (ZMod.finEquiv N).toEquiv _ _ (fun _ => rfl)
    _ = 1 := probabilityNormalized T h

theorem weights_length {N : ℕ+} (T : Matrix (ZMod N) Target ℂ) :
    (weights T).length = (N : ℕ) := by simp [weights]

theorem outcome_mass {N : ℕ+} (T : Matrix (ZMod N) Target ℂ)
    (h : 0 < totalMass T) (i : Fin (N : ℕ)) :
    uniformUnit {u | chooseReal (weights T) u = some i.val} =
      bornPMF T h (ZMod.finEquiv N i) := by
  have hi : i.val < (weights T).length := by rw [weights_length]; exact i.isLt
  rw [chooseReal_exact_mass (weights T) (weights_nonnegative T h)
      (weights_normalized T h) i.val hi, bornPMF_apply]
  simp [weights, List.getElem_ofFn]

theorem reachable_transformed_outcome_mass {N : ℕ+} (T : Matrix (ZMod N) Target ℂ)
    (h : 0 < totalMass T) (i : Fin (N : ℕ)) :
    uniformUnit {u | chooseReal (weights (transform N T)) u = some i.val} =
      ENNReal.ofReal (probability (transform N T) (ZMod.finEquiv N i)) := by
  have h' : 0 < totalMass (transform N T) := by rwa [totalMassPreserved]
  rw [← bornPMF_apply (transform N T) h']
  exact outcome_mass (transform N T) h' i

theorem no_refusal_on_unit {N : ℕ+} (T : Matrix (ZMod N) Target ℂ)
    (h : 0 < totalMass T) {u : ℝ} (hu : u ∈ Set.Ico (0:ℝ) 1) :
    ∃ i, chooseReal (weights T) u = some i :=
  normalized_no_refusal (weights T) (weights_nonnegative T h)
    (weights_normalized T h) hu

-- The radix recursion is connected to the canonical character source
-- by literal index conversion. The positive scale identity and
-- half-turn remain explicit at this general entry, not hidden in a
-- supplied Fourier-map equality.
open DASHI.ShorTwoLevelResourceExact in
theorem literalTable_canonical (e W : ℕ) (N : ℕ+)
    (hN : (N : ℕ) = 2^e) (a : ℂ) (ha : a^e = alpha N)
    (T : Matrix (ZMod N) (Fin W) ℂ) (k : Fin (2^e)) (j : Fin W) :
    literalTable a (root N) e
      (fun i l => T (ZMod.finEquiv N (Fin.cast hN.symm i)) l) k j =
    transform N T (ZMod.finEquiv N (Fin.cast hN.symm k)) j := by
  classical
  unfold literalTable fourierRow transform
  rw [ha, Matrix.mul_apply, Finset.mul_sum]
  let equiv : Fin (2^e) ≃ ZMod N :=
    (Equiv.cast (congrArg Fin hN.symm)).trans (ZMod.finEquiv N).toEquiv
  calc
    (∑ i in Finset.range (2^e),
      alpha N * (root N ^ (k.val*i) *
        (if hi : i < 2^e then T (ZMod.finEquiv N (Fin.cast hN.symm ⟨i,hi⟩)) j else 0))) =
      ∑ i : Fin (2^e), alpha N * (root N ^ (k.val*i.val) * T (equiv i) j) := by
        rw [Fin.sum_univ_eq_sum_range]
        apply Finset.sum_congr rfl
        intro i hi
        simp [Finset.mem_range.mp hi, equiv]
    _ = ∑ i : ZMod N,
        dftMatrix (root N) (rootPrimitive N) (equiv k) i * T i j := by
        apply Fintype.sum_equiv equiv
        intro i
        rw [literalEntry]
        change alpha N * (root N ^ (k.val*i.val) * T (equiv i) j) =
          alpha N * character N (equiv k * equiv i) * T (equiv i) j
        have hchar : character N (equiv k * equiv i) = root N ^ (k.val*i.val) := by
          change root N ^ (equiv k * equiv i).val = _
          rw [ZMod.val_mul]
          simp only [equiv, Equiv.trans_apply]
          change root N ^ ((k.val*i.val) % (N : ℕ)) = _
          exact (pow_eq_pow_mod (k.val*i.val) (rootPrimitive N).pow_eq_one).symm
        rw [hchar]
        ring

-- For the canonical primitive root the half-turn follows from the
-- exact root order: its square is one, but it is not one.
open DASHI.ShorTwoLevelResourceExact in
theorem canonicalHalfTurn (e : ℕ) (N : ℕ+) (hN : (N : ℕ) = 2^e) :
    HalfTurn e (root N) := by
  cases e with
  | zero => trivial
  | succ e =>
    change root N ^ (2^e) = -1
    have hp : 0 < (2:ℕ)^e := by positivity
    have hm : (2:ℕ)^e < (N : ℕ) := by
      rw [hN, pow_succ]
      omega
    have hn := (rootPrimitive N).pow_ne_one_of_pos_of_lt hp hm
    have hs : (root N ^ (2^e))^2 = 1 := by
      rw [← pow_mul, ← pow_succ, ← hN]
      exact (rootPrimitive N).pow_eq_one
    have hz : (root N ^ (2^e)-1)*(root N ^ (2^e)+1) = 0 := by
      linear_combination hs
    rcases mul_eq_zero.mp hz with h | h
    · exact (hn (sub_eq_zero.mp h)).elim
    · linear_combination h

-- Positive normalization: real square roots multiply over nonnegative
-- inputs, so the same fixed butterfly scale realizes alpha at every
-- power of two. This does not use a supplied normalized matrix.
theorem sqrt_two_power (e : ℕ) :
    Real.sqrt ((2:ℝ)^e) = (Real.sqrt 2)^e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]

def butterflyScale : ℂ := 1 / (Real.sqrt 2 : ℂ)

theorem butterflyScale_power (e : ℕ) (N : ℕ+) (hN : (N : ℕ) = 2^e) :
    butterflyScale^e = alpha N := by
  unfold butterflyScale alpha
  rw [div_pow, one_pow]
  have hn : (N : ℝ) = (2:ℝ)^e := by
    exact_mod_cast hN
  rw [show Real.sqrt (N:ℝ) = (Real.sqrt 2)^e by rw [hn, sqrt_two_power]]
  norm_cast

-- Row and target addressing remain on the full original state.
-- No assumption of a pre-normalized probability table is introduced.
open DASHI.ShorTwoLevelResourceExact in
def radixCanonical (e W : ℕ) (N : ℕ+) (hN : (N : ℕ) = 2^e)
    (a : ℂ) (T : Matrix (ZMod N) (Fin W) ℂ) :
    Matrix (ZMod N) (Fin W) ℂ :=
  fun k j => radixTable a (root N) e
    (fun i l => T (ZMod.finEquiv N (Fin.cast hN.symm i)) l)
    (Fin.cast hN ((ZMod.finEquiv N).symm k)) j

open DASHI.ShorTwoLevelResourceExact in
theorem radixCanonical_exact (e W : ℕ) (N : ℕ+) (hN : (N : ℕ) = 2^e)
    (a : ℂ) (ha : a^e = alpha N) (ht : HalfTurn e (root N))
    (T : Matrix (ZMod N) (Fin W) ℂ) :
    radixCanonical e W N hN a T = transform N T := by
  ext k j
  unfold radixCanonical
  rw [radixTable_exact _ _ _ _ ht]
  simpa using literalTable_canonical e W N hN a ha T
    (Fin.cast hN ((ZMod.finEquiv N).symm k)) j

-- Original row-local target permutation. Its mass proof does not
-- depend on the representation of modular exponentiation.
def permuteTarget {N : ℕ+} (p : ZMod N → Target ≃ Target)
    (T : Matrix (ZMod N) Target ℂ) : Matrix (ZMod N) Target ℂ :=
  fun i j => T i (p i j)

theorem permuteTarget_mass {N : ℕ+} (p : ZMod N → Target ≃ Target)
    (T : Matrix (ZMod N) Target ℂ) :
    totalMass (permuteTarget p T) = totalMass T := by
  unfold totalMass
  apply Finset.sum_congr rfl
  intro i _
  unfold rowMass permuteTarget
  exact Fintype.sum_equiv (p i) _ _ (fun _ => rfl)

-- The actual clean-target oracle is a transposition, not a target
-- overwrite. The caller supplies the already computed residue index.
def cleanSwap {N : ℕ+} (clean : Target) (target : ZMod N → Target)
    [DecidableEq Target] : ZMod N → Target ≃ Target :=
  fun i => Equiv.swap clean (target i)

theorem cleanSwap_mass {N : ℕ+} [DecidableEq Target]
    (clean : Target) (target : ZMod N → Target)
    (T : Matrix (ZMod N) Target ℂ) :
    totalMass (permuteTarget (cleanSwap clean target) T) = totalMass T :=
  permuteTarget_mass _ _

-- A single execution endpoint transports all consumers: exact
-- cumulative selection, finite grid/refusal law, and arbitrary event
-- predicates (including the actual order-verification predicate).
open DASHI.ShorTwoLevelResourceExact in
theorem radix_original_observation (e W : ℕ) (N : ℕ+)
    (hN : (N : ℕ) = 2^e) (a : ℂ) (ha : a^e = alpha N)
    (ht : HalfTurn e (root N)) (p : ZMod N → Fin W ≃ Fin W)
    (T : Matrix (ZMod N) (Fin W) ℂ) (hT : 0 < totalMass T)
    (event : ZMod N → Bool) :
    let original := transform N (permuteTarget p (transform N T))
    let compiled := radixCanonical e W N hN a
      (permuteTarget p (radixCanonical e W N hN a T))
    ∃ hO : 0 < totalMass original, ∃ hC : 0 < totalMass compiled,
      compiled = original ∧ weights compiled = weights original ∧
      eventLaw compiled hC event = eventLaw original hO event := by
  dsimp
  have hO : 0 < totalMass (transform N (permuteTarget p (transform N T))) := by
    rwa [totalMassPreserved, permuteTarget_mass, totalMassPreserved]
  have hEq : radixCanonical e W N hN a
      (permuteTarget p (radixCanonical e W N hN a T)) =
      transform N (permuteTarget p (transform N T)) := by
    rw [radixCanonical_exact e W N hN a ha ht,
      radixCanonical_exact e W N hN a ha ht T]
  have hC : 0 < totalMass (radixCanonical e W N hN a
      (permuteTarget p (radixCanonical e W N hN a T))) := by
    rwa [hEq]
  refine ⟨hO,hC,hEq,congrArg weights hEq,?_⟩
  -- Eliminate the two positive-mass receipts by proof irrelevance.
  apply PMF.ext
  intro b
  simp only [eventLaw, PMF.map_apply]
  apply tsum_congr
  intro k
  simp only [bornPMF_apply, hEq]

-- No supplied normalization or half-turn witness at this entry.
theorem canonical_radix_original_observation (e W : ℕ) (N : ℕ+)
    (hN : (N : ℕ) = 2^e) (p : ZMod N → Fin W ≃ Fin W)
    (T : Matrix (ZMod N) (Fin W) ℂ) (hT : 0 < totalMass T)
    (event : ZMod N → Bool) :
    let original := transform N (permuteTarget p (transform N T))
    let compiled := radixCanonical e W N hN butterflyScale
      (permuteTarget p (radixCanonical e W N hN butterflyScale T))
    ∃ hO : 0 < totalMass original, ∃ hC : 0 < totalMass compiled,
      compiled = original ∧ weights compiled = weights original ∧
      eventLaw compiled hC event = eventLaw original hO event :=
  radix_original_observation e W N hN butterflyScale
    (butterflyScale_power e N hN) (canonicalHalfTurn e N hN) p T hT event

-- The canonical scale and root instantiate the finite unitary library
-- without an extra phase or normalization witness.
theorem butterflyScale_real : star butterflyScale = butterflyScale := by
  exact alphaReal (2 : ℕ+)

theorem butterflyScale_unit : butterflyScale*butterflyScale +
    butterflyScale*butterflyScale = 1 := by
  have h := alphaSquared (2 : ℕ+)
  change butterflyScale^2 = 1/(2:ℂ) at h
  rw [pow_two] at h
  linear_combination 2*h

theorem canonicalRoot_unit (N : ℕ+) : star (root N)*root N = 1 := by
  rw [DASHI.ShorDenseRootInterpretationExact.root_star_power,
    ← pow_succ, show (N:ℕ)-1+1 = (N:ℕ) by have h := N.pos; omega,
    (rootPrimitive N).pow_eq_one]

section JointCanonical
open DASHI.ShorTwoLevelResourceExact
open DASHI.ShorJointPermutationRealizationExact

def toCanonicalIndex (e : ℕ) (N : ℕ+) (hN : (N:ℕ)=2^e) :
    Fin (2^e) → ZMod N := fun i => ZMod.finEquiv N (Fin.cast hN.symm i)

def readCanonical (e W : ℕ) (N : ℕ+) (hN : (N:ℕ)=2^e)
    (T : Matrix (ZMod N) (Fin W) ℂ) : Table (2^e) W :=
  fun i j => T (toCanonicalIndex e N hN i) j

theorem readCanonical_fourier (e W : ℕ) (N : ℕ+) (hN : (N:ℕ)=2^e)
    (T : Matrix (ZMod N) (Fin W) ℂ) :
    literalTable butterflyScale (root N) e (readCanonical e W N hN T) =
      readCanonical e W N hN (transform N T) := by
  ext i j
  exact literalTable_canonical e W N hN butterflyScale
    (butterflyScale_power e N hN) T i j

-- One canonical joint trace for both Fourier stages and the actual
-- row-local permutation. No whole Fourier map as a primitive.
theorem canonical_joint_prefix (e W : ℕ) (N : ℕ+) (hN : (N:ℕ)=2^e)
    (p : ZMod N → Equiv.Perm (Fin W)) :
    ∃ s : Stages (2^e) W, ∀ T : Matrix (ZMod N) (Fin W) ℂ,
      jointRun s.trace (readCanonical e W N hN T) =
        readCanonical e W N hN
          (transform N (permuteTarget p (transform N T))) := by
  obtain ⟨s,h⟩ := joint_fourier_prefix (e := e) (W := W) butterflyScale (root N)
    butterflyScale_real butterflyScale_unit (canonicalRoot_unit N)
    (canonicalHalfTurn e N hN) (fun i => p (toCanonicalIndex e N hN i))
  refine ⟨s,?_⟩
  intro T
  rw [stages_exact,h,readCanonical_fourier]
  have hperm : (fun i j => readCanonical e W N hN (transform N T) i
      (p (toCanonicalIndex e N hN i) j)) =
      readCanonical e W N hN (permuteTarget p (transform N T)) := rfl
  rw [hperm,readCanonical_fourier]

-- The original clean-slot convention is 0 <-> 1+(base^x mod L).
-- This is a semantic Nat expression, not a claim that exponentiation
-- or the row-controlled swap costs one elementary physical gate.
def residueSlot (L base x : ℕ) (hL : 0 < L) : Fin (L+1) :=
  ⟨1+base^x % L,by have h := Nat.mod_lt (base^x) hL; omega⟩

def originalOracle (N : ℕ+) (L base : ℕ) (hL : 0 < L) :
    ZMod N → Equiv.Perm (Fin (L+1)) :=
  fun x => Equiv.swap 0 (residueSlot L base x.val hL)

theorem canonical_original_joint_prefix (e : ℕ) (N : ℕ+)
    (hN : (N:ℕ)=2^e) (L base : ℕ) (hL : 0 < L) :
    ∃ s : Stages (2^e) (L+1), ∀ T : Matrix (ZMod N) (Fin (L+1)) ℂ,
      jointRun s.trace (readCanonical e (L+1) N hN T) =
        readCanonical e (L+1) N hN
          (transform N (permuteTarget (originalOracle N L base hL) (transform N T))) :=
  canonical_joint_prefix e (L+1) N hN (originalOracle N L base hL)

-- Instantiate the deterministic compiled stages with the original
-- clean target and native modular-residue addressing convention.
def canonicalOriginalStages (e : ℕ) (N : ℕ+) (hN : (N:ℕ)=2^e)
    (L base : ℕ) (hL : 0 < L) : Stages (2^e) (L+1) :=
  binaryJointStages butterflyScale (root N)
    butterflyScale_real butterflyScale_unit (canonicalRoot_unit N)
    0 (fun i => residueSlot L base (toCanonicalIndex e N hN i).val hL)
    (fun i eq => by
      have h := congrArg Fin.val eq
      change 0 = 1 + base^(toCanonicalIndex e N hN i).val % L at h
      omega)

theorem canonicalOriginalStages_exact (e : ℕ) (N : ℕ+) (hN : (N:ℕ)=2^e)
    (L base : ℕ) (hL : 0 < L)
    (T : Matrix (ZMod N) (Fin (L+1)) ℂ) :
    jointRun (canonicalOriginalStages e N hN L base hL).trace
      (readCanonical e (L+1) N hN T) =
      readCanonical e (L+1) N hN
        (transform N (permuteTarget (originalOracle N L base hL) (transform N T))) := by
  rw [stages_exact]
  unfold canonicalOriginalStages
  rw [binaryJointStages_exact _ _ _ _ _ (canonicalHalfTurn e N hN)]
  rw [readCanonical_fourier]
  have hp : (fun i j => readCanonical e (L+1) N hN (transform N T) i
      (Equiv.swap 0 (residueSlot L base (toCanonicalIndex e N hN i).val hL) j)) =
      readCanonical e (L+1) N hN
        (permuteTarget (originalOracle N L base hL) (transform N T)) := rfl
  rw [hp,readCanonical_fourier]

theorem canonicalOriginalStages_count (e : ℕ) (N : ℕ+) (hN : (N:ℕ)=2^e)
    (L base : ℕ) (hL : 0 < L) :
    (canonicalOriginalStages e N hN L base hL).trace.length =
      2*((butterflyCount e+(outputTrace e).length)*(L+1))+2^e := by
  unfold canonicalOriginalStages
  exact binaryJointStages_count _ _ _ _ _ _ _ _

#print axioms canonicalOriginalStages_exact
#print axioms canonicalOriginalStages_count

#print axioms canonical_joint_prefix
#print axioms canonical_original_joint_prefix
end JointCanonical

#print axioms canonical_radix_original_observation

#print axioms literalTable_canonical
#print axioms radixCanonical_exact
#print axioms permuteTarget_mass
#print axioms radix_original_observation

#print axioms weights_normalized
#print axioms outcome_mass
#print axioms reachable_transformed_outcome_mass
end
end DASHI.ShorBornCumulativeWeldExact
