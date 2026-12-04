import ShorTwoLevelResourceExact
import Mathlib.GroupTheory.Perm.Sign

/-!
Cut50: a generic realization theorem for finite coordinate permutations
in the declared arbitrary two-coordinate mathematical library. This is
not a synthesis in a fixed elementary qubit gate set, nor a bound on
physical gate cost. The constructive task-specific permutation producer
and its cost are not supplied by this existence proof.
-/
namespace DASHI.ShorJointPermutationRealizationExact
open DASHI.ShorTwoLevelResourceExact
open Matrix
noncomputable section

def swapMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => if i = j then 0 else 1

theorem swapMatrix_left : swapMatrixᴴ * swapMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [swapMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Matrix.one_apply]

theorem swapMatrix_right : swapMatrix * swapMatrixᴴ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [swapMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Matrix.one_apply]

def swapGate {Q : ℕ} (i j : Fin Q) (hne : i ≠ j) : Gate Q :=
  ⟨i, j, hne, swapMatrix, swapMatrix_left, swapMatrix_right⟩

theorem swapGate_action {Q W : ℕ} (i j : Fin Q) (hne : i ≠ j)
    (T : Table Q W) (x : Fin Q) (k : Fin W) :
    act (swapGate i j hne) T x k = T (Equiv.swap i j x) k := by
  by_cases hi : x = i
  · subst x
    simp [act, swapGate, outputPair, pairInput, swapMatrix, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Equiv.swap_apply_left]
  · by_cases hj : x = j
    · subst x
      simp [act, swapGate, outputPair, pairInput, swapMatrix, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, Ne.symm hne, Equiv.swap_apply_right]
    · simp [act, swapGate, hi, hj, Equiv.swap_apply_of_ne_of_ne hi hj]

-- Existing Mathlib swap induction supplies the full finite permutation
-- factorization theorem. The trace realizes the literal pullback on
-- every column and every input, not just a basis-state test.
theorem permutation_realization {Q W : ℕ} (p : Equiv.Perm (Fin Q)) :
    ∃ gs : List (Gate Q), ∀ (T : Table Q W) (i : Fin Q) (k : Fin W),
      run gs T i k = T (p i) k := by
  induction p using Equiv.Perm.swap_induction_on with
  | one => exact ⟨[], fun T i k => rfl⟩
  | swap_mul f x y hne ih =>
    obtain ⟨gs, hgs⟩ := ih
    refine ⟨swapGate x y hne :: gs, ?_⟩
    intro T i k
    change run gs (act (swapGate x y hne) T) i k = _
    rw [hgs, swapGate_action]
    rfl

-- The logical output addresses of the actual recursive compiler
-- are a finite permutation, not an independently supplied shuffle.
def logicalFin (e : ℕ) (k : Fin (2^e)) : Fin (2^e) :=
  ⟨logicalAddress e k.val, logicalAddress_bound e k.val k.isLt⟩

theorem logicalFin_injective (e : ℕ) : Function.Injective (logicalFin e) := by
  intro i j h
  apply Fin.ext
  exact logicalAddress_injective e i.val j.val i.isLt j.isLt (congrArg Fin.val h)

def logicalPerm (e : ℕ) : Equiv.Perm (Fin (2^e)) :=
  Equiv.ofBijective (logicalFin e)
    ⟨logicalFin_injective e, Finite.surjective_of_injective (logicalFin e) (logicalFin_injective e)⟩

-- Reuse the existing finite transposition realization, rather than
-- postulating the address gather as an elementary operator.
theorem logical_output_realization (e W : ℕ) :
    ∃ gs : List (Gate (2^e)), ∀ (T : Table (2^e) W) k j,
      run gs T k j = T (logicalFin e k) j := by
  exact permutation_realization (W := W) (logicalPerm e)

-- Apply the recursive trace per column, retaining the physical row
-- chart. Its natural-order receiver is now an actual swap realization.
def addressedTable (a w : ℂ) (e : ℕ) (T : Table (2^e) W) : Table (2^e) W :=
  fun i j => addressRun a (addressCompile e w id)
    (fun k => if hk : k < 2^e then T ⟨k,hk⟩ j else 0) i.val

theorem addressed_output_exact (a w : ℂ) (e W : ℕ)
    (ht : HalfTurn e w) :
    ∃ gs : List (Gate (2^e)), ∀ T : Table (2^e) W,
      run gs (addressedTable a w e T) = literalTable a w e T := by
  obtain ⟨gs,hgs⟩ := logical_output_realization e W
  refine ⟨gs,?_⟩
  intro T
  ext k j
  rw [hgs]
  exact addressCompile_fourier a w e
    (fun i => if hi : i < 2^e then T ⟨i,hi⟩ j else 0) ht k.val k.isLt

-- Explicit finite Gate trace from the existing compiler, followed
-- by the existing output permutation theorem. The Fourier part has
-- the derived exact length; the swap witness is separately counted.
theorem finite_fourier_realization (a w : ℂ) (e W : ℕ)
    (ha : star a = a) (hs : a*a+a*a = 1) (hw : star w*w = 1)
    (ht : HalfTurn e w) :
    ∃ swaps : List (Gate (2^e)),
      ∀ T : Table (2^e) W,
        run (binaryGateTrace a w e ha hs hw ++ swaps) T =
          literalTable a w e T := by
  obtain ⟨gs,hgs⟩ := logical_output_realization e W
  refine ⟨gs,?_⟩
  intro T
  ext k j
  rw [run_append,hgs]
  exact binaryGateTrace_fourier a w e ha hs hw ht T k j

theorem finite_fourier_core_cost (a w : ℂ) (e W : ℕ)
    (ha : star a = a) (hs : a*a+a*a = 1) (hw : star w*w = 1)
    (T : Table (2^e) W) :
    (classicalRun (binaryGateTrace a w e ha hs hw) T).2.1 =
      butterflyCount e * (W*2) ∧
    (classicalRun (binaryGateTrace a w e ha hs hw) T).2.2 =
      butterflyCount e * (W*4) := by
  rw [trace_adds,trace_muls,binaryGateTrace_count]
  exact ⟨rfl,rfl⟩

-- The generic Gate evaluator uses four products; the shared-twiddle
-- reference uses three. These are distinct implementations of one
-- operator and must not be conflated in resource receipts.
#print axioms finite_fourier_realization
#print axioms finite_fourier_core_cost

#print axioms logicalFin_injective
#print axioms logical_output_realization
#print axioms addressed_output_exact

-- The joint coordinate chart makes the preceding theorem available to
-- permutations of full finite tables. This is a finite linear-algebra
-- result; no particular algorithmic or physical cost is inferred.
theorem joint_permutation_realization {Q W : ℕ}
    (p : Equiv.Perm (Fin Q × Fin W)) :
    ∃ gs : List (Gate (Q*W)), ∀ (T : Table Q W) (i : Fin Q) (k : Fin W),
      jointRun gs T i k = T (p (i,k)).1 (p (i,k)).2 := by
  let e : Fin Q × Fin W ≃ Fin (Q*W) := jointIndex
  let p' : Equiv.Perm (Fin (Q*W)) := e.symm.trans (p.trans e)
  obtain ⟨gs, hgs⟩ := permutation_realization (W := 1) p'
  refine ⟨gs, ?_⟩
  intro T i k
  change run gs (flatten T) (e (i,k)) 0 = _
  rw [hgs]
  simp [p', flatten, e]

-- Source-independent staged accounting in the corrected model.
-- Only traces already supplied with their own semantic realization
-- can use this composition. Measurement and other overhead are not
-- made into free linear gates.
structure Stages (Q W : ℕ) where
  preparation interaction transform : List (Gate (Q*W))

def Stages.trace {Q W : ℕ} (s : Stages Q W) :=
  s.preparation ++ s.interaction ++ s.transform

def Stages.execute {Q W : ℕ} (s : Stages Q W) (T : Table Q W) :=
  jointRun s.transform (jointRun s.interaction (jointRun s.preparation T))

theorem joint_append {Q W : ℕ} (as bs : List (Gate (Q*W))) (T : Table Q W) :
    jointRun (as ++ bs) T = jointRun bs (jointRun as T) := by
  simp only [jointRun, run_append, flatten_unflatten]

theorem stages_exact {Q W : ℕ} (s : Stages Q W) (T : Table Q W) :
    jointRun s.trace T = s.execute T := by
  simp [Stages.trace, Stages.execute, joint_append]

theorem stages_cost {Q W : ℕ} (s : Stages Q W) (T : Table Q W) :
    (jointClassical s.trace T).1 = s.execute T ∧
    (jointClassical s.trace T).2.1 =
      2*(s.preparation.length+s.interaction.length+s.transform.length) ∧
    (jointClassical s.trace T).2.2 =
      4*(s.preparation.length+s.interaction.length+s.transform.length) := by
  obtain ⟨h, ha, hm⟩ := jointClassical_exact s.trace T
  refine ⟨h.trans (stages_exact s T), ?_, ?_⟩
  · simpa [Stages.trace, Nat.mul_comm, Nat.add_assoc] using ha
  · simpa [Stages.trace, Nat.mul_comm, Nat.add_assoc] using hm

#print axioms permutation_realization
#print axioms joint_permutation_realization
#print axioms stages_cost
end
end DASHI.ShorJointPermutationRealizationExact
