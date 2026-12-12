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

-- Deterministic output correction, using the same greedy current
-- address / inverse-address update as the reference compiler.
def pullRows {Q W : ℕ} (p : Equiv.Perm (Fin Q)) (T : Table Q W) : Table Q W :=
  fun i j => T (p i) j

def routeRows {Q : ℕ} (goal : Equiv.Perm (Fin Q)) :
    List (Fin Q) → Equiv.Perm (Fin Q) → List (Gate Q) × Equiv.Perm (Fin Q)
  | [], cur => ([],cur)
  | i::is, cur =>
    let j := cur.symm (goal i)
    if h : i = j then routeRows goal is cur
    else
      let next := (Equiv.swap i j).trans cur
      let rest := routeRows goal is next
      (swapGate i j h :: rest.1,rest.2)

theorem routeRows_replay {Q W : ℕ} (goal : Equiv.Perm (Fin Q))
    (is : List (Fin Q)) (cur : Equiv.Perm (Fin Q)) (T : Table Q W) :
    run (routeRows goal is cur).1 (pullRows cur T) =
      pullRows (routeRows goal is cur).2 T := by
  induction is generalizing cur with
  | nil => rfl
  | cons i is ih =>
    let j := cur.symm (goal i)
    by_cases h : i = j
    · simpa only [routeRows,dif_pos h] using ih cur
    · simp only [routeRows,dif_neg h]
      let next := (Equiv.swap i j).trans cur
      have hp : act (swapGate i j h) (pullRows cur T) = pullRows next T := by
        ext x k
        rw [swapGate_action]
        rfl
      change run (routeRows goal is next).1
        (act (swapGate i j h) (pullRows cur T)) =
          pullRows (routeRows goal is next).2 T
      rw [hp,ih next]

-- Fixing one index cannot disturb a previously correct index,
-- because both the target and current address maps are injective.
theorem routeRows_fixed {Q : ℕ} (goal : Equiv.Perm (Fin Q))
    (is : List (Fin Q)) (cur : Equiv.Perm (Fin Q)) (x : Fin Q)
    (hx : x ∈ is ∨ cur x = goal x) :
    (routeRows goal is cur).2 x = goal x := by
  induction is generalizing cur with
  | nil => simpa [routeRows] using hx
  | cons i is ih =>
    let j := cur.symm (goal i)
    have hj : cur j = goal i := cur.apply_symm_apply _
    by_cases h : i = j
    · simp only [routeRows,dif_pos h]
      apply ih cur
      rcases hx with hx | hx
      · rcases List.mem_cons.mp hx with rfl | hm
        · exact Or.inr ((congrArg cur h).trans hj)
        · exact Or.inl hm
      · exact Or.inr hx
    · simp only [routeRows,dif_neg h]
      let next := (Equiv.swap i j).trans cur
      have fixedI : next i = goal i := by
        simp [next,Equiv.swap_apply_left,hj]
      apply ih next
      rcases hx with hx | hx
      · rcases List.mem_cons.mp hx with rfl | hm
        · exact Or.inr fixedI
        · exact Or.inl hm
      · by_cases hi : x = i
        · subst x; exact Or.inr fixedI
        · have hne : x ≠ j := by
            intro eq
            apply hi
            apply goal.injective
            exact hx.symm.trans ((congrArg cur eq).trans hj)
          exact Or.inr (by
            change cur (Equiv.swap i j x) = goal x
            rw [Equiv.swap_apply_of_ne_of_ne hi hne,hx])

theorem routeRows_bound {Q : ℕ} (goal : Equiv.Perm (Fin Q))
    (is : List (Fin Q)) (cur : Equiv.Perm (Fin Q)) :
    (routeRows goal is cur).1.length ≤ is.length := by
  induction is generalizing cur with
  | nil => simp [routeRows]
  | cons i is ih =>
    by_cases h : i = cur.symm (goal i)
    · simp only [routeRows,dif_pos h,List.length_cons]
      exact (ih cur).trans (Nat.le_succ _)
    · simp only [routeRows,dif_neg h,List.length_cons]
      exact Nat.succ_le_succ (ih _)

def outputTrace (e : ℕ) : List (Gate (2^e)) :=
  (routeRows (logicalPerm e) (List.finRange (2^e)) (Equiv.refl _)).1

theorem outputTrace_exact (e W : ℕ) (T : Table (2^e) W) :
    run (outputTrace e) T = pullRows (logicalPerm e) T := by
  have h := routeRows_replay (W := W) (logicalPerm e)
    (List.finRange (2^e)) (Equiv.refl _) T
  have hp : (routeRows (logicalPerm e) (List.finRange (2^e)) (Equiv.refl _)).2 =
      logicalPerm e := by
    ext i
    apply routeRows_fixed
    exact Or.inl (by simp)
  simpa [outputTrace,pullRows,hp] using h

theorem outputTrace_bound (e : ℕ) : (outputTrace e).length ≤ 2^e := by
  simpa [outputTrace,List.length_finRange] using
    routeRows_bound (logicalPerm e) (List.finRange (2^e)) (Equiv.refl _)

#print axioms routeRows_replay
#print axioms routeRows_fixed
#print axioms outputTrace_exact
#print axioms outputTrace_bound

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
  refine ⟨outputTrace e,?_⟩
  intro T
  rw [run_append,outputTrace_exact]
  ext k j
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

-- A row operator acts separately on every target fibre. Lift it
-- into the existing joint coordinate chart, not a new tensor model.
def liftColumn {Q W : ℕ} (g : Gate Q) (k : Fin W) : Gate (Q*W) where
  i := jointIndex (g.i,k)
  j := jointIndex (g.j,k)
  apart := fun eq => g.apart (congrArg Prod.fst (jointIndex.injective eq))
  u := g.u
  unitaryLeft := g.unitaryLeft
  unitaryRight := g.unitaryRight

theorem liftColumn_action {Q W : ℕ} (g : Gate Q) (k : Fin W)
    (T : Table Q W) (i : Fin Q) (l : Fin W) :
    jointRun [liftColumn g k] T i l =
      if l = k then act g T i l else T i l := by
  by_cases hl : l = k
  · subst l
    by_cases hi : i = g.i
    · subst i
      simp [jointRun,run,unflatten,flatten,liftColumn,act,outputPair,pairInput,
        g.apart,Ne.symm g.apart]
    · by_cases hj : i = g.j
      · subst i
        simp [jointRun,run,unflatten,flatten,liftColumn,act,outputPair,pairInput,
          g.apart,Ne.symm g.apart]
      · simp [jointRun,run,unflatten,flatten,liftColumn,act,hi,hj]
  · have h1 : jointIndex (i,l) ≠ jointIndex (g.i,k) :=
      fun eq => hl (congrArg Prod.snd (jointIndex.injective eq))
    have h2 : jointIndex (i,l) ≠ jointIndex (g.j,k) :=
      fun eq => hl (congrArg Prod.snd (jointIndex.injective eq))
    simp [jointRun,run,unflatten,flatten,liftColumn,act,h1,h2,hl]

def columnSweep {Q W : ℕ} (g : Gate Q) (ks : List (Fin W)) :
    List (Gate (Q*W)) := ks.map (liftColumn g)

-- Exact disjoint-fibre replay, with every column visited once.
theorem columnSweep_action {Q W : ℕ} (g : Gate Q) (ks : List (Fin W))
    (nd : ks.Nodup) (T : Table Q W) (i : Fin Q) (l : Fin W) :
    jointRun (columnSweep g ks) T i l =
      if l ∈ ks then act g T i l else T i l := by
  induction ks generalizing T with
  | nil => simp [columnSweep,jointRun,run,unflatten_flatten]
  | cons k ks ih =>
    have hn := List.nodup_cons.mp nd
    let U := jointRun [liftColumn g k] T
    have hU : ∀ x y, U x y = if y = k then act g T x y else T x y :=
      liftColumn_action g k T
    change jointRun ([liftColumn g k] ++ columnSweep g ks) T i l = _
    rw [joint_append,ih hn.2]
    change (if l ∈ ks then act g U i l else U i l) = _
    by_cases hl : l ∈ ks
    · have hne : l ≠ k := fun eq => hn.1 (eq ▸ hl)
      have hrow : ∀ x, U x l = T x l := by intro x; simp [hU,hne]
      have ha : act g U i l = act g T i l := by
        unfold act outputPair pairInput
        simp only [hrow]
      simp [hl,ha]
    · simp [hl,hU,List.mem_cons]

def liftRow {Q W : ℕ} (g : Gate Q) : List (Gate (Q*W)) :=
  columnSweep g (List.finRange W)

theorem liftRow_exact {Q W : ℕ} (g : Gate Q) (T : Table Q W) :
    jointRun (liftRow g) T = act g T := by
  ext i j
  rw [liftRow,columnSweep_action g _ (List.nodup_finRange W)]
  simp

def liftRows {Q W : ℕ} (gs : List (Gate Q)) : List (Gate (Q*W)) :=
  gs.flatMap liftRow

theorem liftRows_exact {Q W : ℕ} (gs : List (Gate Q)) (T : Table Q W) :
    jointRun (liftRows gs) T = run gs T := by
  induction gs generalizing T with
  | nil => exact unflatten_flatten T
  | cons g gs ih =>
    change jointRun (liftRow g ++ liftRows gs) T = run gs (act g T)
    rw [joint_append,liftRow_exact,ih]

theorem liftRows_count {Q W : ℕ} (gs : List (Gate Q)) :
    (liftRows (W := W) gs).length = gs.length*W := by
  induction gs with
  | nil => simp [liftRows]
  | cons g gs ih =>
    simp [liftRows,liftRow,columnSweep,List.length_finRange] at *
    omega

-- Row-local permutation, already used by the original native oracle.
def targetPermutation {Q W : ℕ} (p : Fin Q → Equiv.Perm (Fin W)) :
    Equiv.Perm (Fin Q × Fin W) where
  toFun x := (x.1,p x.1 x.2)
  invFun x := (x.1,(p x.1).symm x.2)
  left_inv x := by simp
  right_inv x := by simp

-- Complete joint-library prefix on the same original finite table.
-- The row permutation and oracle witnesses are still existential;
-- their actual instruction-list lengths are retained, not assumed.
theorem joint_fourier_prefix {e W : ℕ} (a w : ℂ)
    (ha : star a = a) (hs : a*a+a*a = 1) (hw : star w*w = 1)
    (ht : HalfTurn e w) (p : Fin (2^e) → Equiv.Perm (Fin W)) :
    ∃ s : Stages (2^e) W, ∀ T : Table (2^e) W,
      s.execute T = literalTable a w e
        (fun i j => literalTable a w e T i (p i j)) := by
  obtain ⟨swaps,hF⟩ := finite_fourier_realization a w e W ha hs hw ht
  let ft := liftRows (W := W) (binaryGateTrace a w e ha hs hw ++ swaps)
  have hf : ∀ T : Table (2^e) W, jointRun ft T = literalTable a w e T :=
    fun T => (liftRows_exact _ T).trans (hF T)
  obtain ⟨oracle,ho⟩ := joint_permutation_realization (targetPermutation p)
  refine ⟨⟨ft,oracle,ft⟩,?_⟩
  intro T
  unfold Stages.execute
  rw [hf,hf]
  congr 1
  ext i j
  exact ho _ i j

-- Concrete row-local oracle: one joint transposition per exponent
-- address, with disjoint support across rows. This is an addressed
-- library count, not an elementary arithmetic/quantum gate count.
def oracleGate {Q W : ℕ} (clean : Fin W) (target : Fin Q → Fin W)
    (apart : ∀ i, clean ≠ target i) (i : Fin Q) : Gate (Q*W) :=
  swapGate (jointIndex (i,clean)) (jointIndex (i,target i))
    (fun eq => apart i (congrArg Prod.snd (jointIndex.injective eq)))

theorem oracleGate_action {Q W : ℕ} (clean : Fin W) (target : Fin Q → Fin W)
    (apart : ∀ i, clean ≠ target i) (i : Fin Q)
    (T : Table Q W) (x : Fin Q) (j : Fin W) :
    jointRun [oracleGate clean target apart i] T x j =
      if x = i then T x (Equiv.swap clean (target x) j) else T x j := by
  change act (oracleGate clean target apart i) (flatten T)
    (jointIndex (x,j)) 0 = _
  unfold oracleGate
  rw [swapGate_action]
  by_cases hx : x = i
  · subst x
    by_cases hj : j = clean
    · subst j
      simp [flatten,Equiv.swap_apply_left]
    · by_cases hk : j = target i
      · subst j
        simp [flatten,Equiv.swap_apply_right]
      · have h1 : jointIndex (i,j) ≠ jointIndex (i,clean) :=
          fun eq => hj (congrArg Prod.snd (jointIndex.injective eq))
        have h2 : jointIndex (i,j) ≠ jointIndex (i,target i) :=
          fun eq => hk (congrArg Prod.snd (jointIndex.injective eq))
        simp [flatten,Equiv.swap_apply_of_ne_of_ne h1 h2,
          Equiv.swap_apply_of_ne_of_ne hj hk]
  · have h1 : jointIndex (x,j) ≠ jointIndex (i,clean) :=
      fun eq => hx (congrArg Prod.fst (jointIndex.injective eq))
    have h2 : jointIndex (x,j) ≠ jointIndex (i,target i) :=
      fun eq => hx (congrArg Prod.fst (jointIndex.injective eq))
    simp [hx,flatten,Equiv.swap_apply_of_ne_of_ne h1 h2]

def oracleSweep {Q W : ℕ} (clean : Fin W) (target : Fin Q → Fin W)
    (apart : ∀ i, clean ≠ target i) (is : List (Fin Q)) :
    List (Gate (Q*W)) := is.map (oracleGate clean target apart)

theorem oracleSweep_action {Q W : ℕ} (clean : Fin W) (target : Fin Q → Fin W)
    (apart : ∀ i, clean ≠ target i) (is : List (Fin Q)) (nd : is.Nodup)
    (T : Table Q W) (x : Fin Q) (j : Fin W) :
    jointRun (oracleSweep clean target apart is) T x j =
      if x ∈ is then T x (Equiv.swap clean (target x) j) else T x j := by
  induction is generalizing T with
  | nil => simp [oracleSweep,jointRun,run,unflatten_flatten]
  | cons i is ih =>
    have hn := List.nodup_cons.mp nd
    change jointRun ([oracleGate clean target apart i] ++
      oracleSweep clean target apart is) T x j = _
    rw [joint_append,ih hn.2]
    by_cases hx : x ∈ is
    · have hne : x ≠ i := fun eq => hn.1 (eq ▸ hx)
      simp [hx,hne,oracleGate_action]
    · simp [hx,oracleGate_action,List.mem_cons]

def actualOracleTrace {Q W : ℕ} (clean : Fin W) (target : Fin Q → Fin W)
    (apart : ∀ i, clean ≠ target i) : List (Gate (Q*W)) :=
  oracleSweep clean target apart (List.finRange Q)

theorem actualOracleTrace_exact {Q W : ℕ} (clean : Fin W)
    (target : Fin Q → Fin W) (apart : ∀ i, clean ≠ target i)
    (T : Table Q W) :
    jointRun (actualOracleTrace clean target apart) T =
      fun i j => T i (Equiv.swap clean (target i) j) := by
  ext i j
  rw [actualOracleTrace,oracleSweep_action clean target apart _
    (List.nodup_finRange Q)]
  simp

theorem actualOracleTrace_count {Q W : ℕ} (clean : Fin W)
    (target : Fin Q → Fin W) (apart : ∀ i, clean ≠ target i) :
    (actualOracleTrace clean target apart).length = Q := by
  simp [actualOracleTrace,oracleSweep,List.length_finRange]

-- Full staged trace with a literal oracle, not an existential
-- oracle witness. Only the output Fourier reorder is existential.
theorem joint_clean_prefix {e W : ℕ} (a w : ℂ)
    (ha : star a = a) (hs : a*a+a*a = 1) (hw : star w*w = 1)
    (ht : HalfTurn e w) (clean : Fin W) (target : Fin (2^e) → Fin W)
    (apart : ∀ i, clean ≠ target i) :
    ∃ s : Stages (2^e) W, s.interaction = actualOracleTrace clean target apart ∧
      ∀ T : Table (2^e) W,
      s.execute T = literalTable a w e
        (fun i j => literalTable a w e T i (Equiv.swap clean (target i) j)) := by
  obtain ⟨swaps,hF⟩ := finite_fourier_realization a w e W ha hs hw ht
  let ft := liftRows (W := W) (binaryGateTrace a w e ha hs hw ++ swaps)
  have hf : ∀ T : Table (2^e) W, jointRun ft T = literalTable a w e T :=
    fun T => (liftRows_exact _ T).trans (hF T)
  refine ⟨⟨ft,actualOracleTrace clean target apart,ft⟩,rfl,?_⟩
  intro T
  unfold Stages.execute
  rw [hf,hf,actualOracleTrace_exact]

-- The final trace is now an actual constructor, not merely an
-- existential circuit. All costs below use its literal list length.
def binaryJointStages {e W : ℕ} (a w : ℂ)
    (ha : star a = a) (hs : a*a+a*a = 1) (hw : star w*w = 1)
    (clean : Fin W) (target : Fin (2^e) → Fin W)
    (apart : ∀ i, clean ≠ target i) : Stages (2^e) W :=
  let ft := liftRows (W := W)
    (binaryGateTrace a w e ha hs hw ++ outputTrace e)
  ⟨ft,actualOracleTrace clean target apart,ft⟩

theorem binaryJointStages_exact {e W : ℕ} (a w : ℂ)
    (ha : star a = a) (hs : a*a+a*a = 1) (hw : star w*w = 1)
    (ht : HalfTurn e w) (clean : Fin W) (target : Fin (2^e) → Fin W)
    (apart : ∀ i, clean ≠ target i) (T : Table (2^e) W) :
    (binaryJointStages a w ha hs hw clean target apart).execute T =
      literalTable a w e
        (fun i j => literalTable a w e T i (Equiv.swap clean (target i) j)) := by
  have hf : ∀ U : Table (2^e) W,
      jointRun (liftRows (W := W)
        (binaryGateTrace a w e ha hs hw ++ outputTrace e)) U =
        literalTable a w e U := by
    intro U
    rw [liftRows_exact,run_append,outputTrace_exact]
    ext k j
    exact binaryGateTrace_fourier a w e ha hs hw ht U k j
  unfold binaryJointStages Stages.execute
  rw [hf,hf,actualOracleTrace_exact]

theorem binaryJointStages_count {e W : ℕ} (a w : ℂ)
    (ha : star a = a) (hs : a*a+a*a = 1) (hw : star w*w = 1)
    (clean : Fin W) (target : Fin (2^e) → Fin W)
    (apart : ∀ i, clean ≠ target i) :
    (binaryJointStages a w ha hs hw clean target apart).trace.length =
      2*((butterflyCount e+(outputTrace e).length)*W)+2^e := by
  simp only [binaryJointStages,Stages.trace,List.length_append,
    liftRows_count,binaryGateTrace_count,actualOracleTrace_count]
  ring

#print axioms binaryJointStages_exact
#print axioms binaryJointStages_count

#print axioms actualOracleTrace_exact
#print axioms actualOracleTrace_count
#print axioms joint_clean_prefix

#print axioms liftColumn_action
#print axioms liftRows_exact
#print axioms liftRows_count
#print axioms joint_fourier_prefix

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
