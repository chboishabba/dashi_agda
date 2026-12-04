import ShorRationalEnclosureAlgebraExact
import ShorBornMassEnclosureExact
import ShorDenseRootInterpretationExact

/-! Connect generic numerical certificates to the existing raw cut
consumer. Actual input enclosures and table interpretation remain
premises; a formal pair is not assumed faithful. -/
namespace DASHI.ShorEnclosedMassCutExact
open DASHI.ShorRationalEnclosureAlgebraExact
open DASHI.ShorBornMassEnclosureExact
open DASHI.ShorFiniteTicketMeasurementExact
open DASHI.ShorCertifiedIntervalObservationExact
open DASHI.ShorDenseRootInterpretationExact

def lower (b : Ball) : ℚ := b.center-b.radius
def upper (b : Ball) : ℚ := b.center+b.radius

theorem endpoints {b : Ball} {x : ℝ} (h : Contains b x) :
    (lower b : ℝ) ≤ x ∧ x ≤ (upper b : ℝ) := by
  have he := abs_le.mp h
  unfold lower upper
  push_cast
  constructor <;> linarith [he.1,he.2]

def cutBall : List Ball → ℕ → Ball
  | [], _ => point 0
  | _ :: _, 0 => point 0
  | b :: bs, n+1 => plus b (cutBall bs n)

theorem cutBall_sound (rows : List (Ball × ℝ))
    (h : ∀ r ∈ rows, Contains r.1 r.2) (i : ℕ) :
    Contains (cutBall (rows.map Prod.fst) i) (cut (rows.map Prod.snd) i) := by
  induction rows generalizing i with
  | nil => simpa [cutBall,cut] using point_sound 0
  | cons r rows ih =>
    have hr := h r (by simp)
    have ht : ∀ s ∈ rows, Contains s.1 s.2 := fun s hs => h s (by simp [hs])
    cases i with
    | zero => simpa [cutBall,cut] using point_sound 0
    | succ i =>
      simpa only [List.map_cons,cutBall,cut] using plus_sound hr (ih ht i)

theorem cut_full (ws : List ℝ) : cut ws ws.length = ws.sum := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [cut,ih]

-- All bounds are rational outputs of the same finite sum of enclosures.
def buildBounds (bs : List Ball) : RawBounds :=
  ⟨fun i => lower (cutBall bs i), fun i => upper (cutBall bs i),
   lower (cutBall bs bs.length), upper (cutBall bs bs.length)⟩

theorem buildBounds_sound (rows : List (Ball × ℝ))
    (h : ∀ r ∈ rows, Contains r.1 r.2)
    (pos : 0 < ( (buildBounds (rows.map Prod.fst)).totalLower : ℝ)) :
    RawCertified (rows.map Prod.snd) (rows.map Prod.snd).sum
      (buildBounds (rows.map Prod.fst)) := by
  have ht := endpoints (cutBall_sound rows h rows.length)
  have he : cut (rows.map Prod.snd) rows.length = (rows.map Prod.snd).sum := by
    simpa using cut_full (rows.map Prod.snd)
  rw [he] at ht
  refine ⟨pos, ?_, ?_, ?_, ?_⟩
  · simpa [buildBounds] using ht.1
  · simpa [buildBounds] using ht.2
  · intro i _
    exact (endpoints (cutBall_sound rows h i)).1
  · intro i _
    exact (endpoints (cutBall_sound rows h i)).2

theorem same_list_eval (z : ℂ) (p : List ℚ) :
    listEval z p = complexEval z p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp [listEval,complexEval,ih]

-- A formal degree-two normalization extension can have a kernel.
-- Example alpha=1/2: (-1/2,1) and (0,0) denote the same complex zero.
-- This prevents claiming canonical physical equality of the two slots.
theorem normalization_pair_collision :
    pairEval 1 (1/2) [(-1/2 : ℚ)] [1] =
      pairEval 1 (1/2) [] [] := by
  norm_num [pairEval,listEval]

theorem normalization_slots_distinct :
    (([(-1/2 : ℚ)],[1 : ℚ]) : List ℚ × List ℚ) ≠ ([],[]) := by
  simp

-- An executable bracket becomes a rational center-radius certificate.
def bracketBall (b : Bracket) : Ball :=
  ⟨(b.lo+b.hi)/2,(b.hi-b.lo)/2⟩

theorem sqrtBall_sound (r : ℚ) (b : Bracket) (h : SqrtSound r b) :
    Contains (bracketBall b) (Real.sqrt (r : ℝ)) := by
  unfold Contains bracketBall
  push_cast
  apply abs_le.mpr
  constructor <;> linarith [h.2.1,h.2.2]

#print axioms cutBall_sound
#print axioms buildBounds_sound
#print axioms same_list_eval
#print axioms normalization_pair_collision
#print axioms sqrtBall_sound

section Table
open DASHI.ShorCanonicalComplexCharacterExact
open DASHI.ShorBornCumulativeWeldExact
open scoped BigOperators
variable {Target : Type*} [Fintype Target]

def sumBall {I : Type*} (s : Finset I) (b : I → Ball) : Ball :=
  ⟨∑ i ∈ s, (b i).center, ∑ i ∈ s, (b i).radius⟩

theorem sumBall_sound {I : Type*} (s : Finset I) (b : I → Ball) (v : I → ℝ)
    (h : ∀ i ∈ s, Contains (b i) (v i)) :
    Contains (sumBall s b) (∑ i ∈ s, v i) := by
  unfold Contains sumBall
  push_cast
  rw [← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i hi => h i hi)

def rowBall {N : ℕ+} (R : Matrix (ZMod N) Target Rect) (i : ZMod N) : Ball :=
  sumBall Finset.univ (fun j => mass (R i j))

theorem rowBall_sound {N : ℕ+} (R : Matrix (ZMod N) Target Rect)
    (T : Matrix (ZMod N) Target ℂ)
    (h : ∀ i j, (R i j).sound (T i j)) (i : ZMod N) :
    Contains (rowBall R i) (rowMass T i) := by
  exact sumBall_sound Finset.univ _ _ (fun j _ => mass_sound (h i j))

def rowBalls {N : ℕ+} (R : Matrix (ZMod N) Target Rect) : List Ball :=
  List.ofFn (fun i : Fin (N : ℕ) => rowBall R (ZMod.finEquiv N i))

theorem rawBounds_from_table {N : ℕ+} (R : Matrix (ZMod N) Target Rect)
    (T : Matrix (ZMod N) Target ℂ) (h : ∀ i j, (R i j).sound (T i j))
    (pos : 0 < ((buildBounds (rowBalls R)).totalLower : ℝ)) :
    RawCertified (rawWeights T) (totalMass T) (buildBounds (rowBalls R)) := by
  let rows : List (Ball × ℝ) := List.ofFn
    (fun i : Fin (N : ℕ) => (rowBall R (ZMod.finEquiv N i), rowMass T (ZMod.finEquiv N i)))
  have hf : rows.map Prod.fst = rowBalls R := by
    simp [rows,rowBalls,List.map_ofFn,Function.comp_def]
  have hs : rows.map Prod.snd = rawWeights T := by
    simp [rows,rawWeights,List.map_ofFn,Function.comp_def]
  have hall : ∀ r ∈ rows, Contains r.1 r.2 := by
    intro r hr
    change r ∈ List.ofFn (fun i : Fin (N : ℕ) =>
      (rowBall R (ZMod.finEquiv N i), rowMass T (ZMod.finEquiv N i))) at hr
    rw [List.mem_ofFn'] at hr
    obtain ⟨i,rfl⟩ := hr
    exact rowBall_sound R T h _
  have hp : 0 < ((buildBounds (rows.map Prod.fst)).totalLower : ℝ) := by
    rw [hf]
    exact pos
  have hc := buildBounds_sound rows hall hp
  rw [hf,hs,rawWeights_total] at hc
  exact hc

theorem certified_from_table {N : ℕ+} (R : Matrix (ZMod N) Target Rect)
    (T : Matrix (ZMod N) Target ℂ) (h : ∀ i j, (R i j).sound (T i j))
    (pos : 0 < ((buildBounds (rowBalls R)).totalLower : ℝ))
    (eps : ℝ) (he : 0 ≤ eps)
    (width : ∀ i ≤ (rawWeights T).length,
      ((normalized (buildBounds (rowBalls R))).upper i : ℝ) -
      ((normalized (buildBounds (rowBalls R))).lower i : ℝ) ≤ eps) :
    Certified (weights T) (normalized (buildBounds (rowBalls R))) eps :=
  born_certified T _ (rawBounds_from_table R T h pos) eps he width

end Table

#print axioms rawBounds_from_table
#print axioms certified_from_table



section Acceptance
open DASHI.ShorCanonicalComplexCharacterExact
open DASHI.ShorBornCumulativeWeldExact
open DASHI.ShorGridLawCouplingExact
open scoped ENNReal
variable {Target : Type*} [Fintype Target]

-- Literal reference-table acceptance, not a native coefficient producer.
-- No positive-mass or numerical-width oracle is required by this check.
def acceptTable {N : ℕ+} (R : Matrix (ZMod N) Target Rect)
    (eps : ℚ) : Option Cuts :=
  acceptBounds (N : ℕ) (buildBounds (rowBalls R)) eps

theorem acceptTable_sound {N : ℕ+} (R : Matrix (ZMod N) Target Rect)
    (T : Matrix (ZMod N) Target ℂ) (h : ∀ i j, (R i j).sound (T i j))
    (eps : ℚ) (c : Cuts) (ha : acceptTable R eps = some c) :
    0 < totalMass T ∧ Certified (weights T) c (eps : ℝ) := by
  let b := buildBounds (rowBalls R)
  have ha' : acceptBounds (N : ℕ) b eps = some c := ha
  obtain ⟨hp,he⟩ := acceptBounds_exact _ _ _ _ ha'
  obtain ⟨hpos,hn,hwidth⟩ := paid_real _ _ _ hp
  have hc : RawCertified (rawWeights T) (totalMass T) b :=
    rawBounds_from_table R T h hpos
  have hlen : (rawWeights T).length = (N : ℕ) := by simp [rawWeights]
  refine ⟨hpos.trans_le hc.totalLo, ?_⟩
  rw [he]
  apply born_certified_from_precision T b hc eps hn
  intro i hi
  exact hwidth i (by simpa only [hlen] using hi)

-- Direct terminal numerical guarantee: the admitted bounds concern
-- this same original table; a refusal is not a new sampled outcome.
theorem acceptTable_refusal_bound {N : ℕ+}
    (R : Matrix (ZMod N) Target Rect) (T : Matrix (ZMod N) Target ℂ)
    (h : ∀ i j, (R i j).sound (T i j))
    (eps : ℚ) (c : Cuts) (ha : acceptTable R eps = some c)
    (d : ℕ) [NeZero d] :
    gridLaw (N : ℕ) c d none ≤
      ENNReal.ofReal (2*((N : ℕ)+1 : ℕ)*((eps : ℝ)+1/(d : ℝ))) := by
  obtain ⟨hm,hc⟩ := acceptTable_sound R T h eps c ha
  have hb := refusal_law_bound (weights T) (weights_nonnegative T hm)
    (weights_normalized T hm) c (eps : ℝ) hc d
  simpa only [weights_length T] using hb

end Acceptance

#print axioms acceptTable_sound
#print axioms acceptTable_refusal_bound



-- Whole-system closure: the numerical event receiver takes the literal
-- represented amplitude lists themselves. The complex table is defined
-- by their evaluation, not an independently supplied amplitude witness.
section RepresentedTable
open DASHI.ShorCanonicalComplexCharacterExact
open DASHI.ShorBornCumulativeWeldExact
open DASHI.ShorGridLawCouplingExact
open scoped ENNReal
variable {Target : Type*} [Fintype Target]

noncomputable def representedTable (M N : ℕ+)
    (t : Matrix (ZMod N) Target (List ℚ)) :
    Matrix (ZMod N) Target ℂ :=
  fun i j => complexEval (root M) (t i j)

def representedRects {N : ℕ+} (r : Rect)
    (t : Matrix (ZMod N) Target (List ℚ)) :
    Matrix (ZMod N) Target Rect :=
  fun i j => enclose r (t i j)

theorem representedRects_sound (M N : ℕ+) (r : Rect)
    (hr : r.sound (root M)) (t : Matrix (ZMod N) Target (List ℚ)) :
    ∀ i j, (representedRects r t i j).sound (representedTable M N t i j) := by
  intro i j
  simpa only [representedRects, representedTable, same_list_eval] using
    enclose_sound hr (t i j)

def acceptRepresentedTable {N : ℕ+} (r : Rect)
    (t : Matrix (ZMod N) Target (List ℚ)) (eps : ℚ) : Option Cuts :=
  acceptTable (representedRects r t) eps

theorem acceptRepresentedTable_sound (M N : ℕ+) (r : Rect)
    (hr : r.sound (root M)) (t : Matrix (ZMod N) Target (List ℚ))
    (eps : ℚ) (c : Cuts) (h : acceptRepresentedTable r t eps = some c) :
    0 < totalMass (representedTable M N t) ∧
      Certified (weights (representedTable M N t)) c (eps : ℝ) :=
  acceptTable_sound (representedRects r t) (representedTable M N t)
    (representedRects_sound M N r hr t) eps c h

theorem acceptRepresentedTable_refusal_bound (M N : ℕ+) (r : Rect)
    (hr : r.sound (root M)) (t : Matrix (ZMod N) Target (List ℚ))
    (eps : ℚ) (c : Cuts) (h : acceptRepresentedTable r t eps = some c)
    (d : ℕ) [NeZero d] :
    gridLaw (N : ℕ) c d none ≤
      ENNReal.ofReal (2*((N : ℕ)+1 : ℕ)*((eps : ℝ)+1/(d : ℝ))) :=
  acceptTable_refusal_bound (representedRects r t) (representedTable M N t)
    (representedRects_sound M N r hr t) eps c h d

end RepresentedTable

#print axioms representedRects_sound
#print axioms acceptRepresentedTable_sound
#print axioms acceptRepresentedTable_refusal_bound



-- The literal native forward-entry receipts identify the SAME original
-- DFT and hence its event law, not merely some represented table.
section ForwardReceipt
open Polynomial
open DASHI.ShorPolynomialReceiptWeldExact
open DASHI.ShorCanonicalComplexCharacterExact
open DASHI.ShorBornCumulativeWeldExact
open scoped BigOperators
variable {Target : Type*} [Fintype Target]

theorem enlarged_root_fourth (M N : ℕ+) (order : (M : ℕ) = 4*(N : ℕ)) :
    root M ^ 4 = root N := by
  unfold root
  rw [← Complex.exp_natCast_mul]
  congr 1
  have he : (M : ℂ) = 4*(N : ℂ) := by exact_mod_cast order
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast N.ne_zero
  rw [he]
  norm_num
  field_simp [hn] <;> ring

theorem forward_phase_eval (M N : ℕ+) (order : (M : ℕ) = 4*(N : ℕ))
    (i k : ZMod N) :
    ((X : ℚ[X])^(4*(i.val*k.val))).eval₂ (algebraMap ℚ ℂ) (root M) =
      character N (i*k) := by
  rw [eval₂_pow,eval₂_X,pow_mul,enlarged_root_fourth M N order]
  change root N ^ (i.val*k.val) = root N ^ (i*k).val
  rw [ZMod.val_mul]
  exact pow_eq_pow_mod (i.val*k.val) (rootPrimitive N).pow_eq_one

-- Raw expression is the native rawForwardSum under the same Fin/ZMod
-- index transport. It includes the actual alpha list and input lists.
noncomputable def forwardRaw {N : ℕ+} (a : List ℚ)
    (t : Matrix (ZMod N) Target (List ℚ)) (i : ZMod N) (j : Target) : ℚ[X] :=
  ∑ k : ZMod N, encode a * X^(4*(i.val*k.val)) * encode (t k j)

theorem forwardRaw_eval (M N : ℕ+) (order : (M : ℕ) = 4*(N : ℕ))
    (a : List ℚ) (ha : complexEval (root M) a = alpha N)
    (t : Matrix (ZMod N) Target (List ℚ)) (i : ZMod N) (j : Target) :
    (forwardRaw a t i j).eval₂ (algebraMap ℚ ℂ) (root M) =
      transform N (representedTable M N t) i j := by
  simp only [forwardRaw,eval₂_sum,eval₂_mul,complexEval_encode,
    eval₂_pow,eval₂_X,ha,transform,Matrix.mul_apply,literalEntry,representedTable]
  apply Finset.sum_congr rfl
  intro k _
  have hp := forward_phase_eval M N order i k
  rw [eval₂_pow,eval₂_X] at hp
  rw [hp]

theorem forward_table_correspondence (M N : ℕ+) (order : (M : ℕ) = 4*(N : ℕ))
    (a : List ℚ) (ha : complexEval (root M) a = alpha N)
    (t out quotient : Matrix (ZMod N) Target (List ℚ))
    (receipt : ∀ i j, forwardRaw a t i j =
      encode (out i j) + encode (modulusList M)*encode (quotient i j)) :
    representedTable M N out = transform N (representedTable M N t) := by
  ext i j
  exact (conserved_root_eval M _ _ _ (receipt i j)).symm.trans
    (forwardRaw_eval M N order a ha t i j)

-- Terminal theorem on the ORIGINAL physical Fourier transform.
-- The native source supplies receipts, the analytic positive alpha
-- theorem supplies ha, and the root rectangle supplies hr.
theorem accept_forward_receipts_sound (M N : ℕ+) (order : (M : ℕ) = 4*(N : ℕ))
    (a : List ℚ) (ha : complexEval (root M) a = alpha N)
    (t out quotient : Matrix (ZMod N) Target (List ℚ))
    (receipt : ∀ i j, forwardRaw a t i j =
      encode (out i j) + encode (modulusList M)*encode (quotient i j))
    (r : Rect) (hr : r.sound (root M)) (eps : ℚ) (c : Cuts)
    (accepted : acceptRepresentedTable r out eps = some c) :
    0 < totalMass (transform N (representedTable M N t)) ∧
      Certified (weights (transform N (representedTable M N t))) c (eps : ℝ) := by
  rw [← forward_table_correspondence M N order a ha t out quotient receipt]
  exact acceptRepresentedTable_sound M N r hr out eps c accepted

end ForwardReceipt

#print axioms forward_table_correspondence
#print axioms accept_forward_receipts_sound

end DASHI.ShorEnclosedMassCutExact
