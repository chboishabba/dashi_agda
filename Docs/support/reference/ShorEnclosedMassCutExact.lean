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
end DASHI.ShorEnclosedMassCutExact
