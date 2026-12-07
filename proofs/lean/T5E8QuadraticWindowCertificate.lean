import T5E8WindowThreeWay
import T5E8WindowRelativeInterior

/- Johl Brown / DASHI, ChatGPT-assisted.
   Exact rational-pair receiver for the existing Q(sqrt5) serialized
   window certificates. Uses original root and window semantics.
   Elser–Sloane, classical quadratic arithmetic and Farkas retain credit.
   Source-written; no kernel acceptance claimed. -/
namespace DASHI.T5E8QuadraticWindowCertificate
open DASHI.T5E8VoronoiRootCompleteness
open DASHI.T5E8LiteralWindow
open DASHI.T5E8WindowThreeWay
open scoped BigOperators
noncomputable section

abbrev Q5 := ℚ × ℚ
abbrev V5 := Fin 8 → Q5
def rational (a : ℚ) : Q5 := (a,0)
def radical : Q5 := (0,1)
def times (a b : Q5) : Q5 :=
  (a.1*b.1+5*a.2*b.2,a.1*b.2+a.2*b.1)
def read (a : Q5) : ℝ := (a.1 : ℝ)+(a.2 : ℝ)*s
def readV (a : V5) : R8 := fun i => read (a i)

@[simp] theorem read_zero : read 0 = 0 := by simp [read]
@[simp] theorem read_rat (a : ℚ) : read (rational a) = (a : ℝ) := by simp [read,rational]
@[simp] theorem read_radical : read radical = s := by simp [read,radical]
@[simp] theorem read_add (a b : Q5) : read (a+b) = read a+read b := by
  simp [read]; ring
@[simp] theorem read_sub (a b : Q5) : read (a-b) = read a-read b := by
  simp [read]; ring
@[simp] theorem read_neg (a : Q5) : read (-a) = -read a := by
  simp [read]; ring
@[simp] theorem read_times (a b : Q5) : read (times a b) = read a*read b := by
  simp [times,read]
  nlinarith [congrArg (fun t : ℝ => t*(a.2:ℝ)*(b.2:ℝ)) s_sq]

theorem read_sum {ι : Type*} (f : ι → Q5) (t : Finset ι) :
    read (∑ i ∈ t, f i) = ∑ i ∈ t, read (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih => simp [Finset.sum_insert hi,ih]

-- Exact sign on a+b sqrt5. All tests are rational. This is an executable
-- algebraic predicate, not a decision procedure on arbitrary reals.
def nn (a : Q5) : Bool :=
  if 0 ≤ a.1 then
    if 0 ≤ a.2 then true else decide (5*a.2*a.2 ≤ a.1*a.1)
  else
    if 0 ≤ a.2 then decide (a.1*a.1 ≤ 5*a.2*a.2) else false

theorem nn_iff (a : Q5) : nn a = true ↔ 0 ≤ read a := by
  unfold nn read
  have hs := s_pos
  have hsq : ((a.2:ℝ)*s)*((a.2:ℝ)*s) = 5*(a.2:ℝ)*(a.2:ℝ) := by
    nlinarith [congrArg (fun t : ℝ => t*(a.2:ℝ)*(a.2:ℝ)) s_sq]
  have ab : (0 ≤ a.1) ↔ (0 ≤ (a.1:ℝ)) := by norm_cast
  have bb : (0 ≤ a.2) ↔ (0 ≤ (a.2:ℝ)) := by norm_cast
  split <;> rename_i ha
  · have ar := ab.mp ha
    split <;> rename_i hb
    · have br := bb.mp hb
      simp only [true_iff]
      exact add_nonneg ar (mul_nonneg br hs.le)
    · have br : (a.2:ℝ) < 0 := lt_of_not_ge (fun h => hb (bb.mpr h))
      have bs : (a.2:ℝ)*s < 0 := mul_neg_of_neg_of_pos br hs
      simp only [decide_eq_true_eq]
      constructor
      · intro h
        have h' : 5*(a.2:ℝ)*(a.2:ℝ) ≤ (a.1:ℝ)*(a.1:ℝ) := by exact_mod_cast h
        by_contra hn
        have p := mul_neg_of_pos_of_neg (show 0 < (a.1:ℝ)-(a.2:ℝ)*s by linarith) (lt_of_not_ge hn)
        nlinarith
      · intro h
        have p := mul_nonneg (show 0 ≤ (a.1:ℝ)-(a.2:ℝ)*s by linarith) h
        exact_mod_cast (show 5*(a.2:ℝ)*(a.2:ℝ) ≤ (a.1:ℝ)*(a.1:ℝ) by nlinarith)
  · have ar : (a.1:ℝ) < 0 := lt_of_not_ge (fun h => ha (ab.mpr h))
    split <;> rename_i hb
    · have br := bb.mp hb
      have bs := mul_nonneg br hs.le
      simp only [decide_eq_true_eq]
      constructor
      · intro h
        have h' : (a.1:ℝ)*(a.1:ℝ) ≤ 5*(a.2:ℝ)*(a.2:ℝ) := by exact_mod_cast h
        by_contra hn
        have p := mul_neg_of_pos_of_neg (show 0 < (a.2:ℝ)*s-(a.1:ℝ) by linarith) (lt_of_not_ge hn)
        nlinarith
      · intro h
        have p := mul_nonneg (show 0 ≤ (a.2:ℝ)*s-(a.1:ℝ) by linarith) h
        exact_mod_cast (show (a.1:ℝ)*(a.1:ℝ) ≤ 5*(a.2:ℝ)*(a.2:ℝ) by nlinarith)
    · have br : (a.2:ℝ) < 0 := lt_of_not_ge (fun h => hb (bb.mpr h))
      have h := add_neg ar (mul_neg_of_neg_of_pos br hs)
      simp [not_le_of_gt h]

def pos (a : Q5) : Bool := !(nn (-a))
theorem pos_iff (a : Q5) : pos a = true ↔ 0 < read a := by
  unfold pos
  cases h : nn (-a) <;> simp [h]
  · have hn : ¬ 0 ≤ read (-a) := fun e => by
      have t := (nn_iff _).mpr e
      rw [h] at t
      contradiction
    rw [read_neg] at hn
    linarith
  · have hn := (nn_iff _).mp h
    rw [read_neg] at hn
    linarith

def K5 (x : V5) : V5 :=
  ![x 0+x 4+x 5+x 6+x 7,
    x 1-x 4+x 5+x 6-x 7,
    x 2-x 4-x 5+x 6+x 7,
    x 3-x 4+x 5-x 6+x 7,
    x 0-x 1-x 2-x 3-x 4,
    x 0+x 1-x 2+x 3-x 5,
    x 0+x 1+x 2-x 3-x 6,
    x 0-x 1+x 2+x 3-x 7]

theorem read_K (x : V5) : readV (K5 x) = K (readV x) := by
  funext i
  fin_cases i <;> simp [K5,K,readV]

def dot5 (x y : V5) : Q5 := ∑ i, times (x i) (y i)
def root5 (r : Z8) : V5 := fun i => rational (r i)
theorem read_root (r : Z8) : readV (root5 r) = real r := by
  funext i; simp [root5,readV,real]
theorem read_dot (x y : V5) : read (dot5 x y) = dot (readV x) (readV y) := by
  unfold dot5 dot readV
  rw [read_sum]
  simp

def liftEquation (u y : V5) : Prop :=
  ∀ i, K5 u i = times radical (u i-times (rational 2) (y i))

theorem lift_sound (u y : V5) (h : liftEquation u y) :
    internal (readV u) = readV y := by
  funext i
  have e := congrArg read (h i)
  have hk := congrFun (read_K u) i
  change read (K5 u i) = K (readV u) i at hk
  rw [hk,read_times,read_radical,read_sub,read_times,read_rat] at e
  change (1/2 : ℝ)*(read (u i)-(1/s)*K (readV u) i) = read (y i)
  rw [e]
  field_simp [ne_of_gt s_pos]
  <;> ring

-- Finite receiver on the literal signed source root codes.
instance (r : Z8) : Decidable (Root r) := by
  unfold Root Lattice normZ dotZ
  infer_instance

def RootBound (u : V5) (margin : Q5) (r : Z8) : Prop :=
  nn (rational 4-margin-dot5 u (root5 r)) = true

instance (u : V5) (margin : Q5) (r : Z8) : Decidable (RootBound u margin r) := by
  unfold RootBound
  infer_instance

def Bounds (u : V5) (margin : Q5) : Prop :=
  (∀ (i j : Fin 8) (a b : Bool), i ≠ j → Root (pairCode i j a b) →
    RootBound u margin (pairCode i j a b)) ∧
  (∀ a : Fin 8 → Bool, Root (halfCode a) → RootBound u margin (halfCode a))

instance (u : V5) (margin : Q5) : Decidable (Bounds u margin) := by
  unfold Bounds
  infer_instance

theorem bounds_sound (u : V5) (margin : Q5) (h : Bounds u margin) :
    ∀ r : Z8, Root r → dot (readV u) (real r) ≤ 4-read margin := by
  intro r hr
  have b : RootBound u margin r := by
    rcases root_has_code r hr with ⟨i,j,a,b,hij,rfl⟩ | ⟨a,rfl⟩
    · exact h.1 i j a b hij hr
    · exact h.2 a hr
  have e := (nn_iff _).mp b
  rw [read_sub,read_sub,read_rat,read_dot,read_root] at e
  norm_num at e
  linarith

theorem feasible (u y : V5) (h : liftEquation u y) (b : Bounds u 0) :
    Window (readV y) := by
  refine ⟨readV u,?_,lift_sound u y h⟩
  intro r hr
  have e := bounds_sound u 0 b r hr
  rw [read_zero] at e
  rw [hr.2]
  norm_num
  linarith

theorem interior (u y : V5) (margin : Q5) (h : liftEquation u y)
    (b : Bounds u margin) (p : pos margin = true) : StrictWindow (readV y) :=
  ⟨readV u,read margin,(pos_iff _).mp p,lift_sound u y h,bounds_sound u margin b⟩

def normal5 {n : ℕ} (r : Fin n → Z8) (a : Fin n → Q5) : V5 :=
  fun i => ∑ j, times (a j) (root5 (r j) i)
def mass5 {n : ℕ} (a : Fin n → Q5) : Q5 := ∑ j, a j
def gap5 {n : ℕ} (y : V5) (r : Fin n → Z8) (a : Fin n → Q5) : Q5 :=
  dot5 y (normal5 r a)-times (rational 4) (mass5 a)

theorem read_normal {n : ℕ} (r : Fin n → Z8) (a : Fin n → Q5) :
    readV (normal5 r a) = ∑ j, read (a j) • real (r j) := by
  funext i
  simp only [readV,normal5,read_sum,read_times,root5,read_rat,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,real]
  push_cast
  rfl

theorem read_gap {n : ℕ} (y : V5) (r : Fin n → Z8) (a : Fin n → Q5) :
    read (gap5 y r a) =
    dot (readV y) (∑ j, read (a j) • real (r j))-4*(∑ j,read (a j)) := by
  rw [gap5,read_sub,read_dot,read_normal,read_times,read_rat,mass5,read_sum]
  norm_num

def Annihilate (v : V5) : Prop := ∀ i, K5 v i = times (-radical) (v i)
theorem ann_sound (v : V5) (h : Annihilate v) : K (readV v) = (-s) • readV v := by
  funext i
  have e := congrArg read (h i)
  have hk := congrFun (read_K v) i
  change read (K5 v i) = K (readV v) i at hk
  rw [hk,read_times,read_neg,read_radical] at e
  exact e

theorem exterior {n : ℕ} (y : V5) (r : Fin n → Z8) (a : Fin n → Q5)
    (roots : ∀ j, Root (r j)) (weights : ∀ j, nn (a j) = true)
    (ann : Annihilate (normal5 r a)) (gap : pos (gap5 y r a) = true) :
    ¬ Window (readV y) := by
  apply farkas_reject _ r (fun j => read (a j)) roots
    (fun j => (nn_iff _).mp (weights j))
  · have h := ann_sound _ ann
    rw [read_normal] at h
    exact h
  · have g := (pos_iff _).mp gap
    rw [read_gap] at g
    linarith

theorem boundary {n : ℕ} (u y : V5) (r : Fin n → Z8) (a : Fin n → Q5)
    (h : liftEquation u y) (b : Bounds u 0)
    (roots : ∀ j, Root (r j)) (weights : ∀ j, nn (a j) = true)
    (ann : Annihilate (normal5 r a)) (mass : pos (mass5 a) = true)
    (gap : gap5 y r a = 0) : RadialBoundary (readV y) := by
  apply support_boundary _ (feasible u y h b) r (fun j => read (a j)) roots
    (fun j => (nn_iff _).mp (weights j))
  · have p := (pos_iff _).mp mass
    simpa [mass5,read_sum] using p
  · have h := ann_sound _ ann
    rw [read_normal] at h
    exact h
  · have e := congrArg read gap
    rw [read_gap,read_zero] at e
    linarith

end
end DASHI.T5E8QuadraticWindowCertificate
