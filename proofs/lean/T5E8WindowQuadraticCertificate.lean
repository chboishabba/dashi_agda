import T5E8WindowThreeWay
import Mathlib

/-!
Johl Brown / DASHI, ChatGPT-assisted. Exact semantic consumer for the
original Elser–Sloane window certificates over Q(sqrt(5)).
Classical E8, Farkas and quadratic field arithmetic retain attribution.
No floating comparisons, no reconstructed window. Source-written;
kernel acceptance and normalization-cost qualification outstanding.
-/
namespace DASHI.T5E8WindowQuadraticCertificate
open DASHI.T5E8VoronoiRootCompleteness
open DASHI.T5E8LiteralWindow
open DASHI.T5E8WindowThreeWay
open scoped BigOperators
noncomputable section

structure Q5 where
  a : ℚ
  b : ℚ
  deriving DecidableEq

def rat (a : ℚ) : Q5 := ⟨a,0⟩
def add (x y : Q5) : Q5 := ⟨x.a+y.a,x.b+y.b⟩
def neg (x : Q5) : Q5 := ⟨-x.a,-x.b⟩
def sub (x y : Q5) : Q5 := add x (neg y)
def mul (x y : Q5) : Q5 := ⟨x.a*y.a+5*x.b*y.b,x.a*y.b+x.b*y.a⟩
def eval (x : Q5) : ℝ := (x.a : ℝ)+(x.b : ℝ)*s

theorem eval_rat (a : ℚ) : eval (rat a) = (a : ℝ) := by simp [eval,rat]
theorem eval_add (x y : Q5) : eval (add x y) = eval x+eval y := by
  simp [eval,add]; ring
theorem eval_neg (x : Q5) : eval (neg x) = -eval x := by
  simp [eval,neg]; ring
theorem eval_sub (x y : Q5) : eval (sub x y) = eval x-eval y := by
  rw [sub,eval_add,eval_neg]; ring
theorem eval_mul (x y : Q5) : eval (mul x y) = eval x*eval y := by
  simp [eval,mul]
  linear_combination -((x.b : ℝ)*(y.b : ℝ))*s_sq

-- The exact sign decision is rational-only; both mixed-sign cases
-- compare nonnegative magnitudes before squaring.
def Nonneg (x : Q5) : Prop :=
  if 0 ≤ x.b then 0 ≤ x.a ∨ x.a^2 ≤ 5*x.b^2
  else 0 ≤ x.a ∧ 5*x.b^2 ≤ x.a^2
instance (x : Q5) : Decidable (Nonneg x) := by unfold Nonneg; infer_instance
def Positive (x : Q5) : Prop := ¬ Nonneg (neg x)
instance (x : Q5) : Decidable (Positive x) := by unfold Positive; infer_instance

theorem nonneg_iff (x : Q5) : Nonneg x ↔ 0 ≤ eval x := by
  rcases x with ⟨a,b⟩
  unfold Nonneg eval
  dsimp
  by_cases hb : 0 ≤ b
  · rw [if_pos hb]
    have hbr : 0 ≤ (b : ℝ) := by exact_mod_cast hb
    have hbs : 0 ≤ (b : ℝ)*s := mul_nonneg hbr s_pos.le
    by_cases ha : 0 ≤ a
    · have har : 0 ≤ (a : ℝ) := by exact_mod_cast ha
      exact ⟨fun _ => add_nonneg har hbs,fun _ => Or.inl ha⟩
    · have har0 : (a : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge ha)
      have har : 0 ≤ -(a : ℝ) := by linarith
      have hs : ((b : ℝ)*s)^2 = 5*(b : ℝ)^2 := by
        calc
          _ = (b : ℝ)^2*(s*s) := by ring
          _ = _ := by rw [s_sq]; ring
      have hs' : (a^2 ≤ 5*b^2) ↔ (-(a : ℝ))^2 ≤ ((b : ℝ)*s)^2 := by
        rw [hs,neg_sq]
        constructor <;> intro h <;> exact_mod_cast h
      rw [or_iff_right ha,hs',sq_le_sq₀ har hbs]
      constructor <;> intro h <;> linarith
  · rw [if_neg hb]
    have hbr : (b : ℝ) < 0 := by exact_mod_cast (lt_of_not_ge hb)
    have hbs : 0 ≤ -(b : ℝ)*s := mul_nonneg (by linarith) s_pos.le
    have hs : (-(b : ℝ)*s)^2 = 5*(b : ℝ)^2 := by
      calc
        _ = (b : ℝ)^2*(s*s) := by ring
        _ = _ := by rw [s_sq]; ring
    have hs' : (5*b^2 ≤ a^2) ↔ (-(b : ℝ)*s)^2 ≤ (a : ℝ)^2 := by
      rw [hs]
      constructor <;> intro h <;> exact_mod_cast h
    constructor
    · rintro ⟨ha,h⟩
      have har : 0 ≤ (a : ℝ) := by exact_mod_cast ha
      have hh := (sq_le_sq₀ hbs har).mp (hs'.mp h)
      linarith
    · intro h
      have har : 0 ≤ (a : ℝ) := by linarith
      refine ⟨by exact_mod_cast har,hs'.mpr ((sq_le_sq₀ hbs har).mpr (by linarith))⟩

theorem positive_iff (x : Q5) : Positive x ↔ 0 < eval x := by
  rw [Positive,nonneg_iff,eval_neg]
  constructor <;> intro h <;> linarith

def sumQ : (n : ℕ) → (Fin n → Q5) → Q5
  | 0,_ => rat 0
  | n+1,f => add (f 0) (sumQ n (fun i => f i.succ))
theorem eval_sum (n : ℕ) (f : Fin n → Q5) :
    eval (sumQ n f) = ∑ i, eval (f i) := by
  induction n with
  | zero => simp [sumQ,eval_rat]
  | succ n ih => rw [sumQ,eval_add,ih,Fin.sum_univ_succ]

abbrev V := Fin 8 → Q5
def read (x : V) : R8 := fun i => eval (x i)
def qreal (r : Z8) : V := fun i => rat (r i : ℚ)
theorem read_qreal (r : Z8) : read (qreal r) = real r := by
  funext i
  simp [read,qreal,real,eval_rat]

def qdot (x y : V) : Q5 := sumQ 8 (fun i => mul (x i) (y i))
theorem eval_dot (x y : V) : eval (qdot x y) = dot (read x) (read y) := by
  rw [qdot,eval_sum]
  simp [dot,read,eval_mul]

-- Literal source K, not a newly chosen diagonal chart.
def qK (x : V) : V :=
  ![add (add (add (add (x 0) (x 4)) (x 5)) (x 6)) (x 7),
    sub (add (add (sub (x 1) (x 4)) (x 5)) (x 6)) (x 7),
    add (add (sub (sub (x 2) (x 4)) (x 5)) (x 6)) (x 7),
    add (sub (add (sub (x 3) (x 4)) (x 5)) (x 6)) (x 7),
    sub (sub (sub (sub (x 0) (x 1)) (x 2)) (x 3)) (x 4),
    sub (add (sub (add (x 0) (x 1)) (x 2)) (x 3)) (x 5),
    sub (sub (add (add (x 0) (x 1)) (x 2)) (x 3)) (x 6),
    sub (add (add (sub (x 0) (x 1)) (x 2)) (x 3)) (x 7)]

theorem read_K (x : V) : read (qK x) = K (read x) := by
  funext i
  fin_cases i <;> simp [read,qK,K,eval_add,eval_sub]

def qinternal (x : V) : V :=
  fun i => mul (rat (1/2)) (sub (x i) (mul ⟨0,1/5⟩ (qK x i)))

theorem read_internal (x : V) : read (qinternal x) = internal (read x) := by
  have h : (1:ℝ)/s = s/5 := by
    apply (div_eq_iff (ne_of_gt s_pos)).2
    calc
      1 = (s*s)/5 := by rw [s_sq]; norm_num
      _ = _ := by ring
  funext i
  have hk := congrFun (read_K x) i
  change eval (qinternal x i) = internal (read x) i
  simp [qinternal,eval_mul,eval_sub,eval_rat,internal,h,eval]
  change eval (qK x i) = K (read x) i at hk
  simp [eval] at hk
  rw [← hk]
  ring

-- Exact root order used by e8_literal_window_receiver.cjs: 112 signed
-- pair roots, then 128 even-parity sign roots in bit-mask order.
def rootAt (i : Fin 240) : Z8 := (![
    ![-2,-2,0,0,0,0,0,0],
    ![-2,2,0,0,0,0,0,0],
    ![2,-2,0,0,0,0,0,0],
    ![2,2,0,0,0,0,0,0],
    ![-2,0,-2,0,0,0,0,0],
    ![-2,0,2,0,0,0,0,0],
    ![2,0,-2,0,0,0,0,0],
    ![2,0,2,0,0,0,0,0],
    ![-2,0,0,-2,0,0,0,0],
    ![-2,0,0,2,0,0,0,0],
    ![2,0,0,-2,0,0,0,0],
    ![2,0,0,2,0,0,0,0],
    ![-2,0,0,0,-2,0,0,0],
    ![-2,0,0,0,2,0,0,0],
    ![2,0,0,0,-2,0,0,0],
    ![2,0,0,0,2,0,0,0],
    ![-2,0,0,0,0,-2,0,0],
    ![-2,0,0,0,0,2,0,0],
    ![2,0,0,0,0,-2,0,0],
    ![2,0,0,0,0,2,0,0],
    ![-2,0,0,0,0,0,-2,0],
    ![-2,0,0,0,0,0,2,0],
    ![2,0,0,0,0,0,-2,0],
    ![2,0,0,0,0,0,2,0],
    ![-2,0,0,0,0,0,0,-2],
    ![-2,0,0,0,0,0,0,2],
    ![2,0,0,0,0,0,0,-2],
    ![2,0,0,0,0,0,0,2],
    ![0,-2,-2,0,0,0,0,0],
    ![0,-2,2,0,0,0,0,0],
    ![0,2,-2,0,0,0,0,0],
    ![0,2,2,0,0,0,0,0],
    ![0,-2,0,-2,0,0,0,0],
    ![0,-2,0,2,0,0,0,0],
    ![0,2,0,-2,0,0,0,0],
    ![0,2,0,2,0,0,0,0],
    ![0,-2,0,0,-2,0,0,0],
    ![0,-2,0,0,2,0,0,0],
    ![0,2,0,0,-2,0,0,0],
    ![0,2,0,0,2,0,0,0],
    ![0,-2,0,0,0,-2,0,0],
    ![0,-2,0,0,0,2,0,0],
    ![0,2,0,0,0,-2,0,0],
    ![0,2,0,0,0,2,0,0],
    ![0,-2,0,0,0,0,-2,0],
    ![0,-2,0,0,0,0,2,0],
    ![0,2,0,0,0,0,-2,0],
    ![0,2,0,0,0,0,2,0],
    ![0,-2,0,0,0,0,0,-2],
    ![0,-2,0,0,0,0,0,2],
    ![0,2,0,0,0,0,0,-2],
    ![0,2,0,0,0,0,0,2],
    ![0,0,-2,-2,0,0,0,0],
    ![0,0,-2,2,0,0,0,0],
    ![0,0,2,-2,0,0,0,0],
    ![0,0,2,2,0,0,0,0],
    ![0,0,-2,0,-2,0,0,0],
    ![0,0,-2,0,2,0,0,0],
    ![0,0,2,0,-2,0,0,0],
    ![0,0,2,0,2,0,0,0],
    ![0,0,-2,0,0,-2,0,0],
    ![0,0,-2,0,0,2,0,0],
    ![0,0,2,0,0,-2,0,0],
    ![0,0,2,0,0,2,0,0],
    ![0,0,-2,0,0,0,-2,0],
    ![0,0,-2,0,0,0,2,0],
    ![0,0,2,0,0,0,-2,0],
    ![0,0,2,0,0,0,2,0],
    ![0,0,-2,0,0,0,0,-2],
    ![0,0,-2,0,0,0,0,2],
    ![0,0,2,0,0,0,0,-2],
    ![0,0,2,0,0,0,0,2],
    ![0,0,0,-2,-2,0,0,0],
    ![0,0,0,-2,2,0,0,0],
    ![0,0,0,2,-2,0,0,0],
    ![0,0,0,2,2,0,0,0],
    ![0,0,0,-2,0,-2,0,0],
    ![0,0,0,-2,0,2,0,0],
    ![0,0,0,2,0,-2,0,0],
    ![0,0,0,2,0,2,0,0],
    ![0,0,0,-2,0,0,-2,0],
    ![0,0,0,-2,0,0,2,0],
    ![0,0,0,2,0,0,-2,0],
    ![0,0,0,2,0,0,2,0],
    ![0,0,0,-2,0,0,0,-2],
    ![0,0,0,-2,0,0,0,2],
    ![0,0,0,2,0,0,0,-2],
    ![0,0,0,2,0,0,0,2],
    ![0,0,0,0,-2,-2,0,0],
    ![0,0,0,0,-2,2,0,0],
    ![0,0,0,0,2,-2,0,0],
    ![0,0,0,0,2,2,0,0],
    ![0,0,0,0,-2,0,-2,0],
    ![0,0,0,0,-2,0,2,0],
    ![0,0,0,0,2,0,-2,0],
    ![0,0,0,0,2,0,2,0],
    ![0,0,0,0,-2,0,0,-2],
    ![0,0,0,0,-2,0,0,2],
    ![0,0,0,0,2,0,0,-2],
    ![0,0,0,0,2,0,0,2],
    ![0,0,0,0,0,-2,-2,0],
    ![0,0,0,0,0,-2,2,0],
    ![0,0,0,0,0,2,-2,0],
    ![0,0,0,0,0,2,2,0],
    ![0,0,0,0,0,-2,0,-2],
    ![0,0,0,0,0,-2,0,2],
    ![0,0,0,0,0,2,0,-2],
    ![0,0,0,0,0,2,0,2],
    ![0,0,0,0,0,0,-2,-2],
    ![0,0,0,0,0,0,-2,2],
    ![0,0,0,0,0,0,2,-2],
    ![0,0,0,0,0,0,2,2],
    ![1,1,1,1,1,1,1,1],
    ![-1,-1,1,1,1,1,1,1],
    ![-1,1,-1,1,1,1,1,1],
    ![1,-1,-1,1,1,1,1,1],
    ![-1,1,1,-1,1,1,1,1],
    ![1,-1,1,-1,1,1,1,1],
    ![1,1,-1,-1,1,1,1,1],
    ![-1,-1,-1,-1,1,1,1,1],
    ![-1,1,1,1,-1,1,1,1],
    ![1,-1,1,1,-1,1,1,1],
    ![1,1,-1,1,-1,1,1,1],
    ![-1,-1,-1,1,-1,1,1,1],
    ![1,1,1,-1,-1,1,1,1],
    ![-1,-1,1,-1,-1,1,1,1],
    ![-1,1,-1,-1,-1,1,1,1],
    ![1,-1,-1,-1,-1,1,1,1],
    ![-1,1,1,1,1,-1,1,1],
    ![1,-1,1,1,1,-1,1,1],
    ![1,1,-1,1,1,-1,1,1],
    ![-1,-1,-1,1,1,-1,1,1],
    ![1,1,1,-1,1,-1,1,1],
    ![-1,-1,1,-1,1,-1,1,1],
    ![-1,1,-1,-1,1,-1,1,1],
    ![1,-1,-1,-1,1,-1,1,1],
    ![1,1,1,1,-1,-1,1,1],
    ![-1,-1,1,1,-1,-1,1,1],
    ![-1,1,-1,1,-1,-1,1,1],
    ![1,-1,-1,1,-1,-1,1,1],
    ![-1,1,1,-1,-1,-1,1,1],
    ![1,-1,1,-1,-1,-1,1,1],
    ![1,1,-1,-1,-1,-1,1,1],
    ![-1,-1,-1,-1,-1,-1,1,1],
    ![-1,1,1,1,1,1,-1,1],
    ![1,-1,1,1,1,1,-1,1],
    ![1,1,-1,1,1,1,-1,1],
    ![-1,-1,-1,1,1,1,-1,1],
    ![1,1,1,-1,1,1,-1,1],
    ![-1,-1,1,-1,1,1,-1,1],
    ![-1,1,-1,-1,1,1,-1,1],
    ![1,-1,-1,-1,1,1,-1,1],
    ![1,1,1,1,-1,1,-1,1],
    ![-1,-1,1,1,-1,1,-1,1],
    ![-1,1,-1,1,-1,1,-1,1],
    ![1,-1,-1,1,-1,1,-1,1],
    ![-1,1,1,-1,-1,1,-1,1],
    ![1,-1,1,-1,-1,1,-1,1],
    ![1,1,-1,-1,-1,1,-1,1],
    ![-1,-1,-1,-1,-1,1,-1,1],
    ![1,1,1,1,1,-1,-1,1],
    ![-1,-1,1,1,1,-1,-1,1],
    ![-1,1,-1,1,1,-1,-1,1],
    ![1,-1,-1,1,1,-1,-1,1],
    ![-1,1,1,-1,1,-1,-1,1],
    ![1,-1,1,-1,1,-1,-1,1],
    ![1,1,-1,-1,1,-1,-1,1],
    ![-1,-1,-1,-1,1,-1,-1,1],
    ![-1,1,1,1,-1,-1,-1,1],
    ![1,-1,1,1,-1,-1,-1,1],
    ![1,1,-1,1,-1,-1,-1,1],
    ![-1,-1,-1,1,-1,-1,-1,1],
    ![1,1,1,-1,-1,-1,-1,1],
    ![-1,-1,1,-1,-1,-1,-1,1],
    ![-1,1,-1,-1,-1,-1,-1,1],
    ![1,-1,-1,-1,-1,-1,-1,1],
    ![-1,1,1,1,1,1,1,-1],
    ![1,-1,1,1,1,1,1,-1],
    ![1,1,-1,1,1,1,1,-1],
    ![-1,-1,-1,1,1,1,1,-1],
    ![1,1,1,-1,1,1,1,-1],
    ![-1,-1,1,-1,1,1,1,-1],
    ![-1,1,-1,-1,1,1,1,-1],
    ![1,-1,-1,-1,1,1,1,-1],
    ![1,1,1,1,-1,1,1,-1],
    ![-1,-1,1,1,-1,1,1,-1],
    ![-1,1,-1,1,-1,1,1,-1],
    ![1,-1,-1,1,-1,1,1,-1],
    ![-1,1,1,-1,-1,1,1,-1],
    ![1,-1,1,-1,-1,1,1,-1],
    ![1,1,-1,-1,-1,1,1,-1],
    ![-1,-1,-1,-1,-1,1,1,-1],
    ![1,1,1,1,1,-1,1,-1],
    ![-1,-1,1,1,1,-1,1,-1],
    ![-1,1,-1,1,1,-1,1,-1],
    ![1,-1,-1,1,1,-1,1,-1],
    ![-1,1,1,-1,1,-1,1,-1],
    ![1,-1,1,-1,1,-1,1,-1],
    ![1,1,-1,-1,1,-1,1,-1],
    ![-1,-1,-1,-1,1,-1,1,-1],
    ![-1,1,1,1,-1,-1,1,-1],
    ![1,-1,1,1,-1,-1,1,-1],
    ![1,1,-1,1,-1,-1,1,-1],
    ![-1,-1,-1,1,-1,-1,1,-1],
    ![1,1,1,-1,-1,-1,1,-1],
    ![-1,-1,1,-1,-1,-1,1,-1],
    ![-1,1,-1,-1,-1,-1,1,-1],
    ![1,-1,-1,-1,-1,-1,1,-1],
    ![1,1,1,1,1,1,-1,-1],
    ![-1,-1,1,1,1,1,-1,-1],
    ![-1,1,-1,1,1,1,-1,-1],
    ![1,-1,-1,1,1,1,-1,-1],
    ![-1,1,1,-1,1,1,-1,-1],
    ![1,-1,1,-1,1,1,-1,-1],
    ![1,1,-1,-1,1,1,-1,-1],
    ![-1,-1,-1,-1,1,1,-1,-1],
    ![-1,1,1,1,-1,1,-1,-1],
    ![1,-1,1,1,-1,1,-1,-1],
    ![1,1,-1,1,-1,1,-1,-1],
    ![-1,-1,-1,1,-1,1,-1,-1],
    ![1,1,1,-1,-1,1,-1,-1],
    ![-1,-1,1,-1,-1,1,-1,-1],
    ![-1,1,-1,-1,-1,1,-1,-1],
    ![1,-1,-1,-1,-1,1,-1,-1],
    ![-1,1,1,1,1,-1,-1,-1],
    ![1,-1,1,1,1,-1,-1,-1],
    ![1,1,-1,1,1,-1,-1,-1],
    ![-1,-1,-1,1,1,-1,-1,-1],
    ![1,1,1,-1,1,-1,-1,-1],
    ![-1,-1,1,-1,1,-1,-1,-1],
    ![-1,1,-1,-1,1,-1,-1,-1],
    ![1,-1,-1,-1,1,-1,-1,-1],
    ![1,1,1,1,-1,-1,-1,-1],
    ![-1,-1,1,1,-1,-1,-1,-1],
    ![-1,1,-1,1,-1,-1,-1,-1],
    ![1,-1,-1,1,-1,-1,-1,-1],
    ![-1,1,1,-1,-1,-1,-1,-1],
    ![1,-1,1,-1,-1,-1,-1,-1],
    ![1,1,-1,-1,-1,-1,-1,-1],
    ![-1,-1,-1,-1,-1,-1,-1,-1]
  ] : Fin 240 → Z8) i

local instance (x : Z8) : Decidable (Lattice x) := by unfold Lattice; infer_instance
local instance (x : Z8) : Decidable (Root x) := by unfold Root; infer_instance

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem rootAt_root : ∀ i : Fin 240, Root (rootAt i) := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pair_inventory : ∀ (i j : Fin 8) (a b : Bool),
    i ≠ j → ∃ k : Fin 240, rootAt k = pairCode i j a b := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem half_inventory : ∀ a : Fin 8 → Bool,
    Root (halfCode a) → ∃ k : Fin 240, rootAt k = halfCode a := by decide

theorem root_inventory (r : Z8) (hr : Root r) : ∃ k : Fin 240, rootAt k = r := by
  rcases root_has_code r hr with ⟨i,j,a,b,h,rfl⟩ | ⟨a,rfl⟩
  · exact pair_inventory i j a b h
  · exact half_inventory a hr

def LiftCheck (y u : V) : Prop :=
  qinternal u = y ∧ ∀ i : Fin 240, Nonneg (sub (rat 4) (qdot u (qreal (rootAt i))))
instance (y u : V) : Decidable (LiftCheck y u) := by unfold LiftCheck; infer_instance

theorem lift_sound (y u : V) (h : LiftCheck y u) : Window (read y) := by
  refine ⟨read u,?_,?_⟩
  · intro r hr
    obtain ⟨i,hi⟩ := root_inventory r hr
    have b := (nonneg_iff _).mp (h.2 i)
    rw [eval_sub,eval_rat,eval_dot,read_qreal,hi] at b
    rw [hr.2]
    norm_num at b ⊢
    linarith
  · rw [← read_internal,h.1]

def StrictCheck (y u : V) (δ : Q5) : Prop :=
  qinternal u = y ∧ Positive δ ∧
    ∀ i : Fin 240, Nonneg (sub (sub (rat 4) δ) (qdot u (qreal (rootAt i))))
instance (y u : V) (δ : Q5) : Decidable (StrictCheck y u δ) := by unfold StrictCheck; infer_instance

theorem strict_sound (y u : V) (δ : Q5) (h : StrictCheck y u δ) : StrictWindow (read y) := by
  refine ⟨read u,eval δ,(positive_iff _).mp h.2.1,?_,?_⟩
  · rw [← read_internal,h.1]
  · intro r hr
    obtain ⟨i,hi⟩ := root_inventory r hr
    have b := (nonneg_iff _).mp (h.2.2 i)
    rw [eval_sub,eval_sub,eval_rat,eval_dot,read_qreal,hi] at b
    norm_num at b
    linarith

def normal {n : ℕ} (r : Fin n → Fin 240) (w : Fin n → Q5) : V :=
  fun i => sumQ n (fun j => mul (w j) (qreal (rootAt (r j)) i))

theorem read_normal {n : ℕ} (r : Fin n → Fin 240) (w : Fin n → Q5) :
    read (normal r w) = ∑ j, eval (w j) • real (rootAt (r j)) := by
  funext i
  simp [read,normal,eval_sum,eval_mul,qreal,eval_rat,real,Finset.sum_apply]

def DualCheck {n : ℕ} (r : Fin n → Fin 240) (w : Fin n → Q5) : Prop :=
  (∀ j, Nonneg (w j)) ∧ Positive (sumQ n w) ∧ qinternal (normal r w) = normal r w
instance {n : ℕ} (r : Fin n → Fin 240) (w : Fin n → Q5) : Decidable (DualCheck r w) := by unfold DualCheck; infer_instance

def gap {n : ℕ} (y : V) (r : Fin n → Fin 240) (w : Fin n → Q5) : Q5 :=
  sub (qdot y (normal r w)) (mul (rat 4) (sumQ n w))

theorem eval_gap {n : ℕ} (y : V) (r : Fin n → Fin 240) (w : Fin n → Q5) :
    eval (gap y r w) = dot (read y) (∑ j, eval (w j) • real (rootAt (r j))) -
      4 * ∑ j, eval (w j) := by
  rw [gap,eval_sub,eval_dot,read_normal,eval_mul,eval_rat,eval_sum]
  norm_num

theorem dual_annihilate {n : ℕ} (r : Fin n → Fin 240) (w : Fin n → Q5)
    (h : DualCheck r w) :
    K (∑ j, eval (w j) • real (rootAt (r j))) =
      (-s) • (∑ j, eval (w j) • real (rootAt (r j))) := by
  have e : internal (read (normal r w)) = read (normal r w) := by
    rw [← read_internal,h.2.2]
  have k := K_internal (read (normal r w))
  rw [e,read_normal] at k
  exact k

theorem outside_sound {n : ℕ} (y : V) (r : Fin n → Fin 240) (w : Fin n → Q5)
    (h : DualCheck r w) (g : Positive (gap y r w)) : ¬ Window (read y) := by
  apply farkas_reject _ (fun j => rootAt (r j)) (fun j => eval (w j))
    (fun j => rootAt_root (r j)) (fun j => (nonneg_iff _).mp (h.1 j))
    (dual_annihilate r w h)
  have e := (positive_iff _).mp g
  rw [eval_gap] at e
  linarith

theorem boundary_sound {n : ℕ} (y u : V) (r : Fin n → Fin 240) (w : Fin n → Q5)
    (l : LiftCheck y u) (h : DualCheck r w) (g : gap y r w = rat 0) :
    RadialBoundary (read y) := by
  apply support_boundary _ (lift_sound y u l) (fun j => rootAt (r j)) (fun j => eval (w j))
    (fun j => rootAt_root (r j)) (fun j => (nonneg_iff _).mp (h.1 j))
  · have e := (positive_iff _).mp h.2.1
    rwa [eval_sum] at e
  · exact dual_annihilate r w h
  · have e := congrArg eval g
    rw [eval_gap,eval_rat] at e
    norm_num at e
    linarith

end
end DASHI.T5E8WindowQuadraticCertificate
