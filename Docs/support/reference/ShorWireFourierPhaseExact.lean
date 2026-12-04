import Mathlib

/-!
Finite phase geometry of the existing parameterized wire QFT.
Source donor: inQWIRE/SQIR examples/examples/QPE.v, blob
5be98119696c6f159b1b0cc8627eb6053e39b9a7:
QFT_semantics and QFT_w_reverse_semantics. MSB-first SQIR wire
indices are reversed relative to the Python LSB-first chart.

Arithmetic phase and recursive H/controlled-phase block interpreter.
The output chart reads the reversed wire order; correspondence with
literal flat SWAP replay and cross-kernel import remain separate.
-/
namespace DASHI.ShorWireFourierPhaseExact
open Finset
noncomputable section

def bitValue (e : ℕ) (b : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range e, b i * 2^i

-- After final wire reversal, Hadamard pairs satisfy i+j=e-1,
-- controlled phase pairs satisfy i+j<e-1. All discarded terms
-- have a full period 2^e as a factor.
def pathPhase (e : ℕ) (x y : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range e, ∑ j ∈ range e,
    if i+j<e then x i*y j*2^(i+j) else 0

theorem highPhase_zero (e i j : ℕ) (h : e ≤ i+j) :
    (2:ZMod (2^e))^(i+j) = 0 := by
  have he : i+j = e+(i+j-e) := by omega
  rw [he,pow_add]
  have hz : (2:ZMod (2^e))^e = 0 := by
    exact_mod_cast (ZMod.natCast_self (2^e))
  rw [hz,zero_mul]

theorem phase_product (e : ℕ) (x y : ℕ → ℕ) :
    (pathPhase e x y : ZMod (2^e)) =
      (bitValue e x : ZMod (2^e))*(bitValue e y : ZMod (2^e)) := by
  unfold pathPhase bitValue
  push_cast
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [show (x i:ZMod (2^e))*2^i*((y j:ZMod (2^e))*2^j) =
      (x i:ZMod (2^e))*(y j:ZMod (2^e))*2^(i+j) by rw [pow_add]; ring]
  by_cases h : i+j<e
  · simp [h]
  · simp [h,highPhase_zero e i j (by omega)]

-- An explicit split into the H diagonal and CP strict triangle.
def hadamardPhase (e : ℕ) (x y : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range e, ∑ j ∈ range e,
    if i+j+1=e then x i*y j*2^(i+j) else 0

def controlledPhase (e : ℕ) (x y : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range e, ∑ j ∈ range e,
    if i+j+1<e then x i*y j*2^(i+j) else 0

theorem pathPhase_split (e : ℕ) (x y : ℕ → ℕ) :
    pathPhase e x y = hadamardPhase e x y + controlledPhase e x y := by
  unfold pathPhase hadamardPhase controlledPhase
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i+j+1=e
  · have hlt : i+j<e := by omega
    have hne : ¬i+j+1<e := by omega
    simp [h,hlt,hne]
  · by_cases hlt : i+j+1<e
    · have hlt' : i+j<e := by omega
      simp [h,hlt,hlt']
    · have hne : ¬i+j<e := by omega
      simp [h,hlt,hne]

theorem wirePhase_product (e : ℕ) (x y : ℕ → ℕ) :
    ((hadamardPhase e x y + controlledPhase e x y : ℕ):ZMod (2^e)) =
      (bitValue e x:ZMod (2^e))*(bitValue e y:ZMod (2^e)) := by
  rw [← pathPhase_split,phase_product]

-- Recursive wire interpreter. The register is MSB-first (SQIR),
-- and output is read in the reversed chart. No Fourier matrix is
-- used in the evaluator. The controlled phase cascade is a product
-- of one phase for each remaining wire.
abbrev Word (e : ℕ) := Fin e → Bool
abbrev State (e : ℕ) := Word e → ℂ

def bval (b : Bool) : ℕ := if b then 1 else 0
def head {e : ℕ} (x : Word (e+1)) : Bool := x 0
def tail {e : ℕ} (x : Word (e+1)) : Word e := fun i => x i.succ
def cons {e : ℕ} (b : Bool) (x : Word e) : Word (e+1) := Fin.cases b x

@[simp] theorem head_cons {e : ℕ} (b : Bool) (x : Word e) :
    head (cons b x) = b := rfl
@[simp] theorem tail_cons {e : ℕ} (b : Bool) (x : Word e) :
    tail (cons b x) = x := by funext i; rfl
@[simp] theorem cons_head_tail {e : ℕ} (x : Word (e+1)) :
    cons (head x) (tail x) = x := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem cons_eq {e : ℕ} (b c : Bool) (x y : Word e) :
    cons b x = cons c y ↔ b = c ∧ x = y := by
  constructor
  · intro h
    exact ⟨congrArg head h,congrArg tail h⟩
  · rintro ⟨rfl,rfl⟩
    rfl

def wordValue : (e : ℕ) → Word e → ℕ
  | 0, _ => 0
  | e+1, x => bval (head x)*2^e+wordValue e (tail x)

def reverseValue : (e : ℕ) → Word e → ℕ
  | 0, _ => 0
  | e+1, x => bval (head x)+2*reverseValue e (tail x)

def cascade : (e : ℕ) → ℂ → Bool → Word e → ℂ
  | 0, _, _, _ => 1
  | e+1, w, b, x =>
    w^(bval b*bval (head x)*2^e)*cascade e w b (tail x)

theorem cascade_exact (e : ℕ) (w : ℂ) (b : Bool) (x : Word e) :
    cascade e w b x = w^(bval b*wordValue e x) := by
  induction e with
  | zero => simp [cascade,wordValue]
  | succ e ih =>
    rw [cascade,ih,← pow_add,wordValue]
    congr 1
    ring

def hEntry (a : ℂ) (out input : Bool) : ℂ :=
  if out && input then -a else a

def headStage {e : ℕ} (a w : ℂ) (v : State (e+1)) (y : Word (e+1)) : ℂ :=
  cascade e w (head y) (tail y) *
    (hEntry a (head y) false * v (cons false (tail y)) +
     hEntry a (head y) true * v (cons true (tail y)))

def wireRun : (e : ℕ) → ℂ → ℂ → State e → State e
  | 0, _, _, v => v
  | e+1, a, w, v => fun y =>
    wireRun e a (w^2) (fun x => headStage a w v (cons (head y) x)) (tail y)

noncomputable def basis {e : ℕ} (x : Word e) : State e :=
  fun y => if y=x then 1 else 0

theorem headStage_basis {e : ℕ} (a w : ℂ) (x : Word (e+1))
    (b : Bool) (z : Word e) :
    headStage a w (basis x) (cons b z) =
      (cascade e w b (tail x)*hEntry a b (head x))*basis (tail x) z := by
  have hx : x = cons (head x) (tail x) := (cons_head_tail x).symm
  conv_lhs => rw [hx]
  by_cases hz : z = tail x
  · subst z
    cases h : head x <;>
      simp [headStage,basis,cons_eq,h]
  · simp [headStage,basis,cons_eq,hz]

theorem wireRun_smul (e : ℕ) (a w c : ℂ) (v : State e) :
    wireRun e a w (fun x => c*v x) = fun y => c*wireRun e a w v y := by
  induction e generalizing w with
  | zero => rfl
  | succ e ih =>
    funext y
    change wireRun e a (w^2)
      (fun x => headStage a w (fun z => c*v z) (cons (head y) x)) (tail y) = _
    have hh : (fun x => headStage a w (fun z => c*v z) (cons (head y) x)) =
        (fun x => c*headStage a w v (cons (head y) x)) := by
      funext x
      unfold headStage
      ring
    rw [hh,ih]
    rfl

theorem wireRun_add (e : ℕ) (a w : ℂ) (v u : State e) :
    wireRun e a w (fun x => v x+u x) =
      fun y => wireRun e a w v y+wireRun e a w u y := by
  induction e generalizing w with
  | zero => rfl
  | succ e ih =>
    funext y
    change wireRun e a (w^2)
      (fun x => headStage a w (fun z => v z+u z) (cons (head y) x)) (tail y) = _
    have hh : (fun x => headStage a w (fun z => v z+u z) (cons (head y) x)) =
        (fun x => headStage a w v (cons (head y) x)+headStage a w u (cons (head y) x)) := by
      funext x
      unfold headStage
      ring
    rw [hh,ih]
    rfl

theorem wire_basis_step (e : ℕ) (a w : ℂ) (x y : Word (e+1)) :
    wireRun (e+1) a w (basis x) y =
      (cascade e w (head y) (tail x)*hEntry a (head y) (head x))*
        wireRun e a (w^2) (basis (tail x)) (tail y) := by
  change wireRun e a (w^2)
    (fun z => headStage a w (basis x) (cons (head y) z)) (tail y) = _
  have h : (fun z => headStage a w (basis x) (cons (head y) z)) =
      fun z => (cascade e w (head y) (tail x)*hEntry a (head y) (head x))*basis (tail x) z :=
    funext (headStage_basis a w x (head y))
  rw [h,wireRun_smul]

-- Exact half-turn hypotheses on the original root. The recursive
-- phase generator is w^2, so these are inherited at smaller depth.
def WireRoot : ℕ → ℂ → Prop
  | 0, _ => True
  | e+1, w => w^(2^e) = -1

theorem wireRoot_child (e : ℕ) (w : ℂ) (h : WireRoot (e+1) w) :
    WireRoot e (w^2) := by
  cases e with
  | zero => trivial
  | succ e =>
    change (w^2)^(2^e) = -1
    rw [← pow_mul,show 2*2^e = 2^(e+1) by rw [pow_succ]; ring]
    exact h

theorem hEntry_phase (e : ℕ) (a w : ℂ) (h : WireRoot (e+1) w)
    (b c : Bool) :
    hEntry a b c = a*w^(bval b*bval c*2^e) := by
  cases b <;> cases c <;> simp [hEntry,bval,WireRoot] at h ⊢
  <;> rw [h] <;> ring

theorem wireRun_basis (e : ℕ) (a w : ℂ) (h : WireRoot e w)
    (x y : Word e) :
    wireRun e a w (basis x) y = a^e*w^(wordValue e x*reverseValue e y) := by
  induction e generalizing w with
  | zero =>
    have he : x=y := Subsingleton.elim _ _
    simp [wireRun,basis,he,wordValue,reverseValue]
  | succ e ih =>
    rw [wire_basis_step,cascade_exact,hEntry_phase e a w h,
      ih (w^2) (wireRoot_child e w h)]
    rw [← pow_mul]
    have hz : w^(2^(e+1)) = 1 := by
      rw [pow_succ,pow_mul]
      change w^(2^e) = -1 at h
      rw [h]
      norm_num
    have hexp : wordValue (e+1) x*reverseValue (e+1) y =
        bval (head y)*wordValue e (tail x) +
        bval (head y)*bval (head x)*2^e +
        2*(wordValue e (tail x)*reverseValue e (tail y)) +
        2^(e+1)*(bval (head x)*reverseValue e (tail y)) := by
      simp only [wordValue,reverseValue,pow_succ]
      ring
    have hperiod : w^(2^(e+1)*(bval (head x)*reverseValue e (tail y))) = 1 := by
      rw [pow_mul,hz,one_pow]
    rw [hexp,pow_add _ _ (2^(e+1)*(bval (head x)*reverseValue e (tail y))),
      hperiod,mul_one,pow_add,pow_add,pow_succ a]
    ring

theorem wireRun_zero (e : ℕ) (a w : ℂ) :
    wireRun e a w (fun _ => 0) = fun _ => 0 := by
  have h := wireRun_smul e a w 0 (fun _ => 0)
  simpa only [zero_mul] using h

theorem wireRun_sum (e : ℕ) (a w : ℂ) (s : Finset (Word e))
    (v : Word e → State e) :
    wireRun e a w (fun y => ∑ x ∈ s, v x y) =
      fun y => ∑ x ∈ s, wireRun e a w (v x) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using wireRun_zero e a w
  | @insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    rw [wireRun_add,ih]

theorem basis_expansion (e : ℕ) (v : State e) :
    (fun y => ∑ x : Word e, v x*basis x y) = v := by
  classical
  funext y
  rw [Finset.sum_eq_single y]
  · simp [basis]
  · intro x _ hx
    simp [basis,Ne.symm hx]
  · simp

-- All finite states, not just individual basis controls. Output is
-- indexed by reverseValue because the circuit's final wire reversal
-- is represented as a readout chart rather than a physical SWAP list.
theorem wireRun_fourier (e : ℕ) (a w : ℂ) (h : WireRoot e w)
    (v : State e) (y : Word e) :
    wireRun e a w v y =
      ∑ x : Word e, a^e*w^(wordValue e x*reverseValue e y)*v x := by
  classical
  calc
    _ = wireRun e a w (fun z => ∑ x : Word e, v x*basis x z) y := by
      rw [basis_expansion]
    _ = ∑ x : Word e, wireRun e a w (fun z => v x*basis x z) y := by
      exact congrFun (wireRun_sum e a w Finset.univ
        (fun x z => v x*basis x z)) y
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      rw [wireRun_smul,wireRun_basis e a w h]
      ring

#print axioms wireRun_fourier
#print axioms cascade_exact
#print axioms wire_basis_step
#print axioms wireRun_basis

#print axioms highPhase_zero
#print axioms phase_product
#print axioms wirePhase_product
end
end DASHI.ShorWireFourierPhaseExact
