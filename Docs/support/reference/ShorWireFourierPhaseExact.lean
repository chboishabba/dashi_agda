import Mathlib
import ShorBornCumulativeWeldExact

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

-- Flatten the recursive evaluator into the actual sequence of
-- parameterized Hadamard and controlled-phase operators. The
-- terminal reversal is still the reversed output chart, not a
-- synthesized physical SWAP list.
abbrev WireOperator (e : ℕ) := State e → State e

def replay {e : ℕ} : List (WireOperator e) → State e → State e
  | [], v => v
  | g::gs, v => replay gs (g v)

theorem replay_append {e : ℕ} (gs hs : List (WireOperator e)) (v : State e) :
    replay (gs++hs) v = replay hs (replay gs v) := by
  induction gs generalizing v with
  | nil => rfl
  | cons g gs ih => exact ih (g v)

def hadamardHead {e : ℕ} (a : ℂ) : WireOperator (e+1) :=
  fun v y => hEntry a (head y) false*v (cons false (tail y))+
    hEntry a (head y) true*v (cons true (tail y))

def liftTail {e : ℕ} (g : WireOperator e) : WireOperator (e+1) :=
  fun v y => g (fun z => v (cons (head y) z)) (tail y)

-- A phase leaf retains a head-output bit and one untouched input
-- bit. Recursive lifting drops only the intervening control wires.
abbrev PhaseLeaf (e : ℕ) := Bool → Word e → ℂ

def phaseLeaves : (e : ℕ) → ℂ → List (PhaseLeaf e)
  | 0, _ => []
  | e+1, w =>
    (fun b x => w^(bval b*bval (head x)*2^e)) ::
      (phaseLeaves e w).map (fun p b x => p b (tail x))

def phaseOp {e : ℕ} (p : PhaseLeaf e) : WireOperator (e+1) :=
  fun v y => p (head y) (tail y)*v y

theorem phaseLeaves_count (e : ℕ) (w : ℂ) :
    (phaseLeaves e w).length = e := by
  induction e with
  | zero => rfl
  | succ e ih => simp [phaseLeaves,ih]

theorem phaseLeaves_product (e : ℕ) (w : ℂ) (b : Bool) (x : Word e) :
    ((phaseLeaves e w).map (fun p => p b x)).prod = cascade e w b x := by
  induction e with
  | zero => simp [phaseLeaves,cascade]
  | succ e ih => simp [phaseLeaves,List.map_map,Function.comp_def,cascade,ih]

theorem replay_phases {e : ℕ} (ps : List (PhaseLeaf e))
    (v : State (e+1)) (y : Word (e+1)) :
    replay (ps.map phaseOp) v y =
      (ps.map (fun p => p (head y) (tail y))).prod*v y := by
  induction ps generalizing v with
  | nil => simp [replay]
  | cons p ps ih =>
    simp only [List.map_cons,replay,ih,phaseOp,List.prod_cons]
    ring

theorem headTrace_exact (e : ℕ) (a w : ℂ) (v : State (e+1)) :
    replay (hadamardHead a :: (phaseLeaves e w).map phaseOp) v =
      headStage a w v := by
  funext y
  change replay ((phaseLeaves e w).map phaseOp) (hadamardHead a v) y = _
  rw [replay_phases,phaseLeaves_product]
  rfl

theorem replay_liftTail {e : ℕ} (gs : List (WireOperator e))
    (v : State (e+1)) (y : Word (e+1)) :
    replay (gs.map liftTail) v y =
      replay gs (fun z => v (cons (head y) z)) (tail y) := by
  induction gs generalizing v with
  | nil => simp [replay]
  | cons g gs ih =>
    simp only [List.map_cons,replay,ih,liftTail,head_cons,tail_cons]

def wireTrace : (e : ℕ) → ℂ → ℂ → List (WireOperator e)
  | 0, _, _ => []
  | e+1, a, w =>
    (hadamardHead a :: (phaseLeaves e w).map phaseOp) ++
      (wireTrace e a (w^2)).map liftTail

theorem wireTrace_exact (e : ℕ) (a w : ℂ) (v : State e) :
    replay (wireTrace e a w) v = wireRun e a w v := by
  induction e generalizing w with
  | zero => rfl
  | succ e ih =>
    funext y
    rw [wireTrace,replay_append,headTrace_exact,replay_liftTail,ih]
    rfl

def wireCoreCount : ℕ → ℕ
  | 0 => 0
  | e+1 => 1+e+wireCoreCount e

theorem wireTrace_count (e : ℕ) (a w : ℂ) :
    (wireTrace e a w).length = wireCoreCount e := by
  induction e generalizing w with
  | zero => rfl
  | succ e ih =>
    simp [wireTrace,phaseLeaves_count,wireCoreCount,ih]
    omega

theorem wireCoreCount_twice (e : ℕ) : 2*wireCoreCount e=e*(e+1) := by
  induction e with
  | zero => rfl
  | succ e ih =>
    rw [wireCoreCount]
    nlinarith

theorem wireTrace_fourier (e : ℕ) (a w : ℂ) (h : WireRoot e w)
    (v : State e) (y : Word e) :
    replay (wireTrace e a w) v y =
      ∑ x : Word e, a^e*w^(wordValue e x*reverseValue e y)*v x := by
  rw [wireTrace_exact,wireRun_fourier e a w h]

-- Typed instruction reification, following the Blaze Kept -> typed
-- graph donor's explicit operands and source origins. No Blaze
-- compilation or arbitrary Rust/body admission is asserted here.
inductive Control : ℕ → Type where
  | here (n : ℕ) : Control (n+1)
  | there {n : ℕ} : Control n → Control (n+1)

def controls : (n : ℕ) → List (Control n)
  | 0 => []
  | n+1 => Control.here n :: (controls n).map Control.there

def controlAddress : {n : ℕ} → Control n → ℕ
  | _, .here n => n
  | _, .there c => controlAddress c

def controlPhase : {n : ℕ} → Control n → ℂ → PhaseLeaf n
  | _, .here n, w => fun b x => w^(bval b*bval (head x)*2^n)
  | _, .there c, w => fun b x => controlPhase c w b (tail x)

theorem controlAddress_bound {n : ℕ} (c : Control n) :
    controlAddress c < n := by
  induction c with
  | here n => simp [controlAddress]
  | there c ih => exact Nat.lt.step ih

theorem controls_phase (n : ℕ) (w : ℂ) :
    (controls n).map (fun c => controlPhase c w) = phaseLeaves n w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [controls,phaseLeaves,List.map_cons,List.map_map,Function.comp_def,controlPhase]
    have h := congrArg (List.map (fun p : PhaseLeaf n => fun b (x : Word (n+1)) => p b (tail x))) ih
    congr 1
    simpa only [List.map_map,Function.comp_def,controlPhase] using h

inductive WireInstruction : ℕ → Type where
  | H (n : ℕ) : WireInstruction (n+1)
  | CP {n : ℕ} : Control n → WireInstruction (n+1)
  | under {n : ℕ} : WireInstruction n → WireInstruction (n+1)

def instructionOp (a : ℂ) : {n : ℕ} → WireInstruction n → ℂ → WireOperator n
  | _, .H _, _ => hadamardHead a
  | _, .CP c, w => phaseOp (controlPhase c w)
  | _, .under g, w => liftTail (instructionOp a g (w^2))

def compileInstructions : (n : ℕ) → List (WireInstruction n)
  | 0 => []
  | n+1 => (WireInstruction.H n :: (controls n).map WireInstruction.CP) ++
      (compileInstructions n).map WireInstruction.under

theorem compileInstructions_semantics (n : ℕ) (a w : ℂ) :
    (compileInstructions n).map (fun g => instructionOp a g w) = wireTrace n a w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    simp only [compileInstructions,wireTrace,List.map_append,List.map_cons,
      List.map_map,Function.comp_def,instructionOp]
    have hc := congrArg (List.map (fun p : PhaseLeaf n => phaseOp p)) (controls_phase n w)
    have ht := congrArg (List.map (fun g : WireOperator n => liftTail g)) (ih (w^2))
    have hc' : (controls n).map (fun c => phaseOp (controlPhase c w)) =
        (phaseLeaves n w).map phaseOp := by
      simpa only [List.map_map,Function.comp_def] using hc
    have ht' : (compileInstructions n).map (fun g => liftTail (instructionOp a g (w^2))) =
        (wireTrace n a (w^2)).map liftTail := by
      simpa only [List.map_map,Function.comp_def] using ht
    rw [hc',ht']

-- Explicit LSB addresses plus exponent relative to the original
-- Fourier root. No type-erasing function object crosses this ABI.
inductive AddressTag where
  | H (target : ℕ)
  | CP (target control exponent : ℕ)
  deriving DecidableEq, Repr

def addressTag : {n : ℕ} → WireInstruction n → AddressTag
  | _, .H n => .H n
  | _, @WireInstruction.CP n c => .CP n (controlAddress c) (2^controlAddress c)
  | _, .under g =>
    match addressTag g with
    | .H t => .H t
    | .CP t c p => .CP t c (2*p)

def addressTrace (n : ℕ) : List AddressTag :=
  (compileInstructions n).map addressTag

theorem addressTrace_count (n : ℕ) :
    (addressTrace n).length = wireCoreCount n := by
  have h := congrArg List.length (compileInstructions_semantics n 1 1)
  simpa [addressTrace,wireTrace_count] using h

theorem instructionReplay_fourier (n : ℕ) (a w : ℂ) (h : WireRoot n w)
    (v : State n) (y : Word n) :
    replay ((compileInstructions n).map (fun g => instructionOp a g w)) v y =
      ∑ x : Word n, a^n*w^(wordValue n x*reverseValue n y)*v x := by
  rw [compileInstructions_semantics,wireTrace_fourier n a w h]

-- Independent flat recurrence in the source's LSB address chart.
-- At outer depth n+1 the head row visits controls n-1..0.
-- Each lower depth doubles the exponent in the original root chart.
def raiseExponent : AddressTag → AddressTag
  | .H t => .H t
  | .CP t c p => .CP t c (2*p)

def flatCore : ℕ → List AddressTag
  | 0 => []
  | n+1 => .H n :: ((List.range n).reverse.map
      (fun c => AddressTag.CP n c (2^c))) ++
      (flatCore n).map raiseExponent

theorem controls_addresses (n : ℕ) :
    (controls n).map controlAddress = (List.range n).reverse := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [controls,controlAddress,List.map_map,Function.comp_def,ih,List.range_succ]

theorem addressTrace_flat (n : ℕ) : addressTrace n = flatCore n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hc := congrArg (List.map (fun c => AddressTag.CP n c (2^c)))
      (controls_addresses n)
    have ht := congrArg (List.map raiseExponent) ih
    unfold addressTrace at ht ⊢
    simp only [compileInstructions,List.map_append,List.map_cons,List.map_map,
      Function.comp_def,flatCore,addressTag]
    have hcp : List.map (fun c : Control n =>
        AddressTag.CP n (controlAddress c) (2^controlAddress c)) (controls n) =
        List.map (fun c => AddressTag.CP n c (2^c)) (List.range n).reverse := by
      simpa only [List.map_map,Function.comp_def] using hc
    have htail : (compileInstructions n).map
        (fun g => raiseExponent (addressTag g)) = (flatCore n).map raiseExponent := by
      simpa only [List.map_map,Function.comp_def] using ht
    rw [hcp]
    change AddressTag.H n :: _ ++ (compileInstructions n).map
        (fun g => raiseExponent (addressTag g)) = _
    rw [htail]

-- These are the literal addresses of the terminal swaps. The
-- executable checks their action independently for every public word;
-- all-depth permutation/readout equivalence remains a separate goal.
def reversalAddresses (n : ℕ) : List (ℕ × ℕ) :=
  (List.range (n/2)).map (fun i => (i,n-1-i))

theorem reversalAddresses_count (n : ℕ) :
    (reversalAddresses n).length=n/2 := by simp [reversalAddresses]

-- Direct address interpreter: unlike the typed compiler it uses
-- only a natural LSB wire address and the literal root exponent.
-- Out-of-domain addresses are not an admitted instruction.
def bitAt : (n : ℕ) → Word n → ℕ → Bool
  | 0, _, _ => false
  | n+1, x, t => if t=n then head x else bitAt n (tail x) t

def hadamardAt (a : ℂ) : (n : ℕ) → ℕ → WireOperator n
  | 0, _ => id
  | n+1, t => if t=n then hadamardHead a else liftTail (hadamardAt a n t)

def TagValid (n : ℕ) : AddressTag → Prop
  | .H t => t<n
  | .CP t c _ => c<t ∧ t<n

def tagOp (n : ℕ) (a w : ℂ) : AddressTag → WireOperator n
  | .H t => hadamardAt a n t
  | .CP t c p => fun v x =>
      w^(p*bval (bitAt n x t)*bval (bitAt n x c))*v x

theorem addressTag_valid {n : ℕ} (g : WireInstruction n) :
    TagValid n (addressTag g) := by
  induction g with
  | H n => simp [TagValid,addressTag]
  | CP c => exact ⟨controlAddress_bound c,Nat.lt_succ_self _⟩
  | under g ih =>
    cases h : addressTag g with
    | H t =>
      simp [TagValid,addressTag,h] at ih ⊢
      omega
    | CP t c p =>
      simp [TagValid,addressTag,h] at ih ⊢
      omega

theorem controlPhase_address {n : ℕ} (c : Control n) (w : ℂ)
    (b : Bool) (x : Word n) :
    controlPhase c w b x =
      w^(2^controlAddress c*bval b*bval (bitAt n x (controlAddress c))) := by
  induction c generalizing x with
  | here n =>
    simp [controlPhase,controlAddress,bitAt]
    congr 1
    ring
  | @there n c ih =>
    have hne : controlAddress c ≠ n := Nat.ne_of_lt (controlAddress_bound c)
    simp only [controlPhase,controlAddress,bitAt,if_neg hne]
    exact ih (tail x)

theorem tagOp_raise (n : ℕ) (a w : ℂ) (g : AddressTag)
    (h : TagValid n g) :
    tagOp (n+1) a w (raiseExponent g) =
      liftTail (tagOp n a (w^2) g) := by
  cases g with
  | H t =>
    have ht : t<n := h
    simp [raiseExponent,tagOp,hadamardAt,Nat.ne_of_lt ht]
  | CP t c p =>
    obtain ⟨hc,ht⟩ := h
    have hcn : c<n := hc.trans ht
    funext v x
    simp only [raiseExponent,tagOp,liftTail,bitAt,
      if_neg (Nat.ne_of_lt ht),if_neg (Nat.ne_of_lt hcn),cons_head_tail]
    rw [← pow_mul]
    congr 2
    ring

theorem tagOp_instruction (a : ℂ) {n : ℕ} (g : WireInstruction n) (w : ℂ) :
    tagOp n a w (addressTag g) = instructionOp a g w := by
  induction g generalizing w with
  | H n => simp [addressTag,tagOp,hadamardAt,instructionOp]
  | CP c =>
    funext v x
    have hc := controlAddress_bound c
    simp only [addressTag,tagOp,instructionOp,phaseOp,bitAt,if_pos rfl,
      if_neg (Nat.ne_of_lt hc)]
    rw [controlPhase_address c w (head x) (tail x)]
  | under g ih =>
    change tagOp _ a w (raiseExponent (addressTag g)) = _
    rw [tagOp_raise _ _ _ _ (addressTag_valid g),ih]
    rfl

theorem addressReplay_fourier (n : ℕ) (a w : ℂ) (h : WireRoot n w)
    (v : State n) (y : Word n) :
    replay ((addressTrace n).map (tagOp n a w)) v y =
      ∑ x : Word n, a^n*w^(wordValue n x*reverseValue n y)*v x := by
  simp only [addressTrace,List.map_map,Function.comp_def,tagOp_instruction]
  exact instructionReplay_fourier n a w h v y

#print axioms addressTag_valid
#print axioms tagOp_instruction
#print axioms addressReplay_fourier

#print axioms addressTrace_flat
-- Axis-permutation geometry: the C3 cube donor already separates
-- tensor transforms from involutive axis transposition. Here the
-- same separation pays the arbitrary-length terminal address chart,
-- without identifying the C3 product group with a cyclic 2^n group.
def swapAddress (a b x : ℕ) : ℕ :=
  if x=a then b else if x=b then a else x

def swapPrefix (n : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | k+1, x => swapAddress k (n-1-k) (swapPrefix n k x)

theorem swapPrefix_exact (n k x : ℕ) (hk : 2*k ≤ n) (hx : x<n) :
    swapPrefix n k x =
      if x<k ∨ n-k≤x then n-1-x else x := by
  induction k with
  | zero => simp [swapPrefix,not_le_of_gt hx]
  | succ k ih =>
    rw [swapPrefix,ih (by omega)]
    unfold swapAddress
    split_ifs <;> omega

theorem swapPrefix_full (n x : ℕ) (hx : x<n) :
    swapPrefix n (n/2) x = n-1-x := by
  rw [swapPrefix_exact n (n/2) x (by omega) hx]
  split_ifs <;> omega

def replayAddressPairs (pairs : List (ℕ × ℕ)) (x : ℕ) : ℕ :=
  pairs.foldl (fun i p => swapAddress p.1 p.2 i) x

theorem replayAddressPrefix (n k x : ℕ) :
    replayAddressPairs ((List.range k).map (fun i => (i,n-1-i))) x =
      swapPrefix n k x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.range_succ,List.map_append,List.map_cons,List.map_nil,
      replayAddressPairs,List.foldl_append,List.foldl_cons,List.foldl_nil]
    change swapAddress k (n-1-k)
      (replayAddressPairs ((List.range k).map (fun i => (i,n-1-i))) x) = _
    rw [ih]
    rfl

theorem reversalAddresses_action (n x : ℕ) (hx : x<n) :
    replayAddressPairs (reversalAddresses n) x = n-1-x := by
  rw [reversalAddresses,replayAddressPrefix,swapPrefix_full n x hx]

theorem reversalAddresses_involutive (n x : ℕ) (hx : x<n) :
    replayAddressPairs (reversalAddresses n)
      (replayAddressPairs (reversalAddresses n) x) = x := by
  rw [reversalAddresses_action n x hx,
    reversalAddresses_action n (n-1-x) (by omega)]
  omega

#print axioms swapPrefix_exact
#print axioms reversalAddresses_action
#print axioms reversalAddresses_involutive

#print axioms reversalAddresses_count
#print axioms compileInstructions_semantics
#print axioms instructionReplay_fourier
#print axioms addressTrace_count

-- Explicit finite input and reversed-output address charts.
-- No cardinality-only existence assumption is needed: every
-- address is constructed recursively by quotient/remainder.
theorem wordValue_bound (e : ℕ) (x : Word e) :
    wordValue e x < 2^e := by
  induction e with
  | zero => simp [wordValue]
  | succ e ih =>
    have ht := ih (tail x)
    rw [wordValue,pow_succ]
    cases h : head x <;> simp [bval,h] <;> omega

theorem reverseValue_bound (e : ℕ) (x : Word e) :
    reverseValue e x < 2^e := by
  induction e with
  | zero => simp [reverseValue]
  | succ e ih =>
    have ht := ih (tail x)
    rw [reverseValue,pow_succ]
    cases h : head x <;> simp [bval,h] <;> omega

def wordIndex (e : ℕ) (x : Word e) : Fin (2^e) :=
  ⟨wordValue e x,wordValue_bound e x⟩

def reverseIndex (e : ℕ) (x : Word e) : Fin (2^e) :=
  ⟨reverseValue e x,reverseValue_bound e x⟩

theorem wordValue_injective (e : ℕ) : Function.Injective (wordValue e) := by
  induction e with
  | zero => intro x y _; exact Subsingleton.elim _ _
  | succ e ih =>
    intro x y h
    have hx := wordValue_bound e (tail x)
    have hy := wordValue_bound e (tail y)
    have ht : wordValue e (tail x)=wordValue e (tail y) := by
      rw [wordValue,wordValue] at h
      cases h1 : head x <;> cases h2 : head y <;>
        simp [bval,h1,h2] at h <;> omega
    have hh : head x=head y := by
      rw [wordValue,wordValue,ht] at h
      have hp : 0 < (2:ℕ)^e := by positivity
      cases h1 : head x <;> cases h2 : head y <;>
        simp [bval,h1,h2] at h ⊢ <;> omega
    calc
      x = cons (head x) (tail x) := (cons_head_tail x).symm
      _ = cons (head y) (tail y) := by rw [hh,ih ht]
      _ = y := cons_head_tail y

theorem reverseValue_injective (e : ℕ) : Function.Injective (reverseValue e) := by
  induction e with
  | zero => intro x y _; exact Subsingleton.elim _ _
  | succ e ih =>
    intro x y h
    have ht : reverseValue e (tail x)=reverseValue e (tail y) := by
      rw [reverseValue,reverseValue] at h
      cases h1 : head x <;> cases h2 : head y <;>
        simp [bval,h1,h2] at h <;> omega
    have hh : head x=head y := by
      rw [reverseValue,reverseValue,ht] at h
      cases h1 : head x <;> cases h2 : head y <;>
        simp [bval,h1,h2] at h ⊢
    calc
      x = cons (head x) (tail x) := (cons_head_tail x).symm
      _ = cons (head y) (tail y) := by rw [hh,ih ht]
      _ = y := cons_head_tail y

theorem wordValue_surj (e k : ℕ) (hk : k<2^e) :
    ∃ x : Word e, wordValue e x=k := by
  induction e generalizing k with
  | zero =>
    have h : k=0 := by norm_num at hk; omega
    exact ⟨fun _ => false,by simp [wordValue,h]⟩
  | succ e ih =>
    rw [pow_succ] at hk
    by_cases h : k<2^e
    · obtain ⟨x,hx⟩ := ih k h
      exact ⟨cons false x,by simp [wordValue,bval,hx]⟩
    · obtain ⟨x,hx⟩ := ih (k-2^e) (by omega)
      refine ⟨cons true x,?_⟩
      simp [wordValue,bval,hx]
      omega

theorem reverseValue_surj (e k : ℕ) (hk : k<2^e) :
    ∃ x : Word e, reverseValue e x=k := by
  induction e generalizing k with
  | zero =>
    have h : k=0 := by simpa using hk
    exact ⟨fun _ => false,by simp [reverseValue,h]⟩
  | succ e ih =>
    rw [pow_succ] at hk
    obtain ⟨x,hx⟩ := ih (k/2) (by omega)
    by_cases h : k%2=0
    · refine ⟨cons false x,?_⟩
      simp [reverseValue,bval,hx]
      omega
    · refine ⟨cons true x,?_⟩
      simp [reverseValue,bval,hx]
      omega

noncomputable def wordEquiv (e : ℕ) : Word e ≃ Fin (2^e) :=
  Equiv.ofBijective (wordIndex e)
    ⟨fun x y h => wordValue_injective e (congrArg Fin.val h),
      fun k => by
        obtain ⟨x,hx⟩ := wordValue_surj e k.val k.isLt
        exact ⟨x,Fin.ext hx⟩⟩

noncomputable def reverseEquiv (e : ℕ) : Word e ≃ Fin (2^e) :=
  Equiv.ofBijective (reverseIndex e)
    ⟨fun x y h => reverseValue_injective e (congrArg Fin.val h),
      fun k => by
        obtain ⟨x,hx⟩ := reverseValue_surj e k.val k.isLt
        exact ⟨x,Fin.ext hx⟩⟩

-- All-state finite-index DFT correspondence, with the reversal
-- paid by the explicit bijection. A separate physical SWAP trace
-- can realize this chart; no cost of that trace is asserted here.
def indexedWire (e : ℕ) (a w : ℂ) (v : Fin (2^e) → ℂ)
    (y : Fin (2^e)) : ℂ :=
  replay (wireTrace e a w) (fun x => v (wordEquiv e x))
    ((reverseEquiv e).symm y)

theorem indexedWire_exact (e : ℕ) (a w : ℂ) (h : WireRoot e w)
    (v : Fin (2^e) → ℂ) (y : Fin (2^e)) :
    indexedWire e a w v y =
      ∑ x : Fin (2^e), a^e*w^(x.val*y.val)*v x := by
  unfold indexedWire
  rw [wireTrace_fourier e a w h]
  apply Fintype.sum_equiv (wordEquiv e)
  intro x
  have hy := congrArg Fin.val ((reverseEquiv e).apply_symm_apply y)
  change reverseValue e ((reverseEquiv e).symm y)=y.val at hy
  rw [hy]
  rfl

-- Same permutation acting on words, not merely a list of swapped
-- addresses. The permutation is pulled back to the amplitude chart.
def swappedWord (n : ℕ) (x : Word n) : Word n :=
  fun i => x ⟨replayAddressPairs (reversalAddresses n) i.val,by
    rw [reversalAddresses_action n i.val i.isLt]
    omega⟩

theorem swappedWord_eq (n : ℕ) (x : Word n) :
    swappedWord n x = fun i => x i.rev := by
  funext i
  unfold swappedWord
  congr 1
  apply Fin.ext
  exact reversalAddresses_action n i.val i.isLt

theorem wordValue_sum (n : ℕ) (x : Word n) :
    wordValue n x = ∑ i : Fin n, bval (x i)*2^(n-1-i.val) := by
  induction n with
  | zero => simp [wordValue]
  | succ n ih =>
    rw [wordValue,Fin.sum_univ_succ,ih]
    simp only [head,tail,Fin.val_zero,Fin.val_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    congr 2
    omega

theorem reverseValue_sum (n : ℕ) (x : Word n) :
    reverseValue n x = ∑ i : Fin n, bval (x i)*2^i.val := by
  induction n with
  | zero => simp [reverseValue]
  | succ n ih =>
    rw [reverseValue,Fin.sum_univ_succ,ih,Finset.mul_sum]
    simp only [head,tail,Fin.val_zero,Fin.val_succ,pow_zero,mul_one]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ]
    ring

theorem swappedWord_readout (n : ℕ) (x : Word n) :
    wordValue n (swappedWord n x) = reverseValue n x := by
  rw [swappedWord_eq,wordValue_sum,reverseValue_sum]
  apply Fintype.sum_equiv Fin.revPerm
  intro i
  change bval (x i.rev)*2^(n-1-i.val) = bval (x i.rev)*2^i.rev.val
  congr 2
  rfl

theorem swappedWord_involutive (n : ℕ) (x : Word n) :
    swappedWord n (swappedWord n x) = x := by
  rw [swappedWord_eq]
  funext i
  rw [swappedWord_eq]
  simp

-- Reopen the original output word through the existing canonical
-- input chart; the terminal permutation supplies exactly the
-- reverse output chart previously used by indexedWire.
theorem reverseEquiv_swap (n : ℕ) (x : Word n) :
    reverseEquiv n (swappedWord n x) = wordEquiv n x := by
  apply Fin.ext
  change reverseValue n (swappedWord n x) = wordValue n x
  rw [← swappedWord_readout n (swappedWord n x),swappedWord_involutive]

theorem reverseEquiv_symm_swap (n : ℕ) (y : Fin (2^n)) :
    (reverseEquiv n).symm y = swappedWord n ((wordEquiv n).symm y) := by
  apply (reverseEquiv n).injective
  rw [Equiv.apply_symm_apply,reverseEquiv_swap,Equiv.apply_symm_apply]

def addressWireWithTerminal (n : ℕ) (a w : ℂ) (v : Fin (2^n) → ℂ)
    (y : Fin (2^n)) : ℂ :=
  replay ((addressTrace n).map (tagOp n a w))
    (fun x => v (wordEquiv n x)) (swappedWord n ((wordEquiv n).symm y))

theorem addressWireWithTerminal_exact (n : ℕ) (a w : ℂ)
    (v : Fin (2^n) → ℂ) (y : Fin (2^n)) :
    addressWireWithTerminal n a w v y = indexedWire n a w v y := by
  unfold addressWireWithTerminal indexedWire
  rw [reverseEquiv_symm_swap]
  have h : (addressTrace n).map (tagOp n a w) = wireTrace n a w := by
    simp only [addressTrace,List.map_map,Function.comp_def,tagOp_instruction,
      compileInstructions_semantics]
  rw [h]

-- Sequential amplitude-state replay of the actual terminal pair
-- swaps. Each operation pulls back exactly two word coordinates.
-- The prefix commutation theorem pays the order of composition;
-- an arbitrary list of swaps need not commute.
theorem swapAddress_bound (n a b x : ℕ)
    (ha : a<n) (hb : b<n) (hx : x<n) :
    swapAddress a b x<n := by
  unfold swapAddress
  split_ifs <;> omega

theorem swapPrefix_commute (n k x : ℕ) (hk : 2*(k+1)≤n) (hx : x<n) :
    swapPrefix n k (swapAddress k (n-1-k) x) =
      swapAddress k (n-1-k) (swapPrefix n k x) := by
  have h0 : k<n := by omega
  have h1 : n-1-k<n := by omega
  rw [swapPrefix_exact n k _ (by omega) (swapAddress_bound n _ _ _ h0 h1 hx),
      swapPrefix_exact n k x (by omega) hx]
  unfold swapAddress
  split_ifs <;> omega

def pairSwapWord (n a b : ℕ) (ha : a<n) (hb : b<n) (x : Word n) : Word n :=
  fun i => x ⟨swapAddress a b i.val,swapAddress_bound n a b i.val ha hb i.isLt⟩

def prefixWord (n k : ℕ) (hk : 2*k≤n) (x : Word n) : Word n :=
  fun i => x ⟨swapPrefix n k i.val,by
    rw [swapPrefix_exact n k i.val hk i.isLt]
    split_ifs <;> omega⟩

def terminalReplay (n : ℕ) : (k : ℕ) → 2*k≤n → WireOperator n
  | 0, _ => id
  | k+1, hk => fun v x =>
      terminalReplay n k (by omega) v
        (pairSwapWord n k (n-1-k) (by omega) (by omega) x)

theorem terminalReplay_prefix (n k : ℕ) (hk : 2*k≤n)
    (v : State n) (x : Word n) :
    terminalReplay n k hk v x = v (prefixWord n k hk x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [terminalReplay,ih (by omega)]
    congr 1
    funext i
    unfold prefixWord pairSwapWord
    congr 1
    apply Fin.ext
    change swapAddress k (n-1-k) (swapPrefix n k i.val) =
      swapPrefix n (k+1) i.val
    rfl

theorem terminalReplay_exact (n : ℕ) (v : State n) (x : Word n) :
    terminalReplay n (n/2) (by omega) v x = v (swappedWord n x) := by
  rw [terminalReplay_prefix]
  congr 1
  funext i
  unfold prefixWord swappedWord
  congr 1
  apply Fin.ext
  rw [reversalAddresses_action n i.val i.isLt,swapPrefix_full n i.val i.isLt]

-- The complete sequential semantic replay, including terminal
-- swaps, uses the ordinary input chart for its final readout.
def sequentialAddressWire (n : ℕ) (a w : ℂ) (v : Fin (2^n) → ℂ)
    (y : Fin (2^n)) : ℂ :=
  terminalReplay n (n/2) (by omega)
    (replay ((addressTrace n).map (tagOp n a w))
      (fun x => v (wordEquiv n x))) ((wordEquiv n).symm y)

theorem sequentialAddressWire_exact (n : ℕ) (a w : ℂ)
    (v : Fin (2^n) → ℂ) (y : Fin (2^n)) :
    sequentialAddressWire n a w v y = indexedWire n a w v y := by
  unfold sequentialAddressWire
  rw [terminalReplay_exact]
  exact addressWireWithTerminal_exact n a w v y

#print axioms terminalReplay_prefix
#print axioms terminalReplay_exact
#print axioms sequentialAddressWire_exact

#print axioms addressWireWithTerminal_exact

#print axioms swappedWord_readout
#print axioms swappedWord_involutive

section Canonical
open DASHI.ShorTwoLevelResourceExact
open DASHI.ShorCanonicalComplexCharacterExact
open DASHI.ShorBornCumulativeWeldExact

theorem wireRoot_of_halfTurn (e : ℕ) (w : ℂ) (h : HalfTurn e w) :
    WireRoot e w := by cases e <;> exact h

theorem indexedWire_literal (e W : ℕ) (a w : ℂ) (h : WireRoot e w)
    (T : Table (2^e) W) (i : Fin (2^e)) (j : Fin W) :
    indexedWire e a w (fun k => T k j) i = literalTable a w e T i j := by
  rw [indexedWire_exact e a w h]
  unfold literalTable fourierRow
  rw [Finset.mul_sum,Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [Finset.mem_range] at hk
  simp [hk,Nat.mul_comm,mul_assoc]

-- Reuse the existing canonical character and normalization theorems,
-- rather than prove a second DFT interpretation of the bit chart.
theorem canonicalWire_exact (e W : ℕ) (N : ℕ+) (hN : (N:ℕ)=2^e)
    (T : Matrix (ZMod N) (Fin W) ℂ) (i : Fin (2^e)) (j : Fin W) :
    indexedWire e butterflyScale (root N) (fun k => readCanonical e W N hN T k j) i =
      readCanonical e W N hN (transform N T) i j := by
  rw [indexedWire_literal e W _ _ (wireRoot_of_halfTurn e _ (canonicalHalfTurn e N hN))]
  exact congrFun (congrFun (readCanonical_fourier e W N hN T) i) j

theorem sequentialCanonicalWire_exact (e W : ℕ) (N : ℕ+) (hN : (N:ℕ)=2^e)
    (T : Matrix (ZMod N) (Fin W) ℂ) (i : Fin (2^e)) (j : Fin W) :
    sequentialAddressWire e butterflyScale (root N)
      (fun k => readCanonical e W N hN T k j) i =
      readCanonical e W N hN (transform N T) i j := by
  rw [sequentialAddressWire_exact]
  exact canonicalWire_exact e W N hN T i j

#print axioms sequentialCanonicalWire_exact
#print axioms canonicalWire_exact
end Canonical

#print axioms wordEquiv
#print axioms reverseEquiv
#print axioms indexedWire_exact

#print axioms wireTrace_exact
#print axioms wireTrace_count
#print axioms wireTrace_fourier

#print axioms wireRun_fourier
#print axioms cascade_exact
#print axioms wire_basis_step
#print axioms wireRun_basis

#print axioms highPhase_zero
#print axioms phase_product
#print axioms wirePhase_product
end
end DASHI.ShorWireFourierPhaseExact
