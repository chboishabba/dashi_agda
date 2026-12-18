import Mathlib
import Mathlib.Logic.Equiv.Fin.Basic

/-!
Cut 46: independent finite-dimensional two-coordinate amplitude model.
A gate is an exact complex 2x2 unitary on a selected pair of rows, not a
whole DFT or oracle treated as an elementary instruction. Classical
source evaluation retains the same input/output table, with separate
coefficient multiplication, addition and logical gate counts.
No physical layout, bit-cost or Shor circuit synthesis claimed.
-/
namespace DASHI.ShorTwoLevelResourceExact
open Matrix
noncomputable section

structure Gate (Q : ℕ) where
  i j : Fin Q
  apart : i ≠ j
  u : Matrix (Fin 2) (Fin 2) ℂ
  unitaryLeft : uᴴ * u = 1
  unitaryRight : u * uᴴ = 1

variable {Q W : ℕ}
abbrev Table (Q W : ℕ) := Matrix (Fin Q) (Fin W) ℂ

def pairInput (g : Gate Q) (T : Table Q W) (k : Fin W) : Fin 2 → ℂ :=
  fun b => if b = 0 then T g.i k else T g.j k

def outputPair (g : Gate Q) (T : Table Q W) (k : Fin W) : Fin 2 → ℂ :=
  g.u.mulVec (pairInput g T k)

def act (g : Gate Q) (T : Table Q W) : Table Q W :=
  fun i k => if i = g.i then outputPair g T k 0
    else if i = g.j then outputPair g T k 1 else T i k

def adjoint (g : Gate Q) : Gate Q where
  i := g.i
  j := g.j
  apart := g.apart
  u := g.uᴴ
  unitaryLeft := by simpa using g.unitaryRight
  unitaryRight := by simpa using g.unitaryLeft

theorem pair_act (g : Gate Q) (T : Table Q W) (k : Fin W) :
    pairInput g (act g T) k = outputPair g T k := by
  funext b
  fin_cases b <;> simp [pairInput, act, g.apart, Ne.symm g.apart]

theorem adjoint_pair (g : Gate Q) (T : Table Q W) (k : Fin W) :
    pairInput g (act (adjoint g) (act g T)) k = pairInput g T k := by
  change pairInput (adjoint g) (act (adjoint g) (act g T)) k = _
  rw [pair_act]
  change g.uᴴ.mulVec (pairInput g (act g T) k) = _
  rw [pair_act]
  change g.uᴴ.mulVec (g.u.mulVec (pairInput g T k)) = _
  rw [Matrix.mulVec_mulVec, g.unitaryLeft, Matrix.one_mulVec]

theorem inverse (g : Gate Q) (T : Table Q W) :
    act (adjoint g) (act g T) = T := by
  ext i k
  by_cases hi : i = g.i
  · subst i
    have h := congrFun (adjoint_pair g T k) 0
    simpa [pairInput] using h
  · by_cases hj : i = g.j
    · subst i
      have h := congrFun (adjoint_pair g T k) 1
      simpa [pairInput] using h
    · simp [act, adjoint, hi, hj]

-- Independent arithmetic syntax used by the classical coefficient model.
inductive Expr where
  | value : ℂ → Expr
  | add : Expr → Expr → Expr
  | mul : Expr → Expr → Expr

def Expr.eval : Expr → ℂ
  | .value x => x
  | .add x y => x.eval + y.eval
  | .mul x y => x.eval * y.eval

def Expr.adds : Expr → ℕ
  | .value _ => 0
  | .add x y => 1 + x.adds + y.adds
  | .mul x y => x.adds + y.adds

def Expr.muls : Expr → ℕ
  | .value _ => 0
  | .add x y => x.muls + y.muls
  | .mul x y => 1 + x.muls + y.muls

def rowExpr (g : Gate Q) (T : Table Q W) (k : Fin W) (b : Fin 2) : Expr :=
  .add (.mul (.value (g.u b 0)) (.value (T g.i k)))
       (.mul (.value (g.u b 1)) (.value (T g.j k)))

theorem rowExpr_exact (g : Gate Q) (T : Table Q W) (k : Fin W) (b : Fin 2) :
    (rowExpr g T k b).eval = outputPair g T k b := by
  simp [rowExpr, Expr.eval, outputPair, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, pairInput]

def classicalAct (g : Gate Q) (T : Table Q W) : Table Q W :=
  fun i k => if i = g.i then (rowExpr g T k 0).eval
    else if i = g.j then (rowExpr g T k 1).eval else T i k

theorem classicalAct_exact (g : Gate Q) (T : Table Q W) :
    classicalAct g T = act g T := by
  ext i k
  simp only [classicalAct, act, rowExpr_exact]

def gateAdds (g : Gate Q) (T : Table Q W) : ℕ :=
  ∑ k : Fin W, ∑ b : Fin 2, (rowExpr g T k b).adds

def gateMuls (g : Gate Q) (T : Table Q W) : ℕ :=
  ∑ k : Fin W, ∑ b : Fin 2, (rowExpr g T k b).muls

theorem gateAdds_exact (g : Gate Q) (T : Table Q W) :
    gateAdds g T = W * 2 := by simp [gateAdds, rowExpr, Expr.adds, Fin.sum_univ_two]

theorem gateMuls_exact (g : Gate Q) (T : Table Q W) :
    gateMuls g T = W * 4 := by simp [gateMuls, rowExpr, Expr.muls, Fin.sum_univ_two]

def run : List (Gate Q) → Table Q W → Table Q W
  | [], T => T
  | g :: gs, T => run gs (act g T)

def classicalRun : List (Gate Q) → Table Q W → Table Q W × ℕ × ℕ
  | [], T => (T, 0, 0)
  | g :: gs, T =>
    let r := classicalRun gs (classicalAct g T)
    (r.1, gateAdds g T + r.2.1, gateMuls g T + r.2.2)

theorem trace_exact (gs : List (Gate Q)) (T : Table Q W) :
    (classicalRun gs T).1 = run gs T := by
  induction gs generalizing T with
  | nil => rfl
  | cons g gs ih =>
    simp only [classicalRun, run, classicalAct_exact]
    exact ih _

theorem trace_adds (gs : List (Gate Q)) (T : Table Q W) :
    (classicalRun gs T).2.1 = gs.length * (W * 2) := by
  induction gs generalizing T with
  | nil => simp [classicalRun]
  | cons g gs ih =>
    simp [classicalRun, gateAdds_exact, ih, Nat.succ_mul, Nat.add_comm]

theorem trace_muls (gs : List (Gate Q)) (T : Table Q W) :
    (classicalRun gs T).2.2 = gs.length * (W * 4) := by
  induction gs generalizing T with
  | nil => simp [classicalRun]
  | cons g gs ih =>
    simp [classicalRun, gateMuls_exact, ih, Nat.succ_mul, Nat.add_comm]

-- Any independently proved realization of a specified map can now be
-- consumed without identifying gate counts with scalar operation counts.
theorem realized_map (gs : List (Gate Q)) (f : Table Q W → Table Q W)
    (h : ∀ T, run gs T = f T) (T : Table Q W) :
    (classicalRun gs T).1 = f T ∧
    (classicalRun gs T).2.1 = gs.length * (W * 2) ∧
    (classicalRun gs T).2.2 = gs.length * (W * 4) :=
  ⟨(trace_exact gs T).trans (h T), trace_adds gs T, trace_muls gs T⟩

#print axioms inverse
#print axioms trace_exact
#print axioms realized_map


-- Model-specific lower bound from the actual execution footprint.
-- An untouched row retains ALL its original target coordinates.
def footprint (gs : List (Gate Q)) : Finset (Fin Q) :=
  gs.foldr (fun g s => insert g.i (insert g.j s)) ∅

theorem untouched (gs : List (Gate Q)) (T : Table Q W)
    (i : Fin Q) (hi : i ∉ footprint gs) (k : Fin W) :
    run gs T i k = T i k := by
  induction gs generalizing T with
  | nil => rfl
  | cons g gs ih =>
    have hh : i ≠ g.i ∧ i ≠ g.j ∧ i ∉ footprint gs := by
      simpa [footprint, not_or] using hi
    rw [run, ih (act g T) hh.2.2]
    simp [act, hh.1, hh.2.1]

theorem footprint_bound (gs : List (Gate Q)) :
    (footprint gs).card ≤ 2 * gs.length := by
  induction gs with
  | nil => simp [footprint]
  | cons g gs ih =>
    change (insert g.i (insert g.j (footprint gs))).card ≤ 2 * (gs.length+1)
    have h₁ := Finset.card_insert_le g.i (insert g.j (footprint gs))
    have h₂ := Finset.card_insert_le g.j (footprint gs)
    omega

theorem all_rows_change_bound (gs : List (Gate Q)) (T : Table Q W)
    (h : ∀ i, ∃ k, run gs T i k ≠ T i k) :
    Q ≤ 2 * gs.length := by
  have hall : footprint gs = Finset.univ := by
    ext i
    simp only [Finset.mem_univ, iff_true]
    by_contra hi
    obtain ⟨k, hk⟩ := h i
    exact hk (untouched gs T i hi k)
  simpa [hall] using footprint_bound gs

-- The already defined evaluator has equal observable outputs, not
-- merely a related resource-count field. The law transfers only for
-- the SAME observer on the SAME state.
theorem trace_observation {Outcome : Type*} (observe : Table Q W → Outcome)
    (gs : List (Gate Q)) (T : Table Q W) :
    observe (classicalRun gs T).1 = observe (run gs T) :=
  congrArg observe (trace_exact gs T)

#print axioms untouched
#print axioms all_rows_change_bound
#print axioms trace_observation



-- Cut48: bidirectional exact replay at the actual declared local trace
-- granularity. This does not embed arbitrary classical irreversible maps
-- into a unitary model or synthesize a source-specific Fourier circuit.
theorem run_append (as bs : List (Gate Q)) (T : Table Q W) :
    run (as ++ bs) T = run bs (run as T) := by
  induction as generalizing T with
  | nil => rfl
  | cons g gs ih => exact ih (act g T)

def reverseTrace (gs : List (Gate Q)) : List (Gate Q) :=
  gs.reverse.map adjoint

theorem reverse_length (gs : List (Gate Q)) :
    (reverseTrace gs).length = gs.length := by simp [reverseTrace]

theorem reverse_cons (g : Gate Q) (gs : List (Gate Q)) :
    reverseTrace (g :: gs) = reverseTrace gs ++ [adjoint g] := by
  simp [reverseTrace, List.reverse_cons]

theorem reverse_exact (gs : List (Gate Q)) (T : Table Q W) :
    run (reverseTrace gs) (run gs T) = T := by
  induction gs generalizing T with
  | nil => rfl
  | cons g gs ih =>
    rw [reverse_cons, run_append]
    change act (adjoint g) (run (reverseTrace gs) (run gs (act g T))) = T
    rw [ih, inverse]

theorem run_injective (gs : List (Gate Q)) :
    Function.Injective (run gs : Table Q W → Table Q W) := by
  intro T U h
  have hh := congrArg (run (reverseTrace gs)) h
  simpa only [reverse_exact] using hh

theorem classical_reverse_exact (gs : List (Gate Q)) (T : Table Q W) :
    (classicalRun (reverseTrace gs) (classicalRun gs T).1).1 = T := by
  simp only [trace_exact, reverse_exact]

theorem classical_reverse_cost (gs : List (Gate Q)) (T : Table Q W) :
    (classicalRun (reverseTrace gs) (classicalRun gs T).1).2.1 =
      gs.length * (W * 2) ∧
    (classicalRun (reverseTrace gs) (classicalRun gs T).1).2.2 =
      gs.length * (W * 4) := by
  rw [trace_adds, trace_muls, reverse_length]
  exact ⟨rfl, rfl⟩

-- A genuinely lossy observation cannot equal a reversible trace on the
-- same state space. A reverse compiler must retain a discriminating
-- residual, restrict its domain, or explicitly admit measurement/loss.
theorem collision_not_reversible (f : Table Q W → Table Q W)
    (T U : Table Q W) (hne : T ≠ U) (hcollision : f T = f U)
    (gs : List (Gate Q)) (h : ∀ X, run gs X = f X) : False := by
  apply hne
  apply run_injective gs
  rw [h T, h U, hcollision]

-- Retaining an additional record can restore reversibility only if it
-- separates every collision of the observed coordinate.
theorem residual_separates {X Y R : Type*} (observe : X → Y) (residual : X → R)
    (h : Function.Injective (fun x => (observe x, residual x)))
    {x y : X} (hne : x ≠ y) (ho : observe x = observe y) :
    residual x ≠ residual y := by
  intro hr
  exact hne (h (Prod.ext ho hr))

#print axioms reverse_exact
#print axioms classical_reverse_cost
#print axioms collision_not_reversible
#print axioms residual_separates



-- Cut49: the original exponent-row library cannot implement arbitrary
-- joint-register transformations. This is a concrete model obstruction.
def ZeroColumn (T : Table Q W) (k : Fin W) : Prop :=
  ∀ i, T i k = 0

theorem act_zero_column (g : Gate Q) (T : Table Q W) (k : Fin W)
    (h : ZeroColumn T k) : ZeroColumn (act g T) k := by
  intro i
  have hp : pairInput g T k = 0 := by
    funext b
    simp [pairInput, h]
  have ho : outputPair g T k = 0 := by
    simp [outputPair, hp]
  simp [act, ho, h]

theorem run_zero_column (gs : List (Gate Q)) (T : Table Q W) (k : Fin W)
    (h : ZeroColumn T k) : ZeroColumn (run gs T) k := by
  induction gs generalizing T with
  | nil => exact h
  | cons g gs ih => exact ih (act g T) (act_zero_column g T k h)

theorem cannot_create_target_column (gs : List (Gate Q))
    (T U : Table Q W) (k : Fin W) (h : ZeroColumn T k)
    (hne : ∃ i, U i k ≠ 0) : run gs T ≠ U := by
  intro he
  obtain ⟨i, hi⟩ := hne
  exact hi (he ▸ run_zero_column gs T k h i)

-- Joint coordinate chart. The full state is retained, not projected to
-- an exponent marginal. A two-level gate in this chart addresses two
-- joint coordinates and is still not a physical qubit gate.
def jointIndex : Fin Q × Fin W ≃ Fin (Q*W) := finProdFinEquiv

def flatten (T : Table Q W) : Table (Q*W) 1 :=
  fun i _ => let p := jointIndex.symm i; T p.1 p.2

def unflatten (T : Table (Q*W) 1) : Table Q W :=
  fun i k => T (jointIndex (i,k)) 0

theorem unflatten_flatten (T : Table Q W) :
    unflatten (flatten T) = T := by
  ext i k
  simp [unflatten, flatten]

theorem flatten_unflatten (T : Table (Q*W) 1) :
    flatten (unflatten T) = T := by
  ext i k
  have hk : k = 0 := Subsingleton.elim _ _
  subst k
  simp [flatten, unflatten]

def jointRun (gs : List (Gate (Q*W))) (T : Table Q W) : Table Q W :=
  unflatten (run gs (flatten T))

theorem jointReverse (gs : List (Gate (Q*W))) (T : Table Q W) :
    jointRun (reverseTrace gs) (jointRun gs T) = T := by
  simp only [jointRun, flatten_unflatten, reverse_exact, unflatten_flatten]

def jointClassical (gs : List (Gate (Q*W))) (T : Table Q W) :
    Table Q W × ℕ × ℕ :=
  let receipt := classicalRun gs (flatten T)
  (unflatten receipt.1, receipt.2)

theorem jointClassical_exact (gs : List (Gate (Q*W))) (T : Table Q W) :
    (jointClassical gs T).1 = jointRun gs T ∧
    (jointClassical gs T).2.1 = gs.length * 2 ∧
    (jointClassical gs T).2.2 = gs.length * 4 := by
  unfold jointClassical jointRun
  simp [trace_exact, trace_adds, trace_muls]

-- Original Fourier source, split into literal even/odd input indices.
-- Cooley--Tukey factorization, not an assertion that a whole transform
-- is one hardware primitive. These identities hold for every column.
theorem sum_even_odd (m : ℕ) (f : ℕ → ℂ) :
    (∑ i in Finset.range (2*m), f i) =
      (∑ i in Finset.range m, f (2*i)) +
      (∑ i in Finset.range m, f (2*i+1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1) = (2*m+1)+1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih]
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    ring

def fourierRow (m : ℕ) (w a : ℂ) (v : ℕ → ℂ) (k : ℕ) : ℂ :=
  a * ∑ i in Finset.range m, w^(k*i)*v i

-- A normalized butterfly of the two actual lower-order rows.
theorem fourier_butterfly_low (m k : ℕ) (w a b : ℂ) (v : ℕ → ℂ) :
    fourierRow (2*m) w (a*b) v k =
      a * (fourierRow m (w^2) b (fun i => v (2*i)) k +
        w^k * fourierRow m (w^2) b (fun i => v (2*i+1)) k) := by
  unfold fourierRow
  rw [sum_even_odd]
  have he : (∑ i in Finset.range m, w^(k*(2*i))*v (2*i)) =
      ∑ i in Finset.range m, (w^2)^(k*i)*v (2*i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [← pow_mul]
    congr 2
    ring
  have ho : (∑ i in Finset.range m, w^(k*(2*i+1))*v (2*i+1)) =
      w^k * ∑ i in Finset.range m, (w^2)^(k*i)*v (2*i+1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← mul_assoc, ← pow_mul, ← pow_add]
    congr 2
    ring
  rw [he, ho]
  ring

theorem fourier_butterfly_high (m k : ℕ) (w a b : ℂ) (v : ℕ → ℂ)
    (half : w^m = -1) :
    fourierRow (2*m) w (a*b) v (k+m) =
      a * (fourierRow m (w^2) b (fun i => v (2*i)) k -
        w^k * fourierRow m (w^2) b (fun i => v (2*i+1)) k) := by
  unfold fourierRow
  rw [sum_even_odd]
  have whole : w^(m+m) = 1 := by rw [pow_add, half]; norm_num
  have he : (∑ i in Finset.range m, w^((k+m)*(2*i))*v (2*i)) =
      ∑ i in Finset.range m, (w^2)^(k*i)*v (2*i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [show (k+m)*(2*i) = k*(2*i)+(m+m)*i by ring,
      pow_add, pow_mul w (m+m) i, whole, one_pow, mul_one, ← pow_mul]
    congr 2
    ring
  have ho : (∑ i in Finset.range m, w^((k+m)*(2*i+1))*v (2*i+1)) =
      -(w^k * ∑ i in Finset.range m, (w^2)^(k*i)*v (2*i+1)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [show (k+m)*(2*i+1) = k*(2*i+1)+(m+m)*i+m by ring,
      pow_add, pow_add, pow_mul w (m+m) i, whole, one_pow, mul_one, half,
      show k*(2*i+1) = k+2*(k*i) by ring, pow_add, pow_mul w 2 (k*i)]
    ring
  rw [he, ho]
  ring

-- Complete recursive normalized butterfly expression. The depth, not
-- an opaque supplied gate trace, determines the actual child calls.
-- Inputs outside [0,2^depth) are not read. Output equality is claimed
-- only inside that interval.
def radixRow (a : ℂ) : ℕ → ℂ → (ℕ → ℂ) → ℕ → ℂ
  | 0, _, v, _ => v 0
  | e+1, w, v, k =>
    let m := 2^e
    let j := if k < m then k else k-m
    let E := radixRow a e (w^2) (fun i => v (2*i)) j
    let O := radixRow a e (w^2) (fun i => v (2*i+1)) j
    if k < m then a * (E + w^j * O) else a * (E - w^j * O)

def HalfTurn : ℕ → ℂ → Prop
  | 0, _ => True
  | e+1, w => w^(2^e) = -1

theorem halfTurn_child (e : ℕ) (w : ℂ) (h : HalfTurn (e+1) w) :
    HalfTurn e (w^2) := by
  cases e with
  | zero => trivial
  | succ e =>
    change (w^2)^(2^e) = -1
    change w^(2^(e+1)) = -1 at h
    rw [← pow_mul, show 2 * 2^e = 2^(e+1) by rw [pow_succ]; ring]
    exact h

theorem radixRow_exact (a : ℂ) (e : ℕ) (w : ℂ) (v : ℕ → ℂ)
    (h : HalfTurn e w) (k : ℕ) (hk : k < 2^e) :
    radixRow a e w v k = fourierRow (2^e) w (a^e) v k := by
  induction e generalizing w v k with
  | zero => simp [radixRow, fourierRow]
  | succ e ih =>
    have hc := halfTurn_child e w h
    have hpow : 2^(e+1) = 2 * 2^e := by rw [pow_succ]; ring
    by_cases hlo : k < 2^e
    · simp only [radixRow, if_pos hlo]
      rw [ih _ _ hc _ hlo, ih _ _ hc _ hlo, hpow,
        show a^(e+1) = a * a^e by rw [pow_succ]; ring]
      exact (fourier_butterfly_low (2^e) k w a (a^e) v).symm
    · have hj : k-2^e < 2^e := by rw [hpow] at hk; omega
      have eq : k-2^e+2^e = k := by omega
      simp only [radixRow, if_neg hlo]
      rw [ih _ _ hc _ hj, ih _ _ hc _ hj, hpow,
        show a^(e+1) = a * a^e by rw [pow_succ]; ring]
      change w^(2^e) = -1 at h
      simpa only [eq] using
        (fourier_butterfly_high (2^e) (k-2^e) w a (a^e) v h).symm

-- The executed table shares each lower transform across both outputs.
-- This recurrence counts the actual two-row combine schedule, rather
-- than the duplicated expression tree of an isolated output row.
def butterflyCount : ℕ → ℕ
  | 0 => 0
  | e+1 => 2 * butterflyCount e + 2^e

theorem butterflyCount_double (e : ℕ) :
    2 * butterflyCount e = e * 2^e := by
  induction e with
  | zero => simp [butterflyCount]
  | succ e ih =>
    rw [butterflyCount, pow_succ]
    calc
      2 * (2 * butterflyCount e + 2^e) =
          2 * (2 * butterflyCount e) + 2 * 2^e := by ring
      _ = (e+1) * (2^e*2) := by rw [ih]; ring

-- The specialized pair evaluator shares the twiddle product. It uses
-- two additions/subtractions and three products per target column;
-- subtraction/negation is accounted separately in the reference.
def sharedPair (a tw x y : ℂ) : ℂ × ℂ :=
  let t := tw*y
  (a*(x+t), a*(x-t))

theorem sharedPair_exact (a tw x y : ℂ) :
    sharedPair a tw x y = (a*(x+tw*y), a*(x-tw*y)) := rfl

def radixCoreAdds (e W : ℕ) : ℕ := 2*W*butterflyCount e
def radixCoreMuls (e W : ℕ) : ℕ := 3*W*butterflyCount e

theorem radixCoreAdds_exact (e W : ℕ) :
    radixCoreAdds e W = W*e*2^e := by
  unfold radixCoreAdds
  calc
    2*W*butterflyCount e = W*(2*butterflyCount e) := by ring
    _ = W*e*2^e := by rw [butterflyCount_double]; ring

theorem radixCoreMuls_exact (e W : ℕ) :
    2*radixCoreMuls e W = 3*W*e*2^e := by
  unfold radixCoreMuls
  calc
    2*(3*W*butterflyCount e) = 3*W*(2*butterflyCount e) := by ring
    _ = 3*W*e*2^e := by rw [butterflyCount_double]; ring

-- Every table column is evaluated by the very same recursion. The
-- equality is pointwise on the original finite index range, not on
-- a projection or a separately normalized output distribution.
def radixTable (a w : ℂ) (e : ℕ) (T : Table (2^e) W) : Table (2^e) W :=
  fun k j => radixRow a e w (fun i => if hi : i < 2^e then T ⟨i,hi⟩ j else 0) k.val

def literalTable (a w : ℂ) (e : ℕ) (T : Table (2^e) W) : Table (2^e) W :=
  fun k j => fourierRow (2^e) w (a^e)
    (fun i => if hi : i < 2^e then T ⟨i,hi⟩ j else 0) k.val

theorem radixTable_exact (a w : ℂ) (e : ℕ) (T : Table (2^e) W)
    (h : HalfTurn e w) : radixTable a w e T = literalTable a w e T := by
  ext k j
  exact radixRow_exact a e w _ h k.val k.isLt

-- Address geometry used by the concrete reference compiler:
-- child even/odd embeddings, disjoint pair sweep, logical output
-- address. Natural addresses here permit the frame theorem to be
-- stated independently of the ambient target width.
structure AddressedButterfly where
  left right : ℕ
  twiddle : ℂ

def addressAct (a : ℂ) (g : AddressedButterfly) (v : ℕ → ℂ) : ℕ → ℂ :=
  fun x => if x = g.left then a*(v g.left + g.twiddle*v g.right)
    else if x = g.right then a*(v g.left - g.twiddle*v g.right)
    else v x

def addressRun (a : ℂ) : List AddressedButterfly → (ℕ → ℂ) → ℕ → ℂ
  | [], v => v
  | g::gs, v => addressRun a gs (addressAct a g v)

theorem addressRun_append (a : ℂ) (gs hs : List AddressedButterfly)
    (v : ℕ → ℂ) :
    addressRun a (gs++hs) v = addressRun a hs (addressRun a gs v) := by
  induction gs generalizing v with
  | nil => rfl
  | cons g gs ih => exact ih _

theorem addressRun_frame (a : ℂ) (gs : List AddressedButterfly)
    (v : ℕ → ℂ) (x : ℕ)
    (h : ∀ g ∈ gs, x ≠ g.left ∧ x ≠ g.right) :
    addressRun a gs v x = v x := by
  induction gs generalizing v with
  | nil => rfl
  | cons g gs ih =>
    change addressRun a gs (addressAct a g v) x = v x
    rw [ih _ (fun t ht => h t (by simp [ht]))]
    have hg := h g (by simp)
    simp [addressAct,hg.1,hg.2]

-- An actual disjoint sweep, not a simultaneous update postulate.
theorem sweep_pair (a : ℂ) (is : List ℕ) (g : ℕ → AddressedButterfly)
    (nd : is.Nodup) (sep : ∀ i ∈ is, ∀ j ∈ is, i ≠ j →
      (g i).left ≠ (g j).left ∧ (g i).left ≠ (g j).right ∧
      (g i).right ≠ (g j).left ∧ (g i).right ≠ (g j).right)
    (apart : ∀ i ∈ is, (g i).left ≠ (g i).right)
    (v : ℕ → ℂ) (k : ℕ) (hk : k ∈ is) :
    addressRun a (is.map g) v (g k).left =
      a*(v (g k).left + (g k).twiddle*v (g k).right) ∧
    addressRun a (is.map g) v (g k).right =
      a*(v (g k).left - (g k).twiddle*v (g k).right) := by
  induction is generalizing v with
  | nil => simp at hk
  | cons i is ih =>
    have ni := List.nodup_cons.mp nd
    have si : ∀ j ∈ is, i ≠ j := fun j hj eq => ni.1 (eq ▸ hj)
    rcases List.mem_cons.mp hk with eq | hk
    · subst k
      have frameL : ∀ t ∈ is.map g, (g i).left ≠ t.left ∧ (g i).left ≠ t.right := by
        intro t ht
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht
        exact ⟨(sep i (by simp) j (by simp [hj]) (si j hj)).1,
          (sep i (by simp) j (by simp [hj]) (si j hj)).2.1⟩
      have frameR : ∀ t ∈ is.map g, (g i).right ≠ t.left ∧ (g i).right ≠ t.right := by
        intro t ht
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht
        exact (sep i (by simp) j (by simp [hj]) (si j hj)).2.2
      simp only [List.map_cons,addressRun]
      rw [addressRun_frame a _ _ _ frameL, addressRun_frame a _ _ _ frameR]
      simp [addressAct,Ne.symm (apart i (by simp))]
    · have hp := ih ni.2 (fun j hj l hl ne => sep j (by simp [hj]) l (by simp [hl]) ne)
        (fun j hj => apart j (by simp [hj])) (addressAct a (g i) v) hk
      have hsep := sep k (by simp [hk]) i (by simp) (Ne.symm (si k hk))
      simpa [addressAct,hsep.1,hsep.2.1,hsep.2.2.1,hsep.2.2.2,addressRun] using hp

def logicalAddress : ℕ → ℕ → ℕ
  | 0, _ => 0
  | e+1, k => if k < 2^e then 2*logicalAddress e k
      else 2*logicalAddress e (k-2^e)+1

theorem logicalAddress_bound (e k : ℕ) (hk : k < 2^e) :
    logicalAddress e k < 2^e := by
  induction e generalizing k with
  | zero => simp [logicalAddress]
  | succ e ih =>
    rw [pow_succ] at hk ⊢
    by_cases h : k < 2^e
    · simp only [logicalAddress,if_pos h]
      have := ih k h
      omega
    · simp only [logicalAddress,if_neg h]
      have := ih (k-2^e) (by omega)
      omega

theorem logicalAddress_injective (e k l : ℕ) (hk : k < 2^e)
    (hl : l < 2^e) (h : logicalAddress e k = logicalAddress e l) : k = l := by
  induction e generalizing k l with
  | zero => simp at hk hl; omega
  | succ e ih =>
    rw [pow_succ] at hk hl
    by_cases hk' : k < 2^e <;> by_cases hl' : l < 2^e
    · simp only [logicalAddress,if_pos hk',if_pos hl'] at h
      exact ih k l hk' hl' (by omega)
    · simp only [logicalAddress,if_pos hk',if_neg hl'] at h
      omega
    · simp only [logicalAddress,if_neg hk',if_pos hl'] at h
      omega
    · simp only [logicalAddress,if_neg hk',if_neg hl'] at h
      have he := ih (k-2^e) (l-2^e) (by omega) (by omega) (by omega)
      omega

def addressPair (e : ℕ) (w : ℂ) (addr : ℕ → ℕ) (k : ℕ) : AddressedButterfly :=
  ⟨addr (2*logicalAddress e k), addr (2*logicalAddress e k+1), w^k⟩

def addressCompile : ℕ → ℂ → (ℕ → ℕ) → List AddressedButterfly
  | 0, _, _ => []
  | e+1, w, addr =>
    addressCompile e (w^2) (fun i => addr (2*i)) ++
    addressCompile e (w^2) (fun i => addr (2*i+1)) ++
    (List.range (2^e)).map (addressPair e w addr)

theorem addressCompile_count (e : ℕ) (w : ℂ) (addr : ℕ → ℕ) :
    (addressCompile e w addr).length = butterflyCount e := by
  induction e generalizing w addr with
  | zero => rfl
  | succ e ih =>
    simp [addressCompile,butterflyCount,ih,List.length_range]
    omega

-- Both addresses of every instruction lie in the original chart.
theorem addressCompile_support (e : ℕ) (w : ℂ) (addr : ℕ → ℕ)
    (g : AddressedButterfly) (hg : g ∈ addressCompile e w addr) :
    (∃ i < 2^e, g.left = addr i) ∧ (∃ i < 2^e, g.right = addr i) := by
  induction e generalizing w addr with
  | zero => simp [addressCompile] at hg
  | succ e ih =>
    simp only [addressCompile,List.mem_append] at hg
    rw [pow_succ]
    rcases hg with (he | ho) | hc
    · obtain ⟨⟨i,hi,hgi⟩,⟨j,hj,hgj⟩⟩ := ih _ _ he
      exact ⟨⟨2*i,by omega,hgi⟩,⟨2*j,by omega,hgj⟩⟩
    · obtain ⟨⟨i,hi,hgi⟩,⟨j,hj,hgj⟩⟩ := ih _ _ ho
      exact ⟨⟨2*i+1,by omega,hgi⟩,⟨2*j+1,by omega,hgj⟩⟩
    · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hc
      have h := logicalAddress_bound e k (List.mem_range.mp hk)
      exact ⟨⟨2*logicalAddress e k,by omega,rfl⟩,
        ⟨2*logicalAddress e k+1,by omega,rfl⟩⟩

theorem addressCompile_frame (a : ℂ) (e : ℕ) (w : ℂ) (addr : ℕ → ℕ)
    (v : ℕ → ℂ) (x : ℕ) (hx : ∀ i < 2^e, x ≠ addr i) :
    addressRun a (addressCompile e w addr) v x = v x := by
  apply addressRun_frame
  intro g hg
  obtain ⟨⟨i,hi,ei⟩,⟨j,hj,ej⟩⟩ := addressCompile_support e w addr g hg
  exact ⟨ei ▸ hx i hi,ej ▸ hx j hj⟩

-- Full recursive trace correspondence, for every input in every
-- injective ambient chart. The output address is explicit; it is
-- not silently identified with natural Fourier output order.
theorem addressCompile_exact (a : ℂ) (e : ℕ) (w : ℂ) (addr : ℕ → ℕ)
    (inj : Function.Injective addr) (v : ℕ → ℂ) (k : ℕ) (hk : k < 2^e) :
    addressRun a (addressCompile e w addr) v (addr (logicalAddress e k)) =
      radixRow a e w (fun i => v (addr i)) k := by
  induction e generalizing w addr v k with
  | zero => rfl
  | succ e ih =>
    let m := 2^e
    let ev : ℕ → ℕ := fun i => addr (2*i)
    let od : ℕ → ℕ := fun i => addr (2*i+1)
    let E := addressRun a (addressCompile e (w^2) ev) v
    let O := addressRun a (addressCompile e (w^2) od) E
    have ie : Function.Injective ev := fun i j eq => by
      have h := inj eq; omega
    have io : Function.Injective od := fun i j eq => by
      have h := inj eq; omega
    have eo : ∀ i j, ev i ≠ od j := fun i j eq => by
      have h := inj eq; omega
    have Eexact : ∀ j < m, O (ev (logicalAddress e j)) =
        radixRow a e (w^2) (fun i => v (ev i)) j := by
      intro j hj
      change addressRun a (addressCompile e (w^2) od) E _ = _
      rw [addressCompile_frame a e (w^2) od E _ (fun i _ => eo _ i)]
      exact ih _ _ ie _ _ hj
    have Oexact : ∀ j < m, O (od (logicalAddress e j)) =
        radixRow a e (w^2) (fun i => v (od i)) j := by
      intro j hj
      change addressRun a (addressCompile e (w^2) od) E _ = _
      rw [ih _ _ io _ _ hj]
      congr 1
      funext i
      exact addressCompile_frame a e (w^2) ev v (od i) (fun l _ => Ne.symm (eo l i))
    have apart : ∀ j ∈ List.range m,
        (addressPair e w addr j).left ≠ (addressPair e w addr j).right :=
      fun j _ => eo _ _
    have sep : ∀ i ∈ List.range m, ∀ j ∈ List.range m, i ≠ j →
        (addressPair e w addr i).left ≠ (addressPair e w addr j).left ∧
        (addressPair e w addr i).left ≠ (addressPair e w addr j).right ∧
        (addressPair e w addr i).right ≠ (addressPair e w addr j).left ∧
        (addressPair e w addr i).right ≠ (addressPair e w addr j).right := by
      intro i hi j hj ne
      have hrev : logicalAddress e i ≠ logicalAddress e j := fun eq =>
        ne (logicalAddress_injective e i j (List.mem_range.mp hi) (List.mem_range.mp hj) eq)
      refine ⟨?_,eo _ _,Ne.symm (eo _ _),?_⟩ <;>
        intro eq <;> apply hrev <;> have h := inj eq <;> omega
    rw [pow_succ] at hk
    by_cases h : k < m
    · have hp := sweep_pair a (List.range m) (addressPair e w addr)
        (List.nodup_range) sep apart O k (List.mem_range.mpr h)
      simp only [addressCompile,addressRun_append,logicalAddress,if_pos h,radixRow]
      change addressRun a ((List.range m).map (addressPair e w addr)) O
        (ev (logicalAddress e k)) = _
      rw [hp.1,Eexact k h,Oexact k h]
      rfl
    · have hj : k-m < m := by dsimp [m] at *; omega
      have hp := sweep_pair a (List.range m) (addressPair e w addr)
        (List.nodup_range) sep apart O (k-m) (List.mem_range.mpr hj)
      simp only [addressCompile,addressRun_append,logicalAddress,if_neg h,radixRow]
      change addressRun a ((List.range m).map (addressPair e w addr)) O
        (od (logicalAddress e (k-m))) = _
      rw [hp.2,Eexact _ hj,Oexact _ hj]
      rfl

theorem addressCompile_fourier (a w : ℂ) (e : ℕ) (v : ℕ → ℂ)
    (ht : HalfTurn e w) (k : ℕ) (hk : k < 2^e) :
    addressRun a (addressCompile e w id) v (logicalAddress e k) =
      fourierRow (2^e) w (a^e) v k := by
  rw [addressCompile_exact a e w id (fun _ _ h => h) v k hk]
  exact radixRow_exact a e w v ht k hk

-- Inhabit the actual existing unitary gate record. The phase is a
-- parameter, not an exact finite-alphabet hardware synthesis claim.
def butterflyMatrix (a t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => if j = 0 then a else if i = 0 then a*t else -(a*t)

theorem butterflyMatrix_left (a t : ℂ) (ha : star a = a)
    (hs : a*a+a*a = 1) (ht : star t*t = 1) :
    (butterflyMatrix a t)ᴴ * butterflyMatrix a t = 1 := by
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [butterflyMatrix,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Fin.sum_univ_two,Matrix.one_apply,ha] using hs
  · simp [butterflyMatrix,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Fin.sum_univ_two,Matrix.one_apply,ha]
    <;> ring
  · simp [butterflyMatrix,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Fin.sum_univ_two,Matrix.one_apply,ha,star_mul']
    <;> ring
  · simp only [butterflyMatrix,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Fin.sum_univ_two,Matrix.one_apply]
    norm_num [ha,star_mul']
    calc
      star t * a * (a*t) + star t * a * (a*t) =
          (star t*t)*(a*a+a*a) := by ring
      _ = 1 := by rw [ht,hs,one_mul]

theorem butterflyMatrix_right (a t : ℂ) (ha : star a = a)
    (hs : a*a+a*a = 1) (ht : star t*t = 1) :
    butterflyMatrix a t * (butterflyMatrix a t)ᴴ = 1 := by
  have hprod : a*t*(star t*a) = a*a := by
    calc
      a*t*(star t*a) = a*a*(star t*t) := by ring
      _ = a*a := by rw [ht,mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [butterflyMatrix,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Fin.sum_univ_two,Matrix.one_apply,ha,star_mul',hprod,hs] <;>
    first | ring | linear_combination hs + a*a*ht |
      linear_combination a*a*ht | linear_combination -(a*a)*ht

def butterflyGate {Q : ℕ} (i j : Fin Q) (apart : i ≠ j)
    (a t : ℂ) (ha : star a = a) (hs : a*a+a*a = 1)
    (ht : star t*t = 1) : Gate Q :=
  ⟨i,j,apart,butterflyMatrix a t,
    butterflyMatrix_left a t ha hs ht,
    butterflyMatrix_right a t ha hs ht⟩

theorem butterflyGate_action {Q W : ℕ} (i j : Fin Q) (apart : i ≠ j)
    (a t : ℂ) (ha : star a = a) (hs : a*a+a*a = 1)
    (ht : star t*t = 1) (T : Table Q W) (x : Fin Q) (k : Fin W) :
    act (butterflyGate i j apart a t ha hs ht) T x k =
      if x = i then a*(T i k+t*T j k)
      else if x = j then a*(T i k-t*T j k) else T x k := by
  by_cases hi : x = i
  · subst x
    simp [act,butterflyGate,outputPair,pairInput,butterflyMatrix,
      Matrix.mulVec,dotProduct,Fin.sum_univ_two,apart] <;> ring
  · by_cases hj : x = j
    · subst x
      simp [act,butterflyGate,outputPair,pairInput,butterflyMatrix,
        Matrix.mulVec,dotProduct,Fin.sum_univ_two,Ne.symm apart] <;> ring
    · simp [act,butterflyGate,hi,hj]

theorem unitPhase_pow (w : ℂ) (h : star w*w = 1) (k : ℕ) :
    star (w^k)*w^k = 1 := by
  rw [star_pow,← mul_pow,h,one_pow]

theorem addressCompile_unitPhase (e : ℕ) (w : ℂ) (addr : ℕ → ℕ)
    (h : star w*w = 1) (g : AddressedButterfly)
    (hg : g ∈ addressCompile e w addr) : star g.twiddle*g.twiddle = 1 := by
  induction e generalizing w addr with
  | zero => simp [addressCompile] at hg
  | succ e ih =>
    simp only [addressCompile,List.mem_append] at hg
    rcases hg with (he | ho) | hc
    · exact ih _ _ (unitPhase_pow w h 2) he
    · exact ih _ _ (unitPhase_pow w h 2) ho
    · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hc
      exact unitPhase_pow w h k

theorem addressCompile_apart (e : ℕ) (w : ℂ) (addr : ℕ → ℕ)
    (inj : Function.Injective addr) (g : AddressedButterfly)
    (hg : g ∈ addressCompile e w addr) : g.left ≠ g.right := by
  induction e generalizing w addr with
  | zero => simp [addressCompile] at hg
  | succ e ih =>
    simp only [addressCompile,List.mem_append] at hg
    rcases hg with (he | ho) | hc
    · exact ih _ _ (fun i j eq => by have h := inj eq; omega) he
    · exact ih _ _ (fun i j eq => by have h := inj eq; omega) ho
    · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hc
      intro eq
      have h := inj eq
      change 2*logicalAddress e k = 2*logicalAddress e k+1 at h
      omega

-- Generic finite embedding of a checked addressed trace into the
-- existing Gate library, preserving instruction order and count.
def finiteAddressGate {Q : ℕ} (a : ℂ) (ha : star a = a)
    (hs : a*a+a*a = 1) (g : AddressedButterfly)
    (hl : g.left < Q) (hr : g.right < Q) (hd : g.left ≠ g.right)
    (ht : star g.twiddle*g.twiddle = 1) : Gate Q :=
  butterflyGate ⟨g.left,hl⟩ ⟨g.right,hr⟩
    (fun eq => hd (congrArg Fin.val eq)) a g.twiddle ha hs ht

def finiteAddressTrace {Q : ℕ} (a : ℂ) (ha : star a = a)
    (hs : a*a+a*a = 1) (gs : List AddressedButterfly)
    (valid : ∀ g ∈ gs, g.left < Q ∧ g.right < Q ∧
      g.left ≠ g.right ∧ star g.twiddle*g.twiddle = 1) : List (Gate Q) :=
  match gs with
  | [] => []
  | g::rest =>
    let h := valid g (by simp)
    finiteAddressGate a ha hs g h.1 h.2.1 h.2.2.1 h.2.2.2 ::
      finiteAddressTrace a ha hs rest (fun t ht => valid t (by simp [ht]))

theorem finiteAddressTrace_count {Q : ℕ} (a : ℂ) (ha : star a = a)
    (hs : a*a+a*a = 1) (gs : List AddressedButterfly)
    (valid : ∀ g ∈ gs, g.left < Q ∧ g.right < Q ∧
      g.left ≠ g.right ∧ star g.twiddle*g.twiddle = 1) :
    (finiteAddressTrace a ha hs gs valid).length = gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [finiteAddressTrace,ih]

-- A frame-valid finite embedding need not know anything about
-- Fourier arithmetic. The scalar interpreter commutes with each
-- actual unitary Gate on every column, hence with the whole list.
theorem addressGate_read {Q W : ℕ} (a : ℂ) (ha : star a = a)
    (hs : a*a+a*a = 1) (g : AddressedButterfly)
    (hl : g.left < Q) (hr : g.right < Q) (hd : g.left ≠ g.right)
    (ht : star g.twiddle*g.twiddle = 1) (T : Table Q W) (v : ℕ → ℂ)
    (k : Fin W) (read : ∀ i : Fin Q, T i k = v i.val) (x : Fin Q) :
    act (finiteAddressGate a ha hs g hl hr hd ht) T x k =
      addressAct a g v x.val := by
  unfold finiteAddressGate
  rw [butterflyGate_action]
  by_cases h : x.val = g.left
  · have hx : x = (⟨g.left,hl⟩ : Fin Q) := Fin.ext h
    simp [hx,addressAct,read]
  · have hx : x ≠ (⟨g.left,hl⟩ : Fin Q) :=
      fun eq => h (congrArg Fin.val eq)
    by_cases h' : x.val = g.right
    · have hy : x = (⟨g.right,hr⟩ : Fin Q) := Fin.ext h'
      simp [hx,hy,addressAct,read,Ne.symm hd]
    · have hy : x ≠ (⟨g.right,hr⟩ : Fin Q) :=
        fun eq => h' (congrArg Fin.val eq)
      simp [hx,hy,addressAct,h,h',read]

theorem finiteAddressTrace_read {Q W : ℕ} (a : ℂ) (ha : star a = a)
    (hs : a*a+a*a = 1) (gs : List AddressedButterfly)
    (valid : ∀ g ∈ gs, g.left < Q ∧ g.right < Q ∧
      g.left ≠ g.right ∧ star g.twiddle*g.twiddle = 1)
    (T : Table Q W) (v : ℕ → ℂ) (k : Fin W)
    (read : ∀ i : Fin Q, T i k = v i.val) (x : Fin Q) :
    run (finiteAddressTrace a ha hs gs valid) T x k =
      addressRun a gs v x.val := by
  induction gs generalizing T v with
  | nil => exact read x
  | cons g gs ih =>
    let h := valid g (by simp)
    change run (finiteAddressTrace a ha hs gs (fun t ht => valid t (by simp [ht])))
      (act (finiteAddressGate a ha hs g h.1 h.2.1 h.2.2.1 h.2.2.2) T) x k =
        addressRun a gs (addressAct a g v) x.val
    apply ih
    intro i
    exact addressGate_read a ha hs g h.1 h.2.1 h.2.2.1 h.2.2.2 T v k read i

theorem binaryTrace_valid (e : ℕ) (w : ℂ) (hw : star w*w = 1)
    (g : AddressedButterfly) (hg : g ∈ addressCompile e w id) :
    g.left < 2^e ∧ g.right < 2^e ∧ g.left ≠ g.right ∧
      star g.twiddle*g.twiddle = 1 := by
  obtain ⟨⟨i,hi,ei⟩,⟨j,hj,ej⟩⟩ := addressCompile_support e w id g hg
  exact ⟨ei.symm ▸ hi,ej.symm ▸ hj,
    addressCompile_apart e w id (fun _ _ h => h) g hg,
    addressCompile_unitPhase e w id hw g hg⟩

def binaryGateTrace (a w : ℂ) (e : ℕ) (ha : star a = a)
    (hs : a*a+a*a = 1) (hw : star w*w = 1) : List (Gate (2^e)) :=
  finiteAddressTrace a ha hs (addressCompile e w id) (binaryTrace_valid e w hw)

theorem binaryGateTrace_count (a w : ℂ) (e : ℕ) (ha : star a = a)
    (hs : a*a+a*a = 1) (hw : star w*w = 1) :
    (binaryGateTrace a w e ha hs hw).length = butterflyCount e := by
  rw [binaryGateTrace,finiteAddressTrace_count,addressCompile_count]

theorem binaryGateTrace_fourier (a w : ℂ) (e : ℕ) (ha : star a = a)
    (hs : a*a+a*a = 1) (hw : star w*w = 1) (ht : HalfTurn e w)
    (T : Table (2^e) W) (k : Fin (2^e)) (j : Fin W) :
    run (binaryGateTrace a w e ha hs hw) T
      ⟨logicalAddress e k.val,logicalAddress_bound e k.val k.isLt⟩ j =
        literalTable a w e T k j := by
  let v : ℕ → ℂ := fun i => if hi : i < 2^e then T ⟨i,hi⟩ j else 0
  have hv : ∀ i : Fin (2^e), T i j = v i.val := by
    intro i
    simp [v,i.isLt]
  rw [binaryGateTrace,finiteAddressTrace_read a ha hs _ _ T v j hv]
  exact addressCompile_fourier a w e v ht k.val k.isLt

#print axioms finiteAddressTrace_read
#print axioms binaryGateTrace_fourier

#print axioms butterflyMatrix_left
#print axioms butterflyMatrix_right
#print axioms butterflyGate_action
#print axioms addressCompile_unitPhase
#print axioms finiteAddressTrace_count

#print axioms addressCompile_count
#print axioms addressCompile_frame
#print axioms addressCompile_fourier

#print axioms radixRow_exact
#print axioms radixTable_exact
#print axioms butterflyCount_double
#print axioms radixCoreAdds_exact
#print axioms radixCoreMuls_exact

#print axioms sum_even_odd
#print axioms fourier_butterfly_low
#print axioms fourier_butterfly_high

#print axioms cannot_create_target_column
#print axioms jointReverse
#print axioms jointClassical_exact

end
end DASHI.ShorTwoLevelResourceExact
