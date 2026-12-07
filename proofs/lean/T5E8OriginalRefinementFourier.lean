import T5E8RectangularFourier
import Mathlib

/-!
Johl Brown / DASHI: literal original E8 simple-root coordinate reduction
to the existing four-pair scalar Fourier transform. Reuses the H/H^-1
and D from T5E8RamifiedHistoryExact, T5E8DirectionalLatticeExact and
the original rectangular witness. Classical Smith and Fourier arithmetic
retain attribution. No new angle, metric, or refinement.
Source-written, not Lean kernel accepted.
-/
namespace DASHI.T5E8OriginalRefinementFourier
noncomputable section
open DASHI.T5E8RectangularFourier

abbrev Lattice := Fin 8 → ℤ

def chart (x : Lattice) : PairLattice :=
  ![((1 : ℤ) * (x 0) + (-1 : ℤ) * (x 5), (1 : ℤ) * (x 0) + (-2 : ℤ) * (x 5) + (1 : ℤ) * (x 6)),
    ((1 : ℤ) * (x 1) + (-1 : ℤ) * (x 6) + (-1 : ℤ) * (x 7), (1 : ℤ) * (x 1) + (-2 : ℤ) * (x 6) + (-1 : ℤ) * (x 7)),
    ((1 : ℤ) * (x 2) + (-1 : ℤ) * (x 4) + (-1 : ℤ) * (x 7), (1 : ℤ) * (x 2) + (-2 : ℤ) * (x 4) + (1 : ℤ) * (x 5) + (-1 : ℤ) * (x 7)),
    ((1 : ℤ) * (x 3) + (-1 : ℤ) * (x 4) + (-1 : ℤ) * (x 6), (1 : ℤ) * (x 3) + (-2 : ℤ) * (x 4) + (-1 : ℤ) * (x 6) + (1 : ℤ) * (x 7))]

def unchart (p : PairLattice) : Lattice :=
  ![(2 : ℤ) * ((p 0).1) + (-1 : ℤ) * ((p 0).2) + (1 : ℤ) * ((p 1).1) + (-1 : ℤ) * ((p 1).2),
    (1 : ℤ) * ((p 0).1) + (-1 : ℤ) * ((p 0).2) + (3 : ℤ) * ((p 1).1) + (-2 : ℤ) * ((p 1).2) + (1 : ℤ) * ((p 2).1) + (-1 : ℤ) * ((p 2).2) + (-1 : ℤ) * ((p 3).1) + (1 : ℤ) * ((p 3).2),
    (2 : ℤ) * ((p 0).1) + (-2 : ℤ) * ((p 0).2) + (2 : ℤ) * ((p 1).1) + (-2 : ℤ) * ((p 1).2) + (3 : ℤ) * ((p 2).1) + (-2 : ℤ) * ((p 2).2) + (-1 : ℤ) * ((p 3).1) + (1 : ℤ) * ((p 3).2),
    (1 : ℤ) * ((p 0).1) + (-1 : ℤ) * ((p 0).2) + (2 : ℤ) * ((p 1).1) + (-2 : ℤ) * ((p 1).2) + (1 : ℤ) * ((p 2).1) + (-1 : ℤ) * ((p 2).2) + (1 : ℤ) * ((p 3).1),
    (1 : ℤ) * ((p 0).1) + (-1 : ℤ) * ((p 0).2) + (1 : ℤ) * ((p 1).1) + (-1 : ℤ) * ((p 1).2) + (1 : ℤ) * ((p 2).1) + (-1 : ℤ) * ((p 2).2),
    (1 : ℤ) * ((p 0).1) + (-1 : ℤ) * ((p 0).2) + (1 : ℤ) * ((p 1).1) + (-1 : ℤ) * ((p 1).2),
    (1 : ℤ) * ((p 1).1) + (-1 : ℤ) * ((p 1).2),
    (1 : ℤ) * ((p 0).1) + (-1 : ℤ) * ((p 0).2) + (1 : ℤ) * ((p 1).1) + (-1 : ℤ) * ((p 1).2) + (1 : ℤ) * ((p 2).1) + (-1 : ℤ) * ((p 2).2) + (-1 : ℤ) * ((p 3).1) + (1 : ℤ) * ((p 3).2)]

def refine (x : Lattice) : Lattice :=
  ![(2 : ℤ) * (x 0) + (1 : ℤ) * (x 1) + (-1 : ℤ) * (x 5) + (-1 : ℤ) * (x 7),
    (1 : ℤ) * (x 0) + (3 : ℤ) * (x 1) + (1 : ℤ) * (x 2) + (-1 : ℤ) * (x 3) + (-1 : ℤ) * (x 5) + (-1 : ℤ) * (x 6) + (-2 : ℤ) * (x 7),
    (2 : ℤ) * (x 0) + (2 : ℤ) * (x 1) + (3 : ℤ) * (x 2) + (-1 : ℤ) * (x 3) + (-1 : ℤ) * (x 4) + (-1 : ℤ) * (x 5) + (-1 : ℤ) * (x 6) + (-3 : ℤ) * (x 7),
    (1 : ℤ) * (x 0) + (2 : ℤ) * (x 1) + (1 : ℤ) * (x 2) + (1 : ℤ) * (x 3) + (-1 : ℤ) * (x 4) + (-1 : ℤ) * (x 5) + (-1 : ℤ) * (x 6) + (-2 : ℤ) * (x 7),
    (1 : ℤ) * (x 0) + (1 : ℤ) * (x 1) + (1 : ℤ) * (x 2) + (1 : ℤ) * (x 4) + (-1 : ℤ) * (x 5) + (-1 : ℤ) * (x 6) + (-2 : ℤ) * (x 7),
    (1 : ℤ) * (x 0) + (1 : ℤ) * (x 1) + (1 : ℤ) * (x 5) + (-1 : ℤ) * (x 6) + (-1 : ℤ) * (x 7),
    (1 : ℤ) * (x 1) + (1 : ℤ) * (x 6) + (-1 : ℤ) * (x 7),
    (1 : ℤ) * (x 0) + (1 : ℤ) * (x 1) + (1 : ℤ) * (x 2) + (-1 : ℤ) * (x 3) + (-1 : ℤ) * (x 5)]

def step (p : ℤ × ℤ) : ℤ × ℤ := (p.2, 3*(p.2-p.1))

theorem chart_left (x : Lattice) : unchart (chart x) = x := by
  funext i
  fin_cases i <;> simp [unchart, chart] <;> ring

theorem chart_right (p : PairLattice) : chart (unchart p) = p := by
  funext i
  fin_cases i <;> apply Prod.ext <;> simp [unchart, chart] <;> ring

theorem chart_injective : Function.Injective chart :=
  Function.LeftInverse.injective chart_left

theorem chart_add (x y : Lattice) : chart (x+y) = chart x + chart y := by
  funext i
  fin_cases i <;> apply Prod.ext <;> simp [chart] <;> ring

theorem chart_step (x : Lattice) : chart (refine x) = fun i => step (chart x i) := by
  funext i
  fin_cases i <;> apply Prod.ext <;> simp [chart, refine, step] <;> ring

def evenRefine : ℕ → Lattice → Lattice
  | 0, x => x
  | j+1, x => refine (refine (evenRefine j x))

def depthRefine (j : ℕ) (odd : Bool) (x : Lattice) : Lattice :=
  if odd then refine (evenRefine j x) else evenRefine j x

def evenStep : ℕ → ℤ × ℤ → ℤ × ℤ
  | 0, p => p
  | j+1, p => step (step (evenStep j p))

def depthStep (j : ℕ) (odd : Bool) (p : ℤ × ℤ) : ℤ × ℤ :=
  if odd then step (evenStep j p) else evenStep j p

theorem even_chart (j : ℕ) (x : Lattice) :
    chart (evenRefine j x) = fun i => evenStep j (chart x i) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [evenRefine, chart_step, chart_step, ih]
    rfl

theorem depth_chart (j : ℕ) (odd : Bool) (x : Lattice) :
    chart (depthRefine j odd x) = fun i => depthStep j odd (chart x i) := by
  cases odd <;> simp [depthRefine, depthStep, even_chart, chart_step]

def w (p : ℤ × ℤ) : ℤ × ℤ := (p.2-p.1, 2*p.2-3*p.1)
def wi (p : ℤ × ℤ) : ℤ × ℤ := (2*p.1-p.2, 3*p.1-p.2)
def u (p : ℤ × ℤ) : ℤ × ℤ := (p.2, p.2-p.1)
def ui (p : ℤ × ℤ) : ℤ × ℤ := (p.1-p.2, p.1)

theorem w_wi (p : ℤ × ℤ) : w (wi p) = p := by
  apply Prod.ext <;> simp [w, wi] <;> ring

theorem u_ui (p : ℤ × ℤ) : u (ui p) = p := by
  apply Prod.ext <;> simp [u, ui] <;> ring

def wPow : ℕ → ℤ × ℤ → ℤ × ℤ
  | 0, p => p
  | j+1, p => w (wPow j p)

def wiPow : ℕ → ℤ × ℤ → ℤ × ℤ
  | 0, p => p
  | j+1, p => wiPow j (wi p)

theorem wPow_inverse (j : ℕ) (p : ℤ × ℤ) : wPow j (wiPow j p) = p := by
  induction j generalizing p with
  | zero => rfl
  | succ j ih =>
    simp only [wPow, wiPow, ih, w_wi]

def rectangle (j : ℕ) (odd : Bool) (p : ℤ × ℤ) : ℤ × ℤ :=
  ((periodX j : ℤ)*p.1, (periodY j odd : ℤ)*p.2)

def unitForward (j : ℕ) (odd : Bool) (p : ℤ × ℤ) : ℤ × ℤ :=
  if odd then u (wPow j p) else wPow j p

def unitBackward (j : ℕ) (odd : Bool) (p : ℤ × ℤ) : ℤ × ℤ :=
  if odd then wiPow j (ui p) else wiPow j p

theorem even_step_formula (j : ℕ) (p : ℤ × ℤ) :
    evenStep j p = rectangle j false (wPow j p) := by
  induction j with
  | zero =>
    apply Prod.ext <;> simp [evenStep, rectangle, periodX, periodY, wPow]
  | succ j ih =>
    rw [evenStep, ih]
    apply Prod.ext <;> simp [rectangle, periodX, periodY, wPow, step, w, pow_succ] <;> ring

theorem depth_step_formula (j : ℕ) (odd : Bool) (p : ℤ × ℤ) :
    depthStep j odd p = rectangle j odd (unitForward j odd p) := by
  cases odd
  · exact even_step_formula j p
  · simp only [depthStep, Bool.true_eq, if_true, unitForward]
    rw [even_step_formula]
    apply Prod.ext <;> simp [rectangle, periodX, periodY, u, step, pow_succ] <;> ring

theorem depth_preimage (j : ℕ) (odd : Bool) (p : ℤ × ℤ) :
    depthStep j odd (unitBackward j odd p) = rectangle j odd p := by
  rw [depth_step_formula]
  cases odd <;> simp [unitForward, unitBackward, wPow_inverse, u_ui]

def quotient (j : ℕ) (odd : Bool) (x : Lattice) : Depth j odd :=
  reduce (chart x)

def quotientLift (j : ℕ) (odd : Bool) (q : Depth j odd) : Lattice :=
  unchart (lift q)

theorem quotient_lift (j : ℕ) (odd : Bool) (q : Depth j odd) :
    quotient j odd (quotientLift j odd q) = q := by
  unfold quotient quotientLift
  rw [chart_right, reduce_lift]

/-- Exact reverse original-ideal witness, not just a cardinality
comparison. All depths and integer lattice points. -/
theorem quotient_iff_refinement (j : ℕ) (odd : Bool) (x y : Lattice) :
    quotient j odd x = quotient j odd y ↔
      ∃ z : Lattice, y = x + depthRefine j odd z := by
  constructor
  · intro h
    have hd := (reduce_eq_iff (M := periodX j) (N := periodY j odd) (chart x) (chart y)).mp h
    choose a ha using fun i => (hd i).1
    choose b hb using fun i => (hd i).2
    let q : PairLattice := fun i => (a i, b i)
    let z := unchart (fun i => unitBackward j odd (q i))
    refine ⟨z, chart_injective ?_⟩
    rw [chart_add, depth_chart]
    have hz := chart_right (fun i => unitBackward j odd (q i))
    change chart y = chart x + (fun i => depthStep j odd (chart z i))
    have hz' : chart z = fun i => unitBackward j odd (q i) := hz
    rw [hz']
    funext i
    simp only [Pi.add_apply, depth_preimage]
    apply Prod.ext
    · have h := ha i
      change (chart y i).1 = (chart x i).1 + (periodX j : ℤ)*a i
      linarith
    · have h := hb i
      change (chart y i).2 = (chart x i).2 + (periodY j odd : ℤ)*b i
      linarith
  · rintro ⟨z, rfl⟩
    unfold quotient
    apply (reduce_eq_iff (M := periodX j) (N := periodY j odd) _ _).mpr
    intro i
    rw [chart_add, depth_chart]
    simp only [Pi.add_apply, depth_step_formula]
    constructor
    · refine ⟨(unitForward j odd (chart z i)).1, ?_⟩
      simp [rectangle]
    · refine ⟨(unitForward j odd (chart z i)).2, ?_⟩
      simp [rectangle]

/-- The complete family of actual scalar characters has EXACTLY the
original refinement ideal as its joint collision relation. -/
theorem original_consumer_complete (j : ℕ) (odd : Bool) (x y : Lattice) :
    (∀ k : Depth j odd, phase k (quotient j odd x) = phase k (quotient j odd y)) ↔
      ∃ z : Lattice, y = x + depthRefine j odd z := by
  exact (quotient_detected (M := periodX j) (N := periodY j odd) (chart x) (chart y)).trans
    (quotient_iff_refinement j odd x y)

-- The same complete transform and inverse on every original level.
def originalDFT (j : ℕ) (odd : Bool) :
    (Depth j odd → ℂ) ≃ (Depth j odd → ℂ) := fourierEquiv

end
end DASHI.T5E8OriginalRefinementFourier
