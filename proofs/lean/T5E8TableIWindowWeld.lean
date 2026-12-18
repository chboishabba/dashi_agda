import T5E8LiteralWindow
import Mathlib

/-!
Johl Brown / DASHI: literal Table-I coordinate and lattice weld.
The integer chart and its scaled inverse are from the original
T5E8ElserSloaneSourceChartExact, NOT independent root matching.
Elser/Sloane, E8 lattice and classical projection geometry retain credit.
Source-written; exact-head Lean acceptance outstanding.
-/
namespace DASHI.T5E8TableIWindowWeld
open DASHI.T5E8VoronoiRootCompleteness
open DASHI.T5E8LiteralWindow
open scoped BigOperators
noncomputable section

def chart (x : Z8) : Z8 :=
  ![(-1) * x 0 + (-1) * x 2 + (1) * x 3 + (1) * x 4,
    (1) * x 0 + (-2) * x 1 + (1) * x 2 + (-1) * x 3 + (1) * x 4,
    (-1) * x 0 + (2) * x 1 + (-1) * x 2 + (-1) * x 3 + (1) * x 4,
    (-1) * x 0 + (1) * x 2 + (-1) * x 3 + (1) * x 4 + (-2) * x 6,
    (1) * x 0 + (-1) * x 2 + (-1) * x 3 + (1) * x 4 + (2) * x 7,
    (-1) * x 0 + (1) * x 2 + (-1) * x 3 + (-1) * x 4 + (2) * x 5,
    (-1) * x 0 + (-1) * x 2 + (1) * x 3 + (-1) * x 4 + (2) * x 7,
    (-1) * x 0 + (1) * x 2 + (-1) * x 3 + (1) * x 4 + (-2) * x 5 + (2) * x 6]

def back4 (x : Z8) : Z8 :=
  ![(-2) * x 1 + (-2) * x 2 + (2) * x 4 + (-2) * x 6,
    (1) * x 0 + (-5) * x 1 + (-3) * x 2 + (1) * x 3 + (3) * x 4 + (1) * x 5 + (-3) * x 6 + (1) * x 7,
    (2) * x 0 + (-6) * x 1 + (-6) * x 2 + (2) * x 3 + (4) * x 4 + (2) * x 5 + (-4) * x 6 + (2) * x 7,
    (3) * x 0 + (-5) * x 1 + (-5) * x 2 + (1) * x 3 + (3) * x 4 + (1) * x 5 + (-3) * x 6 + (1) * x 7,
    (3) * x 0 + (-3) * x 1 + (-3) * x 2 + (1) * x 3 + (3) * x 4 + (1) * x 5 + (-3) * x 6 + (1) * x 7,
    (2) * x 0 + (-2) * x 1 + (-2) * x 2 + (2) * x 4 + (2) * x 5 + (-2) * x 6,
    (1) * x 0 + (-1) * x 1 + (-1) * x 2 + (-1) * x 3 + (1) * x 4 + (1) * x 5 + (-1) * x 6 + (1) * x 7,
    (1) * x 0 + (-3) * x 1 + (-3) * x 2 + (1) * x 3 + (3) * x 4 + (1) * x 5 + (-1) * x 6 + (1) * x 7]

def golden (x : Z8) : Z8 :=
  ![(1) * x 0 + (1) * x 3 + (-1) * x 4,
    (1) * x 1 + (1) * x 3 + (-1) * x 5,
    (1) * x 2 + (1) * x 3 + (-1) * x 6,
    (1) * x 3 + (1) * x 7,
    (-1) * x 0 + (1) * x 3 + (1) * x 7,
    (-1) * x 1 + (1) * x 3 + (1) * x 7,
    (-1) * x 2 + (1) * x 3 + (1) * x 7,
    (1) * x 3]

def chartR (x : R8) : R8 :=
  ![(-1) * x 0 + (-1) * x 2 + (1) * x 3 + (1) * x 4,
    (1) * x 0 + (-2) * x 1 + (1) * x 2 + (-1) * x 3 + (1) * x 4,
    (-1) * x 0 + (2) * x 1 + (-1) * x 2 + (-1) * x 3 + (1) * x 4,
    (-1) * x 0 + (1) * x 2 + (-1) * x 3 + (1) * x 4 + (-2) * x 6,
    (1) * x 0 + (-1) * x 2 + (-1) * x 3 + (1) * x 4 + (2) * x 7,
    (-1) * x 0 + (1) * x 2 + (-1) * x 3 + (-1) * x 4 + (2) * x 5,
    (-1) * x 0 + (-1) * x 2 + (1) * x 3 + (-1) * x 4 + (2) * x 7,
    (-1) * x 0 + (1) * x 2 + (-1) * x 3 + (1) * x 4 + (-2) * x 5 + (2) * x 6]

def back4R (x : R8) : R8 :=
  ![(-2) * x 1 + (-2) * x 2 + (2) * x 4 + (-2) * x 6,
    (1) * x 0 + (-5) * x 1 + (-3) * x 2 + (1) * x 3 + (3) * x 4 + (1) * x 5 + (-3) * x 6 + (1) * x 7,
    (2) * x 0 + (-6) * x 1 + (-6) * x 2 + (2) * x 3 + (4) * x 4 + (2) * x 5 + (-4) * x 6 + (2) * x 7,
    (3) * x 0 + (-5) * x 1 + (-5) * x 2 + (1) * x 3 + (3) * x 4 + (1) * x 5 + (-3) * x 6 + (1) * x 7,
    (3) * x 0 + (-3) * x 1 + (-3) * x 2 + (1) * x 3 + (3) * x 4 + (1) * x 5 + (-3) * x 6 + (1) * x 7,
    (2) * x 0 + (-2) * x 1 + (-2) * x 2 + (2) * x 4 + (2) * x 5 + (-2) * x 6,
    (1) * x 0 + (-1) * x 1 + (-1) * x 2 + (-1) * x 3 + (1) * x 4 + (1) * x 5 + (-1) * x 6 + (1) * x 7,
    (1) * x 0 + (-3) * x 1 + (-3) * x 2 + (1) * x 3 + (3) * x 4 + (1) * x 5 + (-1) * x 6 + (1) * x 7]

def goldenR (x : R8) : R8 :=
  ![(1) * x 0 + (1) * x 3 + (-1) * x 4,
    (1) * x 1 + (1) * x 3 + (-1) * x 5,
    (1) * x 2 + (1) * x 3 + (-1) * x 6,
    (1) * x 3 + (1) * x 7,
    (-1) * x 0 + (1) * x 3 + (1) * x 7,
    (-1) * x 1 + (1) * x 3 + (1) * x 7,
    (-1) * x 2 + (1) * x 3 + (1) * x 7,
    (1) * x 3]

def gramR (x : R8) : R8 :=
  ![(2) * x 0 + (-1) * x 1,
    (-1) * x 0 + (2) * x 1 + (-1) * x 2,
    (-1) * x 1 + (2) * x 2 + (-1) * x 3 + (-1) * x 7,
    (-1) * x 2 + (2) * x 3 + (-1) * x 4,
    (-1) * x 3 + (2) * x 4 + (-1) * x 5,
    (-1) * x 4 + (2) * x 5 + (-1) * x 6,
    (-1) * x 5 + (2) * x 6,
    (-1) * x 2 + (2) * x 7]


theorem back_chart (x : Z8) : back4 (chart x) = (4 : ℤ) • x := by
  funext i
  fin_cases i <;> simp [back4,chart] <;> ring

theorem chart_back (x : Z8) : chart (back4 x) = (4 : ℤ) • x := by
  funext i
  fin_cases i <;> simp [back4,chart] <;> ring

theorem chart_lattice (x : Z8) : Lattice (chart x) := by
  constructor
  · intro i
    fin_cases i <;> simp [chart] <;> omega
  · simp [chart,Fin.sum_univ_succ]
    omega

/-- Actual integral reverse witness from the D8 parity and sum congruence. -/
theorem back_divisible (x : Z8) (h : Lattice x) (i : Fin 8) :
    4 ∣ back4 x i := by
  have h0 := h.1 0
  have h1 := h.1 1
  have h2 := h.1 2
  have h3 := h.1 3
  have h4 := h.1 4
  have h5 := h.1 5
  have h6 := h.1 6
  have h7 := h.1 7
  have hs := h.2
  simp [Fin.sum_univ_succ] at hs
  fin_cases i <;> simp [back4] <;> omega

def unchart (x : Z8) : Z8 := fun i => back4 x i / 4

theorem back_unchart (x : Z8) (hx : Lattice x) :
    back4 x = (4 : ℤ) • unchart x := by
  funext i
  have h := back_divisible x hx i
  simp [unchart]
  omega

theorem chart_smul (a : ℤ) (x : Z8) : chart (a • x) = a • chart x := by
  funext i
  fin_cases i <;> simp [chart] <;> ring

theorem chart_unchart (x : Z8) (hx : Lattice x) : chart (unchart x) = x := by
  have h := chart_back x
  rw [back_unchart x hx, chart_smul] at h
  funext i
  have e := congrFun h i
  simp at e
  omega

theorem unchart_chart (x : Z8) : unchart (chart x) = x := by
  funext i
  have e := congrFun (back_chart x) i
  simp at e
  simp [unchart,e]

theorem chart_image (x : Z8) : Lattice x ↔ ∃ y : Z8, chart y = x := by
  constructor
  · intro h
    exact ⟨unchart x,chart_unchart x h⟩
  · rintro ⟨y,rfl⟩
    exact chart_lattice y

theorem chart_real (x : Z8) : chartR (real x) = real (chart x) := by
  funext i
  fin_cases i <;> simp [chartR,chart,real] <;> push_cast <;> ring

theorem chart_metric (x y : R8) : dot (chartR x) (chartR y) = 4*dot x (gramR y) := by
  simp [dot,Fin.sum_univ_succ,chartR,gramR]
  ring

theorem chart_inflation (x : R8) : chartR (goldenR x) = inflate (chartR x) := by
  funext i
  fin_cases i <;> simp [chartR,goldenR,inflate,K] <;> ring

theorem golden_real (x : Z8) : goldenR (real x) = real (golden x) := by
  funext i
  fin_cases i <;> simp [goldenR,golden,real] <;> push_cast <;> ring

def Accepted (x : Z8) : Prop := Window (internal (real (chart x)))

-- Acceptance on original integral coordinates, with the literal source
-- window, is preserved by the actual golden lattice automorphism.
theorem accepted_inflation (x : Z8) (hx : Accepted x) : Accepted (golden x) := by
  unfold Accepted at hx ⊢
  rw [← chart_real,← golden_real,chart_inflation,chart_real]
  exact window_inflation _ hx

-- Source lattice equality, rather than only root count, ensures the
-- original all-lattice Voronoi condition transports in both directions.
theorem original_voronoi (u : R8) :
    Voronoi u ↔ ∀ x : Z8, 2*dot u (real (chart x)) ≤ (normZ (chart x) : ℝ) := by
  constructor
  · intro h x
    exact h (chart x) (chart_lattice x)
  · intro h x hx
    obtain ⟨y,rfl⟩ := (chart_image x).mp hx
    exact h y

end
end DASHI.T5E8TableIWindowWeld
