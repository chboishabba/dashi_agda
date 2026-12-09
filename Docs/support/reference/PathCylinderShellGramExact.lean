import Mathlib

/-! Application of the existing 369 path-cylinder model to a quadratic
marginal consumer. Standard spectral decomposition and Gram congruence
are prior art. No assertion about arbitrary quantum circuits, a full
joint law, or the original cryptographic endpoints.
-/
namespace DASHI.PathCylinderShellGramExact
open Matrix
open scoped BigOperators

-- Literal one-axis balanced path, not a periodic Fourier operator.
def pathL : Matrix (Fin 3) (Fin 3) ℚ :=
  !![1,-1,0; -1,2,-1; 0,-1,1]
def pathV : Matrix (Fin 3) (Fin 3) ℚ :=
  !![1,1,1; 1,0,-1; 1,-2,1]
def pathNorm : Fin 3 → ℚ := ![3,2,6]
def pathEigenvalue : Fin 3 → ℚ := ![0,1,3]

theorem path_orthogonal :
    pathV * pathV.transpose = diagonal pathNorm := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pathV,pathNorm,Matrix.mul_apply,Fin.sum_univ_three,Matrix.diagonal]

theorem path_eigenrows :
    pathV * pathL = diagonal pathEigenvalue * pathV := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pathV,pathL,pathEigenvalue,Matrix.mul_apply,Fin.sum_univ_three,Matrix.diagonal]

section Gram
variable {B E : Type*} [Fintype B] [Fintype E] [DecidableEq E]

-- Real and imaginary parts are separate real columns. This suffices
-- for real evolution and squared-magnitude marginals, not a general
-- complex evolution or a global joint measurement.
def weightedGram (X : Matrix B E ℚ) (w : E → ℚ) : Matrix B B ℚ :=
  X * diagonal w * X.transpose

theorem gram_step (A : Matrix B B ℚ) (X : Matrix B E ℚ) (w : E → ℚ) :
    weightedGram (A * X) w =
      A * weightedGram X w * A.transpose := by
  simp only [weightedGram,Matrix.transpose_mul,Matrix.mul_assoc]

theorem gram_diag (X : Matrix B E ℚ) (w : E → ℚ) (i : B) :
    weightedGram X w i i = ∑ j, w j * (X i j)^2 := by
  unfold weightedGram
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_diagonal]
  simp only [Matrix.transpose_apply]
  ring

-- Actual two representation choices, each with its own transition.
inductive ShellState (B E : Type*) where
  | factor : Matrix B E ℚ → ShellState B E
  | aggregate : Matrix B B ℚ → ShellState B E

def decodeGram (w : E → ℚ) : ShellState B E → Matrix B B ℚ
  | .factor X => weightedGram X w
  | .aggregate G => G

def advance (A : Matrix B B ℚ) : ShellState B E → ShellState B E
  | .factor X => .factor (A * X)
  | .aggregate G => .aggregate (A * G * A.transpose)

theorem advance_exact (A : Matrix B B ℚ) (w : E → ℚ) (s : ShellState B E) :
    decodeGram w (advance A s) = A * decodeGram w s * A.transpose := by
  cases s with
  | factor X => exact gram_step A X w
  | aggregate G => rfl

def chooseShell (useGram : Bool) (X : Matrix B E ℚ) (w : E → ℚ) :
    ShellState B E :=
  if useGram then .aggregate (weightedGram X w) else .factor X

theorem choose_exact (useGram : Bool) (X : Matrix B E ℚ) (w : E → ℚ) :
    decodeGram w (chooseShell useGram X w) = weightedGram X w := by
  cases useGram <;> rfl

def run (ops : List (Matrix B B ℚ)) (s : ShellState B E) : ShellState B E :=
  match ops with
  | [] => s
  | A :: rest => run rest (advance A s)

def fineRun (ops : List (Matrix B B ℚ)) (X : Matrix B E ℚ) : Matrix B E ℚ :=
  match ops with
  | [] => X
  | A :: rest => fineRun rest (A * X)

theorem run_exact (ops : List (Matrix B B ℚ)) (s : ShellState B E)
    (X : Matrix B E ℚ) (w : E → ℚ)
    (h : decodeGram w s = weightedGram X w) :
    decodeGram w (run ops s) = weightedGram (fineRun ops X) w := by
  induction ops generalizing s X with
  | nil => exact h
  | cons A ops ih =>
    apply ih (advance A s) (A * X)
    rw [advance_exact, h, gram_step]

-- The shell-specific operator is A_s = A - lambda_s I in the
-- path-product application. Here ops may already contain that shift.
-- Shell decomposition and actual tensor acquisition are separately
-- checked in the public reference script, not proved by this lemma.
theorem hybrid_marginal_exact (ops : List (Matrix B B ℚ)) (X : Matrix B E ℚ)
    (w : E → ℚ) (useGram : Bool) (i : B) :
    decodeGram w (run ops (chooseShell useGram X w)) i i =
      ∑ j, w j * (fineRun ops X i j)^2 := by
  rw [run_exact ops _ X w (choose_exact useGram X w),gram_diag]

end Gram

#print axioms path_orthogonal
#print axioms path_eigenrows
#print axioms gram_step
#print axioms hybrid_marginal_exact
end DASHI.PathCylinderShellGramExact
