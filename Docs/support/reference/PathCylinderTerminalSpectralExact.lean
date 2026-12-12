import PathCylinderShellGramExact
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! The literal path-product spectral terminal evaluator. Reuse the
Cut63 three-point path eigenrows, not the periodic C3 Fourier operator.
Standard tensor-product diagonalization and Parseval are prior art.
No arbitrary coherent circuit, cryptographic or physical speedup claim. -/
namespace DASHI.PathCylinderTerminalSpectralExact
open Matrix
open DASHI.PathCylinderShellGramExact
open scoped BigOperators Kronecker

def Site : ℕ → Type
  | 0 => Fin 1
  | d+1 => Site d × Fin 3

instance siteFintype (d : ℕ) : Fintype (Site d) := by
  induction d with
  | zero => change Fintype (Fin 1); infer_instance
  | succ d ih =>
    change Fintype (Site d × Fin 3)
    letI := ih
    infer_instance

instance siteDecidableEq (d : ℕ) : DecidableEq (Site d) := by
  induction d with
  | zero => change DecidableEq (Fin 1); infer_instance
  | succ d ih =>
    change DecidableEq (Site d × Fin 3)
    letI := ih
    infer_instance

def lap : (d : ℕ) → Matrix (Site d) (Site d) ℚ
  | 0 => 0
  | d+1 => lap d ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℚ) +
      (1 : Matrix (Site d) (Site d) ℚ) ⊗ₖ pathL

def basis : (d : ℕ) → Matrix (Site d) (Site d) ℚ
  | 0 => 1
  | d+1 => basis d ⊗ₖ pathV

def eig : (d : ℕ) → Site d → ℚ
  | 0 => fun _ => 0
  | d+1 => fun p => eig d p.1 + pathEigenvalue p.2

def weight : (d : ℕ) → Site d → ℚ
  | 0 => fun _ => 1
  | d+1 => fun p => weight d p.1 * (1 / pathNorm p.2)

section Product
variable {B E : Type*} [Fintype B] [Fintype E]
variable [DecidableEq B] [DecidableEq E]

theorem diagonal_sum_product (a : B → ℚ) (b : E → ℚ) :
    diagonal a ⊗ₖ (1 : Matrix E E ℚ) +
      (1 : Matrix B B ℚ) ⊗ₖ diagonal b =
      diagonal (fun p : B × E => a p.1 + b p.2) := by
  ext i j
  rcases i with ⟨i,k⟩
  rcases j with ⟨j,l⟩
  by_cases h : i = j <;> by_cases h' : k = l <;>
    simp [Matrix.diagonal, Matrix.one_apply, h, h', Prod.mk.injEq]

theorem product_eigen (V L : Matrix B B ℚ) (W M : Matrix E E ℚ)
    (a : B → ℚ) (b : E → ℚ)
    (hV : V * L = diagonal a * V)
    (hW : W * M = diagonal b * W) :
    (V ⊗ₖ W) * (L ⊗ₖ (1 : Matrix E E ℚ) +
      (1 : Matrix B B ℚ) ⊗ₖ M) =
      diagonal (fun p : B × E => a p.1+b p.2) * (V ⊗ₖ W) := by
  rw [← diagonal_sum_product]
  simp only [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul, hV, hW]

end Product

theorem tensor_eigen : ∀ d, basis d * lap d = diagonal (eig d) * basis d
  | 0 => by simp [basis,lap,eig]
  | d+1 => product_eigen _ _ _ _ _ _ (tensor_eigen d) path_eigenrows

theorem axis_parseval :
    pathV.transpose * diagonal (fun i => 1/pathNorm i) * pathV = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pathV,pathNorm,Matrix.mul_apply,Fin.sum_univ_three,
      Matrix.diagonal,Matrix.one_apply]

theorem tensor_parseval : ∀ d,
    (basis d).transpose * diagonal (weight d) * basis d = 1
  | 0 => by simp [basis,weight]
  | d+1 => by
    change (basis d ⊗ₖ pathV).transpose *
      diagonal (fun p : Site d × Fin 3 => weight d p.1 * (1/pathNorm p.2)) *
      (basis d ⊗ₖ pathV) = 1
    rw [← Matrix.diagonal_kronecker_diagonal,
      ← Matrix.kroneckerMap_transpose (· * ·),
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      tensor_parseval d, axis_parseval, Matrix.one_kronecker_one]

def invBasis (d : ℕ) : Matrix (Site d) (Site d) ℚ :=
  (basis d).transpose * diagonal (weight d)

theorem inv_left (d : ℕ) : invBasis d * basis d = 1 :=
  tensor_parseval d

section Power
variable {I : Type*} [Fintype I] [DecidableEq I]

def shift (L : Matrix I I ℚ) : Matrix I I ℚ :=
  diagonal (fun _ => 3) - L

def shiftedDiag (e : I → ℚ) : Matrix I I ℚ :=
  diagonal (fun i => 3-e i)

theorem constant_commute (V : Matrix I I ℚ) :
    V * diagonal (fun _ => (3:ℚ)) = diagonal (fun _ => (3:ℚ)) * V := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  ring

theorem shift_eigen (V L : Matrix I I ℚ) (e : I → ℚ)
    (h : V * L = diagonal e * V) :
    V * shift L = shiftedDiag e * V := by
  unfold shift shiftedDiag
  rw [Matrix.mul_sub, constant_commute, h, ← Matrix.sub_mul]
  congr 1
  ext i j
  by_cases he : i = j <;> simp [Matrix.diagonal,he]

theorem power_intertwine (V A D : Matrix I I ℚ)
    (h : V * A = D * V) (t : ℕ) :
    V * A^t = D^t * V := by
  induction t with
  | zero => simp
  | succ t ih =>
    calc
      V * A^(t+1) = (V * A^t) * A := by rw [pow_succ, Matrix.mul_assoc]
      _ = D^t * (V * A) := by rw [ih, Matrix.mul_assoc]
      _ = D^(t+1) * V := by rw [h, pow_succ, Matrix.mul_assoc]

theorem diagonal_power (e : I → ℚ) (t : ℕ) :
    diagonal e ^ t = diagonal (fun i => e i ^ t) := by
  induction t with
  | zero => simp [Matrix.diagonal_one]
  | succ t ih =>
    rw [pow_succ,ih,Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact (pow_succ (e i) t).symm

end Power

def jointLap (k r : ℕ) : Matrix (Site k × Site r) (Site k × Site r) ℚ :=
  lap k ⊗ₖ (1 : Matrix (Site r) (Site r) ℚ) +
    (1 : Matrix (Site k) (Site k) ℚ) ⊗ₖ lap r

def jointBasis (k r : ℕ) : Matrix (Site k × Site r) (Site k × Site r) ℚ :=
  basis k ⊗ₖ basis r

def jointEig (k r : ℕ) (p : Site k × Site r) : ℚ :=
  eig k p.1 + eig r p.2

theorem joint_eigen (k r : ℕ) :
    jointBasis k r * jointLap k r =
      diagonal (jointEig k r) * jointBasis k r :=
  product_eigen _ _ _ _ _ _ (tensor_eigen k) (tensor_eigen r)

def partialInverse (k r : ℕ) : Matrix (Site k × Site r) (Site k × Site r) ℚ :=
  invBasis k ⊗ₖ (1 : Matrix (Site r) (Site r) ℚ)

def tailBasis (k r : ℕ) : Matrix (Site k × Site r) (Site k × Site r) ℚ :=
  (1 : Matrix (Site k) (Site k) ℚ) ⊗ₖ basis r

theorem partial_cancel (k r : ℕ) :
    partialInverse k r * jointBasis k r = tailBasis k r := by
  unfold partialInverse jointBasis tailBasis
  rw [← Matrix.mul_kronecker_mul,inv_left,Matrix.one_mul]

-- Exact terminal power. The tail stays transformed and only base
-- coordinates are inverted; no Gram matrices and no intermediate
-- time states are necessary for this declared terminal consumer.
theorem partial_terminal (k r t : ℕ) :
    partialInverse k r *
      (diagonal (fun p => (3-jointEig k r p)^t) * jointBasis k r) =
      tailBasis k r * (shift (jointLap k r))^t := by
  rw [← diagonal_power]
  change partialInverse k r *
      ((shiftedDiag (jointEig k r))^t * jointBasis k r) = _
  rw [← power_intertwine _ _ _ (shift_eigen _ _ _ (joint_eigen k r)),
    ← Matrix.mul_assoc, partial_cancel]

section Marginal
variable {C : Type*} [Fintype C]

def fibreRow (k r : ℕ) (X : Matrix (Site k × Site r) C ℚ)
    (i : Site k) (c : C) : Matrix Unit (Site r) ℚ :=
  fun _ j => X (i,j) c

theorem fibre_transform (k r : ℕ) (X : Matrix (Site k × Site r) C ℚ)
    (i : Site k) (c : C) :
    fibreRow k r (tailBasis k r * X) i c =
      fibreRow k r X i c * (basis r).transpose := by
  ext u j
  simp [fibreRow,tailBasis,Matrix.mul_apply,Fintype.sum_prod_type,
    Matrix.one_apply,Matrix.transpose_apply,mul_comm]

theorem tail_gram (k r : ℕ) (X : Matrix (Site k × Site r) C ℚ)
    (i : Site k) (c : C) :
    weightedGram (fibreRow k r (tailBasis k r * X) i c) (weight r) =
      fibreRow k r X i c * (fibreRow k r X i c).transpose := by
  rw [fibre_transform]
  calc
    weightedGram (fibreRow k r X i c * (basis r).transpose) (weight r) =
        fibreRow k r X i c *
          ((basis r).transpose * diagonal (weight r) * basis r) *
          (fibreRow k r X i c).transpose := by
      simp only [weightedGram,Matrix.transpose_mul,Matrix.transpose_transpose,
        Matrix.mul_assoc]
    _ = _ := by rw [tensor_parseval,Matrix.mul_one]

theorem tail_mass (k r : ℕ) (X : Matrix (Site k × Site r) C ℚ)
    (i : Site k) (c : C) :
    (∑ j, weight r j * ((tailBasis k r * X) (i,j) c)^2) =
      ∑ j, (X (i,j) c)^2 := by
  have h := congrArg (fun M : Matrix Unit Unit ℚ => M () ())
    (tail_gram k r X i c)
  rw [gram_diag] at h
  simpa [fibreRow,Matrix.mul_apply,Matrix.transpose_apply,pow_two] using h

-- C may contain the real/imaginary channels; summing over C preserves
-- the complete declared base marginal, not the fine joint distribution.
theorem terminal_marginal (k r t : ℕ) (X : Matrix (Site k × Site r) C ℚ)
    (i : Site k) :
    let Y := (partialInverse k r *
      (diagonal (fun p => (3-jointEig k r p)^t) * jointBasis k r)) * X
    (∑ c, ∑ j, weight r j * (Y (i,j) c)^2) =
      ∑ c, ∑ j, ((shift (jointLap k r))^t * X) (i,j) c ^ 2 := by
  dsimp
  rw [partial_terminal,Matrix.mul_assoc]
  apply Finset.sum_congr rfl
  intro c _
  exact tail_mass k r _ i c

end Marginal

#print axioms tensor_eigen
#print axioms tensor_parseval
#print axioms partial_terminal
#print axioms terminal_marginal
end DASHI.PathCylinderTerminalSpectralExact
