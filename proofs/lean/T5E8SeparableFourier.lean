import T5E8RectangularFourier
import Mathlib.Analysis.Fourier.ZMod

/-!
Johl Brown / DASHI: exact separable realization of the already-written
original E8 rectangular Fourier transform. The eight actual scalar
passes are the existing Mathlib ZMod DFT (David Loeffler).
Classical tensor-product Fourier decomposition retains attribution.
No new pi, root, or lattice carrier. Source-written, not kernel checked.
-/
namespace DASHI.T5E8SeparableFourier
noncomputable section
open scoped BigOperators
open DASHI.T5E8RectangularFourier

section Tensor
variable {A B : Type*} [Fintype A] [Fintype B]

def kernelSum (K : A → A → ℂ) (f : A → ℂ) (k : A) : ℂ :=
  ∑ x, K k x * f x

def tensorKernel (K : A → A → ℂ) (L : B → B → ℂ) :
    (A × B) → (A × B) → ℂ :=
  fun k x => K k.1 x.1 * L k.2 x.2

def tensorStage (F : (A → ℂ) → A → ℂ) (G : (B → ℂ) → B → ℂ)
    (f : A × B → ℂ) (k : A × B) : ℂ :=
  F (fun a => G (fun b => f (a,b)) k.2) k.1

theorem tensor_sum (K : A → A → ℂ) (L : B → B → ℂ)
    (f : A × B → ℂ) (k : A × B) :
    tensorStage (kernelSum K) (kernelSum L) f k =
      kernelSum (tensorKernel K L) f k := by
  classical
  unfold tensorStage kernelSum tensorKernel
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  ring

theorem tensor_correct (K : A → A → ℂ) (L : B → B → ℂ)
    (F : (A → ℂ) → A → ℂ) (G : (B → ℂ) → B → ℂ)
    (hF : ∀ f k, F f k = kernelSum K f k)
    (hG : ∀ f k, G f k = kernelSum L f k)
    (f : A × B → ℂ) (k : A × B) :
    tensorStage F G f k = kernelSum (tensorKernel K L) f k := by
  have eF : F = kernelSum K := funext fun f => funext (hF f)
  have eG : G = kernelSum L := funext fun f => funext (hG f)
  rw [eF, eG]
  exact tensor_sum K L f k
end Tensor

variable {M N : ℕ} [NeZero M] [NeZero N]

abbrev P (M N : ℕ) := ZMod M × ZMod N

def axisKernel (m : ℕ) [NeZero m] (k x : ZMod m) : ℂ :=
  ZMod.stdAddChar (-(x*k))

def axis (m : ℕ) [NeZero m] (f : ZMod m → ℂ) (k : ZMod m) : ℂ :=
  ZMod.dft f k

theorem axis_correct (m : ℕ) [NeZero m] (f : ZMod m → ℂ) (k : ZMod m) :
    axis m f k = kernelSum (axisKernel m) f k := by
  simp [axis, axisKernel, kernelSum, ZMod.dft_apply, smul_eq_mul]

def pairKernel : P M N → P M N → ℂ :=
  tensorKernel (axisKernel M) (axisKernel N)

def pairStage : (P M N → ℂ) → P M N → ℂ :=
  tensorStage (axis M) (axis N)

theorem pair_correct (f : P M N → ℂ) (k : P M N) :
    pairStage f k = kernelSum pairKernel f k :=
  tensor_correct (axisKernel M) (axisKernel N) (axis M) (axis N)
    (axis_correct M) (axis_correct N) f k

abbrev P2 (M N : ℕ) := P M N × P M N
abbrev P3 (M N : ℕ) := P M N × P2 M N
abbrev P4 (M N : ℕ) := P M N × P3 M N

def kernel2 : P2 M N → P2 M N → ℂ := tensorKernel pairKernel pairKernel
def kernel3 : P3 M N → P3 M N → ℂ := tensorKernel pairKernel kernel2
def kernel4 : P4 M N → P4 M N → ℂ := tensorKernel pairKernel kernel3

def stage2 : (P2 M N → ℂ) → P2 M N → ℂ :=
  tensorStage pairStage pairStage
def stage3 : (P3 M N → ℂ) → P3 M N → ℂ :=
  tensorStage pairStage stage2
def stage4 : (P4 M N → ℂ) → P4 M N → ℂ :=
  tensorStage pairStage stage3

theorem stage2_correct (f : P2 M N → ℂ) (k : P2 M N) :
    stage2 f k = kernelSum kernel2 f k :=
  tensor_correct pairKernel pairKernel pairStage pairStage
    pair_correct pair_correct f k
theorem stage3_correct (f : P3 M N → ℂ) (k : P3 M N) :
    stage3 f k = kernelSum kernel3 f k :=
  tensor_correct pairKernel kernel2 pairStage stage2
    pair_correct stage2_correct f k
theorem stage4_correct (f : P4 M N → ℂ) (k : P4 M N) :
    stage4 f k = kernelSum kernel4 f k :=
  tensor_correct pairKernel kernel3 pairStage stage3
    pair_correct stage3_correct f k

/-- Four literal original Smith pairs, with no mixing of coordinates. -/
def pack : Rect M N ≃ P4 M N where
  toFun x := (x 0, x 1, x 2, x 3)
  invFun x := ![x.1, x.2.1, x.2.2.1, x.2.2.2]
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv x := by rcases x with ⟨a,b,c,d⟩; rfl

theorem kernel_pack (k x : Rect M N) :
    kernel4 (pack k) (pack x) = phase k (-x) := by
  simp [kernel4, kernel3, kernel2, pairKernel, tensorKernel, axisKernel,
    pack, phase, Fin.prod_univ_succ, mul_comm, mul_left_comm, mul_assoc]

/-- Actual eight scalar passes; no dense matrix materialization. -/
def eightAxis (f : Rect M N → ℂ) (k : Rect M N) : ℂ :=
  stage4 (fun x => f (pack.symm x)) (pack k)

theorem eightAxis_eq_forward (f : Rect M N → ℂ) (k : Rect M N) :
    eightAxis f k = forward f k := by
  classical
  rw [eightAxis, stage4_correct]
  unfold kernelSum forward
  symm
  apply Fintype.sum_equiv pack
  intro x
  rw [kernel_pack, Equiv.symm_apply_apply]

theorem phase_neg_neg (k x : Rect M N) : phase (-k) (-x) = phase k x := by
  simp [phase, neg_mul_neg]

def inverseEight (g : Rect M N → ℂ) (x : Rect M N) : ℂ :=
  (Fintype.card (Rect M N) : ℂ)⁻¹ * eightAxis g (-x)

theorem inverseEight_eq_inverse (g : Rect M N → ℂ) (x : Rect M N) :
    inverseEight g x = inverse g x := by
  classical
  rw [inverseEight, eightAxis_eq_forward]
  unfold forward inverse
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [phase_neg_neg, phase_symm x k]

theorem eightAxis_left (f : Rect M N → ℂ) :
    inverseEight (eightAxis f) = f := by
  have h : eightAxis f = forward f := funext (eightAxis_eq_forward f)
  rw [h]
  exact (funext (inverseEight_eq_inverse (forward f))).trans (inverse_forward f)

theorem eightAxis_right (g : Rect M N → ℂ) :
    eightAxis (inverseEight g) = g := by
  have h : inverseEight g = inverse g := funext (inverseEight_eq_inverse g)
  rw [h]
  exact (funext (eightAxis_eq_forward (inverse g))).trans (forward_inverse g)

def nativeShapeDFT (j : ℕ) (odd : Bool) :
    (Depth j odd → ℂ) ≃ (Depth j odd → ℂ) where
  toFun := eightAxis
  invFun := inverseEight
  left_inv := eightAxis_left
  right_inv := eightAxis_right

end
end DASHI.T5E8SeparableFourier
