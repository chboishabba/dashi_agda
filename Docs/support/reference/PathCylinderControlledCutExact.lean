import PathCylinderFactorTerminalExact

/-! Explicit separated sums across a path-product cut. These are
upper bounds on ordinary matrix rank of a flattening, not an
algorithm for discovering a minimal factorization. Standard
binomial expansion and finite shell grouping are prior art.
-/
namespace DASHI.PathCylinderControlledCutExact
open Matrix
open DASHI.PathCylinderTerminalSpectralExact
open DASHI.PathCylinderFactorTerminalExact
open scoped BigOperators

section Cut
variable {B E A : Type*} [Fintype A]

def spectralCut (u : A → B → ℚ) (v : A → E → ℚ)
    (l : B → ℕ) (r : E → ℕ) (t : ℕ) (x : B) (y : E) : ℚ :=
  (3-(l x : ℚ)-(r y : ℚ))^t * ∑ a, u a x * v a y

-- Each original term splits across at most t+1 separated terms.
theorem horizon_split (u : A → B → ℚ) (v : A → E → ℚ)
    (l : B → ℕ) (r : E → ℕ) (t : ℕ) (x : B) (y : E) :
    spectralCut u v l r t x y =
      ∑ a, ∑ j ∈ Finset.range (t+1),
        (u a x * (3-(l x : ℚ))^j) *
          (v a y * (-(r y : ℚ))^(t-j) * (t.choose j : ℚ)) := by
  unfold spectralCut
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [show (3-(l x : ℚ)-(r y : ℚ)) = (3-(l x : ℚ)) + -(r y : ℚ) by ring,
    add_pow,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

-- Shell grouping gives a bound independent of the horizon.
theorem left_split (u : A → B → ℚ) (v : A → E → ℚ)
    (l : B → ℕ) (r : E → ℕ) (t L : ℕ)
    (bound : ∀ x, l x ≤ L) (x : B) (y : E) :
    spectralCut u v l r t x y =
      ∑ a, ∑ s ∈ Finset.range (L+1),
        (if l x = s then u a x else 0) *
          (v a y * (3-(s : ℚ)-(r y : ℚ))^t) := by
  unfold spectralCut
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [ite_mul,zero_mul]
  rw [Finset.sum_ite_eq,Finset.mem_range,
    if_pos (Nat.lt_succ_of_le (bound x))]
  ring

theorem right_split (u : A → B → ℚ) (v : A → E → ℚ)
    (l : B → ℕ) (r : E → ℕ) (t R : ℕ)
    (bound : ∀ y, r y ≤ R) (x : B) (y : E) :
    spectralCut u v l r t x y =
      ∑ a, ∑ s ∈ Finset.range (R+1),
        (u a x * (3-(l x : ℚ)-(s : ℚ))^t) *
          (if r y = s then v a y else 0) := by
  unfold spectralCut
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [mul_ite,mul_zero]
  rw [Finset.sum_ite_eq,Finset.mem_range,
    if_pos (Nat.lt_succ_of_le (bound y))]
  ring

end Cut

-- Actual shell bounds from Cut65, not a supplied cutoff.
theorem path_left_split {A : Type*} [Fintype A] (k r t : ℕ)
    (u : A → Site k → ℚ) (v : A → Site r → ℚ)
    (x : Site k) (y : Site r) :
    spectralCut u v (shell k) (shell r) t x y =
      ∑ a, ∑ s ∈ Finset.range (3*k+1),
        (if shell k x = s then u a x else 0) *
          (v a y * (3-(s : ℚ)-(shell r y : ℚ))^t) :=
  left_split u v (shell k) (shell r) t (3*k) (shell_bound k) x y

theorem path_right_split {A : Type*} [Fintype A] (k r t : ℕ)
    (u : A → Site k → ℚ) (v : A → Site r → ℚ)
    (x : Site k) (y : Site r) :
    spectralCut u v (shell k) (shell r) t x y =
      ∑ a, ∑ s ∈ Finset.range (3*r+1),
        (u a x * (3-(shell k x : ℚ)-(s : ℚ))^t) *
          (if shell r y = s then v a y else 0) :=
  right_split u v (shell k) (shell r) t (3*r) (shell_bound r) x y

-- Original joint spectral carrier and its terminal power.
theorem actual_spectral_cut {A : Type*} [Fintype A] (k r t : ℕ)
    (u : A → Site k → ℚ) (v : A → Fin r → Fin 3 → ℚ)
    (x : Site k) (y : Site r) :
    (diagonal (fun p => (3-jointEig k r p)^t) *
      (jointBasis k r * factorInput k r u v)) (x,y) () =
      spectralCut (fun a i => ∑ b, basis k i b * u a b)
        (fun a j => tailProduct r (fun h => axisTransform (v a h)) j)
        (shell k) (shell r) t x y := by
  rw [Matrix.diagonal_mul,joint_factor_transform]
  simp only [spectralCut,jointEig,shell_eig,sub_sub]

#print axioms horizon_split
#print axioms path_left_split
#print axioms path_right_split
#print axioms actual_spectral_cut


-- Cylinder contraction on the existing path eigenrows. Fixing a child
-- retains both spectral indices; summing over children kills the
-- off-diagonal terms by orthogonality. This is not a new address system.
section Cylinder
open DASHI.PathCylinderShellGramExact

def scaledWeight : Fin 3 → ℚ := ![2,3,1]

def fixedChildKernel (u v : Fin 3 → ℚ) (x j k : Fin 3) : ℚ :=
  scaledWeight j * pathV j x * u j *
    (scaledWeight k * pathV k x * v k)

def freeChildKernel (u v : Fin 3 → ℚ) (j k : Fin 3) : ℚ :=
  if j = k then 6 * scaledWeight j * u j * v k else 0

theorem child_kernel_sum (u v : Fin 3 → ℚ) (j k : Fin 3) :
    (∑ x, fixedChildKernel u v x j k) = freeChildKernel u v j k := by
  fin_cases j <;> fin_cases k <;>
    norm_num [fixedChildKernel,freeChildKernel,scaledWeight,pathV,
      Fin.sum_univ_three] <;> ring

-- The actual finite cylinder mass partitions into its three children
-- even when the field is signed and not separable.
theorem cylinder_mass_split {E : Type*} [Fintype E]
    (f : Fin 3 × E → ℚ) :
    (∑ p, (f p)^2) = ∑ x : Fin 3, ∑ y : E, (f (x,y))^2 := by
  rw [Fintype.sum_prod_type]

end Cylinder

#print axioms child_kernel_sum
#print axioms cylinder_mass_split

end DASHI.PathCylinderControlledCutExact
