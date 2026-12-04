import PathCylinderFactorTerminalExact
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.ZMod.Basic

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



-- Shared suffix semantics for the SAME local cylinder kernels.
-- This is an exact finite contraction identity; the sparse Python
-- schedule and its storage/cost ledger are independent executable controls.
section SharedCylinder

abbrev ShellKernel := Fin 3 → Fin 3 → ℚ
abbrev ShellReadout := ℕ → ℕ → ℚ

def pullKernel (K : ShellKernel) (F : ShellReadout) : ShellReadout :=
  fun s q => ∑ j, ∑ k, K j k * F (s + axisShell j) (q + axisShell k)

def pullKernels : List ShellKernel → ShellReadout → ShellReadout
  | [], F => F
  | K :: rest, F => pullKernel K (pullKernels rest F)

def terminalReadout (t : ℕ) : ShellReadout :=
  fun s q => (3-(s : ℚ))^t * (3-(q : ℚ))^t

theorem shared_suffix_exact (prefix suffix : List ShellKernel) (F : ShellReadout) :
    pullKernels (prefix ++ suffix) F =
      pullKernels prefix (pullKernels suffix F) := by
  induction prefix with
  | nil => rfl
  | cons K rest ih =>
    simp only [List.cons_append, pullKernels, ih]

theorem child_readout_sum (u v : Fin 3 → ℚ) (F : ShellReadout) (s q : ℕ) :
    (∑ x, pullKernel (fixedChildKernel u v x) F s q) =
      pullKernel (freeChildKernel u v) F s q := by
  unfold pullKernel
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.sum_mul, child_kernel_sum]

-- Pair the materialized prefix coefficients with the same backward
-- readout, rather than materializing every unrestricted fine address.
-- The finite sum here is a semantics, not the executable dictionary.
theorem prefix_pairing_step {I : Type*} [Fintype I]
    (s q : I → ℕ) (z : I → ℚ) (K : ShellKernel) (F : ShellReadout) :
    (∑ i, z i * pullKernel K F (s i) (q i)) =
      ∑ i, ∑ j, ∑ k, (z i * K j k) *
        F (s i + axisShell j) (q i + axisShell k) := by
  unfold pullKernel
  simp only [Finset.mul_sum, mul_assoc]

theorem prefix_child_conservation {I : Type*} [Fintype I]
    (s q : I → ℕ) (z : I → ℚ) (u v : Fin 3 → ℚ) (F : ShellReadout) :
    (∑ x, ∑ i, z i * pullKernel (fixedChildKernel u v x) F (s i) (q i)) =
      ∑ i, z i * pullKernel (freeChildKernel u v) F (s i) (q i) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_sum, child_readout_sum]

end SharedCylinder

#print axioms shared_suffix_exact
#print axioms prefix_pairing_step
#print axioms prefix_child_conservation



-- Cut69: exact local sparse acquisition. Reuse the original kernel:
-- the one-term amplitudes are acquired once, and zero coefficients
-- need not be materialized. No arbitrary approximate pruning.
section SparseCylinder

open DASHI.PathCylinderShellGramExact

def localAmplitude (u : Fin 3 → ℚ) (x j : Fin 3) : ℚ :=
  scaledWeight j * pathV j x * u j

theorem fixedChild_factor (u v : Fin 3 → ℚ) (x j k : Fin 3) :
    fixedChildKernel u v x j k = localAmplitude u x j * localAmplitude v x k :=
  rfl

def pullSparseKernel (K : ShellKernel) (F : ShellReadout) : ShellReadout :=
  fun s q => ∑ j : Fin 3, ∑ k ∈ Finset.univ.filter (fun k : Fin 3 => K j k ≠ 0),
    K j k * F (s + axisShell j) (q + axisShell k)

theorem sparse_kernel_exact (K : ShellKernel) (F : ShellReadout) :
    pullSparseKernel K F = pullKernel K F := by
  funext s q
  unfold pullSparseKernel pullKernel
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : K j k = 0 <;> simp [h]

def pullSparseKernels : List ShellKernel → ShellReadout → ShellReadout
  | [], F => F
  | K :: rest, F => pullSparseKernel K (pullSparseKernels rest F)

theorem sparse_kernels_exact (ks : List ShellKernel) (F : ShellReadout) :
    pullSparseKernels ks F = pullKernels ks F := by
  induction ks with
  | nil => rfl
  | cons K rest ih =>
    simp only [pullSparseKernels, pullKernels, ih, sparse_kernel_exact]

-- Counting potential coefficient addresses before signed collisions.
-- Cancellation may shrink the actual support; this bound is not an
-- optimality claim or an extracted proof of the Python estimator.
def possibleSupport (P Q : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  (P.product Q).image (fun pq =>
    (pq.1.1 + pq.2.1, pq.1.2 + pq.2.2))

theorem possibleSupport_card (P Q : Finset (ℕ × ℕ)) :
    (possibleSupport P Q).card ≤ P.card * Q.card := by
  unfold possibleSupport
  calc
    _ ≤ (P.product Q).card := Finset.card_image_le
    _ = _ := Finset.card_product _ _

end SparseCylinder

#print axioms fixedChild_factor
#print axioms sparse_kernels_exact
#print axioms possibleSupport_card



-- Actual arbitrary functions of the SAME shell coordinate; no assumption
-- about polynomial degree, horizon or how cheaply h can be evaluated.
section Multiplier
variable {B E A : Type*} [Fintype A]

def shellMultiplier (u : A → B → ℚ) (v : A → E → ℚ)
    (l : B → ℕ) (r : E → ℕ) (h : ℕ → ℚ) (x : B) (y : E) : ℚ :=
  h (l x + r y) * ∑ a, u a x * v a y

theorem multiplier_left_split (u : A → B → ℚ) (v : A → E → ℚ)
    (l : B → ℕ) (r : E → ℕ) (h : ℕ → ℚ) (L : ℕ)
    (bound : ∀ x, l x ≤ L) (x : B) (y : E) :
    shellMultiplier u v l r h x y =
      ∑ a, ∑ s ∈ Finset.range (L+1),
        (if l x = s then u a x else 0) * (v a y * h (s+r y)) := by
  unfold shellMultiplier
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [ite_mul,zero_mul]
  rw [Finset.sum_ite_eq,Finset.mem_range,
    if_pos (Nat.lt_succ_of_le (bound x))]
  ring

theorem multiplier_right_split (u : A → B → ℚ) (v : A → E → ℚ)
    (l : B → ℕ) (r : E → ℕ) (h : ℕ → ℚ) (R : ℕ)
    (bound : ∀ y, r y ≤ R) (x : B) (y : E) :
    shellMultiplier u v l r h x y =
      ∑ a, ∑ s ∈ Finset.range (R+1),
        (u a x * h (l x+s)) * (if r y = s then v a y else 0) := by
  unfold shellMultiplier
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [mul_ite,mul_zero]
  rw [Finset.sum_ite_eq,Finset.mem_range,
    if_pos (Nat.lt_succ_of_le (bound y))]
  ring

end Multiplier

-- This is the concrete separated representation on the existing Site,
-- with the shell bound from the original path owner.
theorem path_multiplier_left {A : Type*} [Fintype A] (k r : ℕ)
    (u : A → Site k → ℚ) (v : A → Site r → ℚ)
    (h : ℕ → ℚ) (x : Site k) (y : Site r) :
    shellMultiplier u v (shell k) (shell r) h x y =
      ∑ a, ∑ s ∈ Finset.range (3*k+1),
        (if shell k x = s then u a x else 0) *
          (v a y * h (s+shell r y)) :=
  multiplier_left_split u v (shell k) (shell r) h (3*k) (shell_bound k) x y

theorem path_multiplier_right {A : Type*} [Fintype A] (k r : ℕ)
    (u : A → Site k → ℚ) (v : A → Site r → ℚ)
    (h : ℕ → ℚ) (x : Site k) (y : Site r) :
    shellMultiplier u v (shell k) (shell r) h x y =
      ∑ a, ∑ s ∈ Finset.range (3*r+1),
        (u a x * h (shell k x+s)) *
          (if shell r y = s then v a y else 0) :=
  multiplier_right_split u v (shell k) (shell r) h (3*r) (shell_bound r) x y

#print axioms path_multiplier_left
#print axioms path_multiplier_right



-- Cut77 obstruction: a fixed TOTAL shell slice removes every
-- per-factor shell multiplier's dependence on the left/right labels.
-- The retained product mixture must then pay ordinary matrix rank.
section FixedShellRank
variable {A B E : Type*} [Fintype A] [Fintype B] [Fintype E]

def retainedSlice (u : A → B → ℚ) (v : A → E → ℚ)
    (h : A → ℕ → ℚ) (l : B → ℕ) (r : E → ℕ) : Matrix B E ℚ :=
  fun i j => ∑ a, h a (l i+r j) * u a i * v a j

theorem fixed_shell_rank (u : A → B → ℚ) (v : A → E → ℚ)
    (h : A → ℕ → ℚ) (l : B → ℕ) (r : E → ℕ) (s : ℕ)
    (hs : ∀ i j, l i+r j=s) :
    (retainedSlice u v h l r).rank ≤ Fintype.card A := by
  let P : Matrix B A ℚ := fun i a => h a s * u a i
  let Q : Matrix A E ℚ := fun a j => v a j
  have he : retainedSlice u v h l r = P * Q := by
    ext i j
    simp only [retainedSlice,Matrix.mul_apply,P,Q,hs i j]
  rw [he]
  exact (Matrix.rank_mul_le_left P Q).trans (Matrix.rank_le_card_width P)

-- Reindex the right half by complement. A disjoint-pair target on a
-- fixed Hamming-weight slice becomes the identity; no cancellations
-- among factors can evade its rank. The slice cardinality is charged.
theorem fixed_shell_identity_lower {J : Type*} [Fintype J] [DecidableEq J]
    (u v : A → J → ℚ) (h : A → ℕ → ℚ)
    (l r : J → ℕ) (s : ℕ) (hs : ∀ i j, l i+r j=s)
    (target : retainedSlice u v h l r = (1 : Matrix J J ℚ)) :
    Fintype.card J ≤ Fintype.card A := by
  have hr := fixed_shell_rank u v h l r s hs
  rw [target,Matrix.rank_one] at hr
  exact hr

end FixedShellRank

#print axioms fixed_shell_rank
#print axioms fixed_shell_identity_lower



-- Cut78: component-local exact shell contraction, on the same path
-- basis as the original one-axis kernel. A balanced join is merely
-- reassociation of these finite signed sums, not an approximate cut.
section Components
open DASHI.PathCylinderShellGramExact

def componentPull {I : Type*} [Fintype I]
    (s q : I → ℕ) (w : I → ℚ) (F : ShellReadout) : ShellReadout :=
  fun a b => ∑ i, w i * F (a+s i) (b+q i)

theorem component_join_exact {I J : Type*} [Fintype I] [Fintype J]
    (s q : I → ℕ) (u v : J → ℕ) (w : I → ℚ) (z : J → ℚ)
    (F : ShellReadout) (a b : ℕ) :
    componentPull s q w (componentPull u v z F) a b =
      componentPull
        (fun ij : I × J => s ij.1+u ij.2)
        (fun ij : I × J => q ij.1+v ij.2)
        (fun ij : I × J => w ij.1*z ij.2) F a b := by
  unfold componentPull
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Nat.add_assoc,mul_assoc]

-- A component can be an arbitrary correlated finite block.
-- The mask C selects actual physical sites of the original Site k.
def componentGram {I X : Type*} (C : Finset X)
    (A B : I → X → ℚ) (e f : I) : ℚ :=
  ∑ x ∈ C, A e x * B f x

theorem component_gram_product {I J X Y : Type*}
    (C : Finset X) (D : Finset Y)
    (A B : I → X → ℚ) (P Q : J → Y → ℚ)
    (e f : I) (j k : J) :
    componentGram (C.product D)
      (fun p : I × J => fun x : X × Y => A p.1 x.1 * P p.2 x.2)
      (fun p : I × J => fun x : X × Y => B p.1 x.1 * Q p.2 x.2)
      (e,j) (f,k) =
      componentGram C A B e f * componentGram D P Q j k := by
  unfold componentGram
  rw [Finset.sum_product, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  ring

-- Positive content is a checked gauge, not independent normalization
-- of child probabilities. The scalar must accompany every pair table.
theorem component_content_exact {I J : Type*} [Fintype I] [Fintype J]
    (s q : I → ℕ) (u v : J → ℕ) (w : I → ℚ) (z : J → ℚ)
    (g h : ℚ) (F : ShellReadout) (a b : ℕ) :
    componentPull s q (fun i => g*w i)
        (componentPull u v (fun j => h*z j) F) a b =
      (g*h) * componentPull
        (fun ij : I × J => s ij.1+u ij.2)
        (fun ij : I × J => q ij.1+v ij.2)
        (fun ij : I × J => w ij.1*z ij.2) F a b := by
  rw [component_join_exact]
  unfold componentPull
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ij _
  ring

-- Literal scaled inverse entries are integers, including negative
-- rows. This is the original 6^k scale, not a new spectral carrier.
def scaledAxisZ (j x : Fin 3) : ℤ :=
  (![2,3,1] : Fin 3 → ℤ) j *
    (![![1,1,1],![1,0,-1],![1,-2,1]] : Fin 3 → Fin 3 → ℤ) j x

theorem scaled_axis_inverse (j x : Fin 3) :
    (scaledAxisZ j x : ℚ) = 6 * (pathV j x * (1/pathNorm j)) := by
  fin_cases j <;> fin_cases x <;>
    norm_num [scaledAxisZ,pathV,pathNorm]

def scaledBasisZ : (d : ℕ) → Site d → Site d → ℤ
  | 0, _, _ => 1
  | d+1, x, e => scaledBasisZ d x.1 e.1 * scaledAxisZ e.2 x.2

theorem invBasis_entry (d : ℕ) (x e : Site d) :
    invBasis d x e = basis d e x * weight d e := by
  simp [invBasis,Matrix.mul_diagonal,Matrix.transpose_apply]

theorem scaled_basis_integer : ∀ d (x e : Site d),
    (scaledBasisZ d x e : ℚ) = (6:ℚ)^d * invBasis d x e
  | 0, x, e => by
    simp [scaledBasisZ,invBasis_entry,basis,weight,Matrix.one_apply,Subsingleton.elim e x]
  | d+1, x, e => by
    rw [invBasis_entry]
    simp only [scaledBasisZ,Int.cast_mul,scaled_basis_integer d,scaled_axis_inverse,
      invBasis_entry,basis,Matrix.kronecker_apply,weight,pow_succ]
    ring

-- With supplied integer-scaled spectral coefficients, the inverse
-- and every demanded physical cylinder mass have literal integer
-- witnesses. The external common coefficient denominator is retained.
def scaledAmplitude (d : ℕ) (z : Site d → ℤ) (x : Site d) : ℤ :=
  ∑ e, scaledBasisZ d x e * z e

theorem scaled_amplitude_integer (d : ℕ) (z : Site d → ℤ)
    (f : Site d → ℚ) (D : ℤ) (hz : ∀ e, (z e : ℚ) = (D:ℚ)*f e)
    (x : Site d) :
    (scaledAmplitude d z x : ℚ) =
      ((D:ℚ)*6^d) * ∑ e, invBasis d x e * f e := by
  unfold scaledAmplitude
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [scaled_basis_integer, hz e]
  ring

theorem integer_cylinder_mass {X : Type*} (C : Finset X)
    (z : X → ℤ) (f : X → ℚ) (D : ℚ)
    (hz : ∀ x, (z x : ℚ) = D*f x) :
    ((∑ x ∈ C, z x ^ 2 : ℤ) : ℚ) =
      D^2 * ∑ x ∈ C, f x ^ 2 := by
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [hz x]
  ring

-- Shell-preserving component gates can be transported across any
-- retained total-shell scalar. Cross-shell entries need the explicit
-- equality below or an actual reopen; no commutation is assumed.
theorem component_gate_shell_commute {I : Type*} [Fintype I]
    (G : I → I → ℚ) (u : I → ℚ) (s : I → ℕ)
    (h : ℕ → ℚ) (t : ℕ) (i : I)
    (ok : ∀ j, G i j ≠ 0 → h (t+s i)=h (t+s j)) :
    (∑ j, G i j * (h (t+s j)*u j)) =
      h (t+s i) * ∑ j, G i j * u j := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hz : G i j = 0
  · simp [hz]
  · rw [← ok j hz]
    ring

end Components

#print axioms component_join_exact
#print axioms component_gram_product
#print axioms component_content_exact
#print axioms scaled_basis_integer
#print axioms scaled_amplitude_integer
#print axioms integer_cylinder_mass
#print axioms component_gate_shell_commute



-- Cut79: binary orientation on the two modes of the literal shell 1.
-- Physical observation is not a read of the encoded bit.
section BinarySpectralFibre
open DASHI.PathCylinderShellGramExact

def pairSite (x y : Fin 3) : Site 2 := ((0,x),y)

def pairBit (b : Bool) : Site 2 :=
  if b then pairSite 1 0 else pairSite 0 1

theorem pair_bit_shell (b : Bool) : shell 2 (pairBit b) = 1 := by
  cases b <;> decide

theorem pair_inverse_false (x y : Fin 3) :
    invBasis 2 (pairSite x y) (pairBit false) = pathV 1 y / 6 := by
  fin_cases x <;> fin_cases y <;>
    norm_num [pairSite,pairBit,invBasis_entry,basis,weight,
      Matrix.kronecker_apply,Matrix.one_apply,pathV,pathNorm]

theorem pair_inverse_true (x y : Fin 3) :
    invBasis 2 (pairSite x y) (pairBit true) = pathV 1 x / 6 := by
  fin_cases x <;> fin_cases y <;>
    norm_num [pairSite,pairBit,invBasis_entry,basis,weight,
      Matrix.kronecker_apply,Matrix.one_apply,pathV,pathNorm]

def binaryPair (a b : ℚ) (x y : Fin 3) : ℚ :=
  a * pathV 1 y + b * pathV 1 x

theorem pair_amplitude_exact (a b : ℚ) (x y : Fin 3) :
    a * invBasis 2 (pairSite x y) (pairBit false) +
      b * invBasis 2 (pairSite x y) (pairBit true) =
    binaryPair a b x y / 6 := by
  rw [pair_inverse_false,pair_inverse_true]
  unfold binaryPair
  ring

def binaryGram (a b c d : ℚ) (C D : Finset (Fin 3)) : ℚ :=
  ∑ x ∈ C, ∑ y ∈ D, binaryPair a b x y * binaryPair c d x y

-- Whole-pair physical Gram is diagonal in the two encoded labels.
-- But the pinned Gram need not be diagonal: interference is retained.
theorem binary_gram_free (a b c d : ℚ) :
    binaryGram a b c d Finset.univ Finset.univ = 6*(a*c+b*d) := by
  simp [binaryGram,binaryPair,pathV,Fin.sum_univ_three]
  ring

theorem binary_cross_zero_free :
    binaryGram 1 0 0 1 Finset.univ Finset.univ = 0 := by
  rw [binary_gram_free]
  norm_num

theorem binary_cross_reappears :
    binaryGram 1 0 0 1 {0} {0} = 1 := by
  norm_num [binaryGram,binaryPair,pathV]

-- An exact product accumulator must retain the product of the
-- NONZERO factors even while a zero factor hides its value.
-- These identities pay the two local replacement cases, with the
-- zero count and signed integer divisibility explicit in the runtime.
theorem replace_nonzero_factor (p a b : ℚ) (ha : a ≠ 0) :
    (p*a)/a*b = p*b := by
  rw [mul_div_cancel_right₀ _ ha]

theorem replace_zero_factor (p b : ℚ) :
    p*0 = 0 ∧ p*b = p*b := by simp

end BinarySpectralFibre

#print axioms pair_bit_shell
#print axioms pair_amplitude_exact
#print axioms binary_gram_free
#print axioms binary_cross_reappears
#print axioms replace_nonzero_factor



-- Cut80: actual binary syndrome receiver for the signed two-copy
-- physical Gram, adapting PNP's target-conditioned boundary. Here
-- addition is in F2, NOT the F3 syndrome or the path eigenvalue.
section AffineOrientation
abbrev OrientationSyndrome (n : ℕ) := Fin n → ZMod 2

def orientationColumn {n : ℕ} (u v : OrientationSyndrome n)
    (b c : Bool) : OrientationSyndrome n :=
  (if b then u else 0) + (if c then v else 0)

def orientationStep {n : ℕ} (u v : OrientationSyndrome n)
    (K : Bool → Bool → ℚ) (F : OrientationSyndrome n → ℚ)
    (t : OrientationSyndrome n) : ℚ :=
  ∑ b : Bool, ∑ c : Bool, K b c * F (t - orientationColumn u v b c)

-- One recurrence step is the exact signed sum over original logical
-- choices and suffix completions, including zero/negative local Gram.
theorem orientation_step_exact {n : ℕ} {I : Type*} [Fintype I]
    (u v : OrientationSyndrome n) (K : Bool → Bool → ℚ)
    (σ : I → OrientationSyndrome n) (w : I → ℚ)
    (t : OrientationSyndrome n) :
    orientationStep u v K (fun s => ∑ z, if σ z = s then w z else 0) t =
      ∑ b : Bool, ∑ c : Bool, ∑ z,
        if σ z + orientationColumn u v b c = t then K b c * w z else 0 := by
  classical
  unfold orientationStep
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  by_cases h : σ z = t - orientationColumn u v b c
  · have he := eq_sub_iff_add_eq.mp h
    simp [h,he]
  · have hn : ¬ σ z + orientationColumn u v b c = t :=
      fun he => h (eq_sub_iff_add_eq.mpr he)
    simp [h,hn]

-- The suffix range is an acquisition certificate, not a sign or
-- probability threshold. If the residual is outside it, every
-- suffix summand is literally absent.
theorem orientation_suffix_zero {n : ℕ} {I : Type*} [Fintype I]
    (σ : I → OrientationSyndrome n) (w : I → ℚ)
    (t : OrientationSyndrome n) (h : ∀ z, σ z ≠ t) :
    (∑ z, if σ z = t then w z else 0) = 0 := by
  classical
  simp [h]

end AffineOrientation

#print axioms orientation_step_exact
#print axioms orientation_suffix_zero



-- Cut81: signed character reduction modulo an actually satisfied
-- affine normal, and independent component contraction. No claim that
-- the supplied normal components constitute an optimal partition.
section OrientationPortfolio

def binaryCharacter (u : ZMod 2) : ℚ :=
  if u = 0 then 1 else -1

theorem binary_character_add (u v : ZMod 2) :
    binaryCharacter (u+v) = binaryCharacter u * binaryCharacter v := by
  fin_cases u <;> fin_cases v <;> norm_num [binaryCharacter]

theorem affine_character_quotient (p n b : ZMod 2) (c : ℚ)
    (h : n=b) :
    c * binaryCharacter p =
      (c * binaryCharacter b) * binaryCharacter (p+n) := by
  subst n
  fin_cases p <;> fin_cases b <;> norm_num [binaryCharacter]

-- Primal/dual local constraint indicator. Multiplying these factors
-- gives the full dual expansion by distributivity.
theorem binary_indicator_character (u b : ZMod 2) :
    (if u=b then (1:ℚ) else 0) =
      (1+binaryCharacter (u+b))/2 := by
  fin_cases u <;> fin_cases b <;> norm_num [binaryCharacter]

-- Restricting an independent pair of components splits the actual
-- signed mass sum, not merely the cardinality of its support.
theorem independent_orientation_product {I J : Type*} [Fintype I] [Fintype J]
    (a : I → ℚ) (b : J → ℚ) (p : I → Prop) (q : J → Prop)
    [DecidablePred p] [DecidablePred q] :
    (∑ z : I × J, if p z.1 ∧ q z.2 then a z.1*b z.2 else 0) =
      (∑ i, if p i then a i else 0) * (∑ j, if q j then b j else 0) := by
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hi : p i <;> by_cases hj : q j <;> simp [hi,hj]

end OrientationPortfolio

#print axioms binary_character_add
#print axioms affine_character_quotient
#print axioms binary_indicator_character
#print axioms independent_orientation_product



-- Cut82: source-relative nonlinear guards and consumer-relative cuts.
-- The consumer is quadratic on the original signed physical Gram.
section GuardedOrientation

theorem signed_guard_partition (f : ℚ) (b : Bool) :
    (if b then f else 0) + (if b then 0 else f) = f := by
  cases b <;> simp

-- A pair of parallel affine siblings with opposite coefficients can
-- close by retaining the normal as a signed character on the coface.
theorem signed_coface_character (p n e : ZMod 2) (c : ℚ) :
    (if n=e then c*binaryCharacter p else -c*binaryCharacter p) =
      (c*binaryCharacter e)*binaryCharacter (p+n) := by
  fin_cases p <;> fin_cases n <;> fin_cases e <;>
    norm_num [binaryCharacter]

-- The actual one-pin physical Gram has no cross orientation term.
theorem binary_cross_left_pin (x : Fin 3) :
    binaryGram 1 0 0 1 {x} Finset.univ = 0 := by
  fin_cases x <;> norm_num [binaryGram,binaryPair,pathV,Fin.sum_univ_three]

theorem binary_cross_right_pin (y : Fin 3) :
    binaryGram 1 0 0 1 Finset.univ {y} = 0 := by
  fin_cases y <;> norm_num [binaryGram,binaryPair,pathV,Fin.sum_univ_three]

def orientationQuadratic {I : Type*} [Fintype I]
    (K : I → I → ℚ) (f : I → ℚ) : ℚ :=
  ∑ i, ∑ j, f i * K i j * f j

-- Pull back the terminal Gram by the signed permutation. This is
-- expressed in source coordinates (the bijection reindexes the output).
def signedPull {I : Type*} (g : I → I) (s : I → ℚ)
    (K : I → I → ℚ) : I → I → ℚ :=
  fun i j => s i * K (g i) (g j) * s j

theorem signed_consumer_cut {I : Type*} [Fintype I]
    (g : I → I) (s : I → ℚ) (K : I → I → ℚ) (f : I → ℚ)
    (h : ∀ i j, signedPull g s K i j = K i j) :
    orientationQuadratic (signedPull g s K) f = orientationQuadratic K f := by
  unfold orientationQuadratic
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [h i j]

-- Every injective signed permutation preserves diagonality of a
-- pulled-back terminal observable, even across overlapping gates.
theorem signed_pull_diagonal {I : Type*}
    (g : I → I) (s : I → ℚ) (K : I → I → ℚ)
    (hg : Function.Injective g)
    (hK : ∀ i j, i ≠ j → K i j = 0) :
    ∀ i j, i ≠ j → signedPull g s K i j = 0 := by
  intro i j hij
  have h : g i ≠ g j := fun e => hij (hg e)
  simp [signedPull,hK (g i) (g j) h]

theorem diagonal_phase_cut {I : Type*} (s : I → ℚ)
    (K : I → I → ℚ) (hs : ∀ i, s i*s i=1)
    (hK : ∀ i j, i ≠ j → K i j=0) :
    ∀ i j, signedPull (fun x => x) s K i j = K i j := by
  intro i j
  by_cases h : i=j
  · subst j
    unfold signedPull
    calc
      s i * K i i * s i = (s i*s i)*K i i := by ring
      _ = K i i := by rw [hs i,one_mul]
  · simp [signedPull,hK i j h]

end GuardedOrientation

#print axioms signed_coface_character
#print axioms binary_cross_left_pin
#print axioms binary_cross_right_pin
#print axioms signed_consumer_cut
#print axioms signed_pull_diagonal
#print axioms diagonal_phase_cut



-- Cut83: literal local physical restriction and leakage, expressed
-- with the left inverse of the existing encoded spectral embedding.
section RationalMixing
variable {P I : Type*} [Fintype P] [Fintype I] [DecidableEq P] [DecidableEq I]

def logicalRestriction (A : Matrix P P ℚ) (E : Matrix P I ℚ)
    (D : Matrix I P ℚ) : Matrix I I ℚ := D * (A * E)

def encodedLeakage (A : Matrix P P ℚ) (E : Matrix P I ℚ)
    (D : Matrix I P ℚ) : Matrix P I ℚ :=
  A * E - E * logicalRestriction A E D

theorem leakage_zero_iff (A : Matrix P P ℚ) (E : Matrix P I ℚ)
    (D : Matrix I P ℚ) :
    encodedLeakage A E D = 0 ↔ A * E = E * logicalRestriction A E D := by
  unfold encodedLeakage
  exact sub_eq_zero

theorem leakage_left_inverse_zero (A : Matrix P P ℚ) (E : Matrix P I ℚ)
    (D : Matrix I P ℚ) (h : D * E = 1) :
    D * encodedLeakage A E D = 0 := by
  unfold encodedLeakage logicalRestriction
  rw [Matrix.mul_sub, ← Matrix.mul_assoc D E, h, Matrix.one_mul, sub_self]

def liftEncoded (G : Matrix I I ℚ) (E : Matrix P I ℚ)
    (D : Matrix I P ℚ) : Matrix P P ℚ :=
  1 + E * (G - 1) * D

theorem lift_encoded_exact (G : Matrix I I ℚ) (E : Matrix P I ℚ)
    (D : Matrix I P ℚ) (h : D * E = 1) :
    liftEncoded G E D * E = E * G := by
  unfold liftEncoded
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc (E * (G - 1)) D E,
    h, Matrix.mul_one, Matrix.mul_sub, Matrix.mul_one]
  abel

theorem lift_encoded_restriction (G : Matrix I I ℚ) (E : Matrix P I ℚ)
    (D : Matrix I P ℚ) (h : D * E = 1) :
    logicalRestriction (liftEncoded G E D) E D = G := by
  unfold logicalRestriction
  rw [lift_encoded_exact G E D h, ← Matrix.mul_assoc, h, Matrix.one_mul]

def pullGram (G K : Matrix I I ℚ) : Matrix I I ℚ := G.transpose * K * G

theorem pull_gram_composition (G H K : Matrix I I ℚ) :
    pullGram (H * G) K = pullGram G (pullGram H K) := by
  unfold pullGram
  rw [Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

-- Exact terminal consumer cut, on the complete acquired active block.
theorem pull_gram_cut (G H K : Matrix I I ℚ)
    (h : pullGram G (pullGram H K) = pullGram H K) :
    pullGram (H * G) K = pullGram H K := by
  rw [pull_gram_composition,h]

-- One-bit Walsh operator reconstruction, in original orientation order.
-- Tensor characters give the multi-bit formula; the full indexed
-- tensor induction and actual Pauli coefficient producer remain separate.
theorem rational_bit_matrix_decomposition (a b c d : ℚ) :
    (!![a,b;c,d] : Matrix (Fin 2) (Fin 2) ℚ) =
      ((a+d)/2) • (!![1,0;0,1] : Matrix (Fin 2) (Fin 2) ℚ) +
      ((a-d)/2) • (!![1,0;0,-1] : Matrix (Fin 2) (Fin 2) ℚ) +
      ((b+c)/2) • (!![0,1;1,0] : Matrix (Fin 2) (Fin 2) ℚ) +
      ((c-b)/2) • (!![0,-1;1,0] : Matrix (Fin 2) (Fin 2) ℚ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

end RationalMixing

#print axioms leakage_zero_iff
#print axioms leakage_left_inverse_zero
#print axioms lift_encoded_exact
#print axioms lift_encoded_restriction
#print axioms pull_gram_composition
#print axioms pull_gram_cut
#print axioms rational_bit_matrix_decomposition



-- Cut84: complete conditional leakage, not the square of a marginal.
-- Active spectral columns and outside affine functions retain coherent
-- cross terms even when their canonical keys differ.
section ConditionalResidual

theorem conditional_residual_square {T X : Type*}
    [Fintype T] [Fintype X]
    (v : T → ℚ) (f : T → X → ℚ) :
    (∑ x, (∑ a, v a * f a x)^2) =
      ∑ a, ∑ b, v a * v b * (∑ x, f a x * f b x) := by
  simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro x _
  ring

-- Positive inverse-row norms turn the exact coherent residual Gram
-- into a state-relative admission, including cancellations across
-- different retained affine keys.
theorem weighted_residual_zero_iff {I : Type*} [Fintype I]
    (w f : I → ℚ) (hw : ∀ i, 0 < w i) :
    (∑ i, w i * f i ^ 2) = 0 ↔ ∀ i, f i = 0 := by
  classical
  constructor
  · intro h i
    have hi : w i * f i ^ 2 ≤ ∑ j, w j * f j ^ 2 :=
      Finset.single_le_sum
        (fun j _ => mul_nonneg (le_of_lt (hw j)) (sq_nonneg (f j)))
        (Finset.mem_univ i)
    rw [h] at hi
    by_contra hn
    have hp : 0 < w i * f i ^ 2 :=
      mul_pos (hw i) (sq_pos_of_ne_zero hn)
    exact (not_lt_of_ge hi) hp
  · intro h
    simp [h]

-- Reclosing is justified by vanishing at every outside condition,
-- not by vanishing of the unconditioned sum of amplitudes.
theorem conditional_reclose {E X : Type*} [Fintype E] [Fintype X]
    (w : E → ℚ) (f : E → X → ℚ) (hw : ∀ e, 0 < w e)
    (h : (∑ z : E × X, w z.1 * f z.1 z.2 ^ 2) = 0) :
    ∀ e x, f e x = 0 := by
  have hz := (weighted_residual_zero_iff
    (fun z : E × X => w z.1) (fun z : E × X => f z.1 z.2)
    (fun z => hw z.1)).mp h
  intro e x
  exact hz (e,x)

end ConditionalResidual

#print axioms conditional_residual_square
#print axioms weighted_residual_zero_iff
#print axioms conditional_reclose



-- Cut85: independent exact leakage witnesses authorize simultaneous
-- reclosure. The masks are spectral labels of the actual active pairs,
-- not physical observation masks or estimated consumer importance.
section PartialEncodedClosure

theorem partial_mask_zero {E X : Type*} [Fintype E] [Fintype X]
    (w : E → ℚ) (f : E → X → ℚ) (bad : E → Bool)
    (hw : ∀ e, 0 < w e)
    (h : (∑ z : E × X, w z.1 *
      (if bad z.1 then f z.1 z.2 else 0)^2) = 0) :
    ∀ e x, bad e = true → f e x = 0 := by
  intro e x he
  have hz := conditional_reclose w
    (fun e x => if bad e then f e x else 0) hw h e x
  simpa [he] using hz

-- Simultaneous projection drops only the union of independently
-- certified zero supports. Overlapping masks need not be disjoint:
-- their positive residual norms are not added as if they were debts.
theorem simultaneous_mask_projection_exact {J E X : Type*}
    [Fintype E] [Fintype X] [DecidableEq J]
    (closed : Finset J) (w : E → ℚ) (f : E → X → ℚ)
    (bad : J → E → Bool) (hw : ∀ e, 0 < w e)
    (h : ∀ j ∈ closed, (∑ z : E × X, w z.1 *
      (if bad j z.1 then f z.1 z.2 else 0)^2) = 0) :
    ∀ e x, (if ∃ j ∈ closed, bad j e = true then 0 else f e x) = f e x := by
  classical
  intro e x
  by_cases he : ∃ j ∈ closed, bad j e = true
  · obtain ⟨j,hj,hbad⟩ := he
    have hz := partial_mask_zero w f (bad j) hw (h j hj) e x hbad
    simp [hz]
  · simp [he]

end PartialEncodedClosure

#print axioms partial_mask_zero
#print axioms simultaneous_mask_projection_exact



-- Cut86: exact dependency certificates on the full outside functions,
-- not merely current consumer rows or a numerical rank estimate.
section CoherentRank

theorem gram_kernel_exact {T X : Type*} [Fintype T] [Fintype X]
    (c : T → ℚ) (f : T → X → ℚ)
    (h : (∑ a, ∑ b, c a * c b * (∑ x, f a x * f b x)) = 0) :
    ∀ x, ∑ a, c a * f a x = 0 := by
  have hz : (∑ x, (1:ℚ) * (∑ a, c a * f a x)^2) = 0 := by
    simp only [one_mul]
    rw [conditional_residual_square c f, h]
  exact (weighted_residual_zero_iff (fun _ : X => (1:ℚ))
    (fun x => ∑ a, c a * f a x) (fun _ => by norm_num)).mp hz

theorem coherent_basis_transfer {T I E X : Type*}
    [Fintype T] [Fintype I]
    (v : T → E → ℚ) (f : T → X → ℚ)
    (g : I → X → ℚ) (c : I → T → ℚ)
    (h : ∀ a x, f a x = ∑ i, c i a * g i x) :
    ∀ e x, (∑ a, v a e * f a x) =
      ∑ i, (∑ a, c i a * v a e) * g i x := by
  intro e x
  simp only [h, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro a _
  ring

end CoherentRank

#print axioms gram_kernel_exact
#print axioms coherent_basis_transfer



-- Cut87: exact chart reuse and source-local signed split transfer.
-- The continuation inequalities refer to declared logical counters,
-- not to a proven ordinary-machine cost model.
section SharedCoherentAcquisition

theorem outside_gram_reuse {T X : Type*} [Fintype X]
    (f g : T → X → ℚ) (h : ∀ i x, f i x = g i x) (i j : T) :
    (∑ x, f i x * f j x) = ∑ x, g i x * g j x := by
  apply Finset.sum_congr rfl
  intro x _
  rw [h i x,h j x]

-- Parent restriction to two complementary normal cosets is exact,
-- including the original signed character on each coset.
theorem signed_parent_split (f : ℚ) (b : Bool) :
    f = (if b then f else 0) + (if b then 0 else f) := by
  cases b <;> simp

theorem local_coherent_transfer (v u w p l r s t : ℚ)
    (h : p = s*l + t*r) :
    v*p + u*l + w*r = (u+s*v)*l + (w+t*v)*r := by
  rw [h]
  ring

-- The same fraction-free pivot row update applies to every RHS.
-- This identity is not yet the full indexed bordered-minor proof.
theorem fraction_free_rhs_linear (p a u v x y c d : ℚ) :
    p*(c*u+d*v)-a*(c*x+d*y) =
      c*(p*u-a*x)+d*(p*v-a*y) := by ring

theorem continuation_admission_sound
    (paid reduced upper lower original : ℕ)
    (hred : reduced ≤ upper) (horig : lower ≤ original)
    (hadmit : paid+upper < lower) :
    paid+reduced < original := by omega

end SharedCoherentAcquisition

#print axioms outside_gram_reuse
#print axioms signed_parent_split
#print axioms local_coherent_transfer
#print axioms fraction_free_rhs_linear
#print axioms continuation_admission_sound



-- Cut88: a sparse rank-one witness must cover the entire original
-- flattening, including zero entries outside its Cartesian support.
section WitnessedActiveComponents

theorem active_factor_exact {I J : Type*}
    (f : I → J → ℚ) (u : I → ℚ) (v : J → ℚ)
    (inside : I → J → Prop)
    (hinside : ∀ i j, inside i j → f i j = u i * v j)
    (houtside : ∀ i j, ¬ inside i j → f i j = 0 ∧ u i * v j = 0) :
    ∀ i j, f i j = u i * v j := by
  classical
  intro i j
  by_cases h : inside i j
  · exact hinside i j h
  · exact (houtside i j h).1.trans (houtside i j h).2.symm

-- Retain coherent cross terms; factor each pairwise inner product,
-- not the square of a single independent-component probability.
theorem active_cross_gram_factor {I J : Type*} [Fintype I] [Fintype J]
    (a b : I → ℚ) (c d : J → ℚ) :
    (∑ z : I × J, (a z.1 * c z.2) * (b z.1 * d z.2)) =
      (∑ i, a i * b i) * (∑ j, c j * d j) := by
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

-- If the same outside and route charges are paid by both observers,
-- a strict active-side saving is a strict total saving.
theorem active_component_admission
    (paid reduced upper lower original common : ℕ)
    (hred : reduced ≤ upper) (horig : lower ≤ original)
    (h : paid+upper < lower) :
    paid+reduced+common < original+common := by omega

end WitnessedActiveComponents

#print axioms active_factor_exact
#print axioms active_cross_gram_factor
#print axioms active_component_admission

end DASHI.PathCylinderControlledCutExact
