import T5E8VoronoiRootCompleteness
import Mathlib

/-!
Johl Brown / DASHI: actual Table-I complementary projection and
Voronoi-window certificate soundness. Reuses the recovered source
inflation and the existing finite LP audit; Elser/Sloane (1987),
classical E8 and Farkas certificates retain attribution.
Source-written; exact-head Lean acceptance outstanding.
-/
namespace DASHI.T5E8LiteralWindow
open DASHI.T5E8VoronoiRootCompleteness
open scoped BigOperators
noncomputable section

-- K = 2 S - I, where S is the original Table-I golden inflation.
-- Literal rows of T5E8ElserSloaneSourceChartExact.sourceTwiceInflation.
def K (x : R8) : R8 :=
  ![x 0+x 4+x 5+x 6+x 7,
    x 1-x 4+x 5+x 6-x 7,
    x 2-x 4-x 5+x 6+x 7,
    x 3-x 4+x 5-x 6+x 7,
    x 0-x 1-x 2-x 3-x 4,
    x 0+x 1-x 2+x 3-x 5,
    x 0+x 1+x 2-x 3-x 6,
    x 0-x 1+x 2+x 3-x 7]

theorem K_add (x y : R8) : K (x+y) = K x+K y := by
  funext i
  fin_cases i <;> simp [K] <;> ring

theorem K_smul (a : ℝ) (x : R8) : K (a • x) = a • K x := by
  funext i
  fin_cases i <;> simp [K] <;> ring

theorem K_square (x : R8) : K (K x) = (5 : ℝ) • x := by
  funext i
  fin_cases i <;> simp [K] <;> ring

theorem K_symmetric (x y : R8) : dot (K x) y = dot x (K y) := by
  simp [dot, Fin.sum_univ_succ, K]
  ring

def s : ℝ := Real.sqrt 5
theorem s_pos : 0 < s := by unfold s; positivity
theorem s_sq : s*s = 5 := by
  unfold s
  simpa [pow_two] using Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)

def physical (x : R8) : R8 := (1/2 : ℝ) • (x + (1/s) • K x)
def internal (x : R8) : R8 := (1/2 : ℝ) • (x - (1/s) • K x)
def inflate (x : R8) : R8 := (1/2 : ℝ) • (x+K x)

theorem K_sub (x y : R8) : K (x-y) = K x-K y := by
  funext i
  fin_cases i <;> simp [K] <;> ring

theorem internal_add (x y : R8) : internal (x+y) = internal x+internal y := by
  rw [internal,K_add]
  funext i
  simp [internal]
  ring

theorem internal_smul (a : ℝ) (x : R8) : internal (a • x) = a • internal x := by
  rw [internal,K_smul]
  funext i
  simp [internal]
  ring

theorem recombine (x : R8) : physical x + internal x = x := by
  funext i
  simp [physical,internal]
  ring

theorem K_physical (x : R8) : K (physical x) = s • physical x := by
  rw [physical,K_smul,K_add,K_smul,K_square]
  funext i
  simp [physical]
  have hn : s ≠ 0 := ne_of_gt s_pos
  field_simp [hn] <;> nlinarith [congrArg (fun t : ℝ => t * x i) s_sq]

theorem K_internal (x : R8) : K (internal x) = (-s) • internal x := by
  rw [internal,K_smul,K_sub,K_smul,K_square]
  funext i
  simp [internal]
  have hn : s ≠ 0 := ne_of_gt s_pos
  field_simp [hn] <;> nlinarith [congrArg (fun t : ℝ => t * x i) s_sq]

theorem internal_fixed (x : R8) (h : K x = (-s) • x) : internal x = x := by
  unfold internal
  rw [h]
  funext i
  simp
  field_simp [ne_of_gt s_pos]
  <;> ring

theorem internal_idem (x : R8) : internal (internal x) = internal x :=
  internal_fixed _ (K_internal x)

theorem physical_fixed (x : R8) (h : K x = s • x) : physical x = x := by
  unfold physical
  rw [h]
  funext i
  simp
  field_simp [ne_of_gt s_pos]
  <;> ring

theorem physical_idem (x : R8) : physical (physical x) = physical x :=
  physical_fixed _ (K_physical x)

theorem dot_smul_left (a : ℝ) (x y : R8) : dot (a • x) y = a*dot x y := by
  simp [dot,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem dot_smul_right (a : ℝ) (x y : R8) : dot x (a • y) = a*dot x y := by
  simp [dot,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem dot_left_add (x y z : R8) : dot (x+y) z = dot x z + dot y z := by
  simp [dot,add_mul,Finset.sum_add_distrib]

theorem orthogonal (x y : R8) : dot (physical x) (internal y) = 0 := by
  have h := K_symmetric (physical x) (internal y)
  rw [K_physical,K_internal,dot_smul_left,dot_smul_right] at h
  have hh : s * dot (physical x) (internal y) = 0 := by linarith
  exact (mul_eq_zero.mp hh).resolve_left (ne_of_gt s_pos)

theorem internal_inflate (x : R8) :
    internal (inflate x) = ((1-s)/2) • internal x := by
  rw [inflate,internal_smul,internal_add]
  have h : internal (K x) = (-s) • internal x := by
    unfold internal
    rw [K_square]
    funext i
    simp
    field_simp [ne_of_gt s_pos] <;> nlinarith [congrArg (fun t : ℝ => t * x i) s_sq]
  rw [h]
  funext i
  simp
  ring

-- Actual closed projected Voronoi membership, not a radial hull test.
def Window (y : R8) : Prop := ∃ u : R8, RootCell u ∧ internal u = y

theorem window_iff_original (y : R8) :
    Window y ↔ ∃ u : R8, Voronoi u ∧ internal u = y := by
  constructor
  · rintro ⟨u,h,e⟩
    exact ⟨u,(rootCell_iff_voronoi u).mp h,e⟩
  · rintro ⟨u,h,e⟩
    exact ⟨u,(rootCell_iff_voronoi u).mpr h,e⟩

theorem window_iff_finite (y : R8) :
    Window y ↔ ∃ u : R8, FiniteCell u ∧ internal u = y := by
  constructor
  · rintro ⟨u,h,e⟩
    exact ⟨u,(finiteCell_iff_rootCell u).mpr h,e⟩
  · rintro ⟨u,h,e⟩
    exact ⟨u,(finiteCell_iff_rootCell u).mp h,e⟩

theorem window_internal (y : R8) (h : Window y) : internal y = y := by
  obtain ⟨u,hu,rfl⟩ := h
  exact internal_idem u

theorem lattice_zero : Lattice (0 : Z8) := by simp [Lattice]
theorem root_neg {r : Z8} (hr : Root r) : Root (-r) := by
  constructor
  · simpa using lattice_sub lattice_zero hr.1
  · simpa [normZ,dotZ] using hr.2

theorem rootCell_abs (u : R8) (hu : RootCell u) (r : Z8) (hr : Root r) :
    |dot u (real r)| ≤ 4 := by
  have h := hu r hr
  have hn := hu (-r) (root_neg hr)
  have e : real (-r) = (-1 : ℝ) • real r := by
    funext i
    simp [real]
  rw [e,dot_smul_right,(root_neg hr).2] at hn
  rw [hr.2] at h
  apply abs_le.mpr
  constructor <;> linarith

theorem cell_scale (u : R8) (hu : RootCell u) (a : ℝ) (ha : |a| ≤ 1) :
    RootCell (a • u) := by
  intro r hr
  rw [dot_smul_left,hr.2]
  have b := rootCell_abs u hu r hr
  have m : |a * dot u (real r)| ≤ 4 := by
    rw [abs_mul]
    calc
      |a| * |dot u (real r)| ≤ 1 * 4 :=
        mul_le_mul ha b (abs_nonneg _) (by norm_num)
      _ = 4 := by ring
  have e := le_trans (le_abs_self (a * dot u (real r))) m
  linarith

theorem window_scale (y : R8) (hy : Window y) (a : ℝ) (ha : |a| ≤ 1) :
    Window (a • y) := by
  obtain ⟨u,hu,rfl⟩ := hy
  exact ⟨a • u,cell_scale u hu a ha,internal_smul a u⟩

theorem contraction : |(1-s)/2| ≤ 1 := by
  have h : 1 ≤ s := by nlinarith [s_pos,s_sq]
  have h' : s ≤ 3 := by nlinarith [s_pos,s_sq]
  apply abs_le.mpr
  constructor <;> linarith

theorem window_inflation (u : R8) (h : Window (internal u)) :
    Window (internal (inflate u)) := by
  rw [internal_inflate]
  exact window_scale _ h _ contraction

-- Sparse LP feasible witnesses and Farkas certificates in the same
-- ambient chart. A strict inequality is required for rejection;
-- exact equality must not be silently discarded at the boundary.
theorem dot_weighted {n : ℕ} (u : R8) (r : Fin n → Z8) (a : Fin n → ℝ) :
    dot u (∑ j, a j • real (r j)) = ∑ j, a j * dot u (real (r j)) := by
  classical
  unfold dot
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem farkas_reject {n : ℕ} (y : R8) (r : Fin n → Z8) (a : Fin n → ℝ)
    (roots : ∀ j, Root (r j)) (nonneg : ∀ j, 0 ≤ a j)
    (annihilate : K (∑ j, a j • real (r j)) =
       (-s) • (∑ j, a j • real (r j)))
    (strict : 4 * (∑ j, a j) < dot y (∑ j, a j • real (r j))) :
    ¬ Window y := by
  rintro ⟨u,hu,e⟩
  let normal : R8 := ∑ j, a j • real (r j)
  have fixed : internal normal = normal := internal_fixed normal annihilate
  have perp : dot (physical u) normal = 0 := by
    rw [← fixed]
    exact orthogonal u normal
  have total : dot u normal = dot y normal := by
    calc
      _ = dot (physical u + internal u) normal := by rw [recombine]
      _ = _ := by rw [dot_left_add,perp,e,zero_add]
  have bound : dot u normal ≤ 4 * ∑ j, a j := by
    change dot u (∑ j, a j • real (r j)) ≤ _
    rw [dot_weighted,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have h := hu (r j) (roots j)
    rw [(roots j).2] at h
    have b : dot u (real (r j)) ≤ 4 := by linarith
    calc
      _ ≤ a j * 4 := mul_le_mul_of_nonneg_left b (nonneg j)
      _ = _ := by ring
  rw [total] at bound
  exact (not_lt_of_ge bound) strict

end
end DASHI.T5E8LiteralWindow
