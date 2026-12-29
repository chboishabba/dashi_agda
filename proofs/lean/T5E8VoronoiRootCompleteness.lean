import Mathlib

/-!
Johl Brown / DASHI: exact completeness of the original E8 root-halfspace
receiver, on the doubled orthonormal Table-I chart used by
T5E8ElserSloaneSourceChartExact and check_e8_elser_sloane_window.cjs.
Classical E8 lattice and Voronoi geometry, Elser/Sloane (1987) retain credit.
No replacement window or new Machin/phase construction.
Source-written; kernel acceptance separate.
-/
namespace DASHI.T5E8VoronoiRootCompleteness
open scoped BigOperators

abbrev Z8 := Fin 8 → ℤ
abbrev R8 := Fin 8 → ℝ

def dotZ (x y : Z8) : ℤ := ∑ i, x i * y i
def dot (x y : R8) : ℝ := ∑ i, x i * y i
def normZ (x : Z8) : ℤ := dotZ x x
def real (x : Z8) : R8 := fun i => (x i : ℝ)

/-- Doubled D8 union its half-integral coset, in the literal source chart. -/
def Lattice (x : Z8) : Prop :=
  (∀ i, x i % 2 = x 0 % 2) ∧ 4 ∣ ∑ i, x i

def Root (r : Z8) : Prop := Lattice r ∧ normZ r = 8

theorem lattice_sub {x y : Z8} (hx : Lattice x) (hy : Lattice y) :
    Lattice (x-y) := by
  constructor
  · intro i
    change (x i-y i)%2 = (x 0-y 0)%2
    have a := hx.1 i
    have b := hy.1 i
    omega
  · simpa only [Pi.sub_apply, Finset.sum_sub_distrib] using dvd_sub hx.2 hy.2

theorem norm_nonneg (x : Z8) : 0 ≤ normZ x := by
  unfold normZ dotZ
  exact Finset.sum_nonneg (fun i hi => mul_self_nonneg _)

theorem norm_sub (x y : Z8) :
    normZ (x-y) = normZ x - 2 * dotZ x y + normZ y := by
  unfold normZ dotZ
  simp only [Pi.sub_apply]
  simp_rw [show ∀ a b : ℤ, (a-b)*(a-b) = a*a - 2*(a*b) + b*b by intros; ring]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]

theorem cast_dot (x y : Z8) : dot (real x) (real y) = (dotZ x y : ℝ) := by
  simp [dot, real, dotZ, Int.cast_sum, Int.cast_mul]

theorem dot_add (x y z : R8) : dot x (y+z) = dot x y + dot x z := by
  simp [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

def signedTwo (a : ℤ) : ℤ := if 0 ≤ a then 2 else -2

theorem signedTwo_cases (a : ℤ) : signedTwo a = 2 ∨ signedTwo a = -2 := by
  unfold signedTwo
  split <;> simp

theorem signedTwo_dot (a : ℤ) : a * signedTwo a = 2 * |a| := by
  unfold signedTwo
  split <;> rename_i h
  · rw [abs_of_nonneg h]; ring
  · rw [abs_of_neg (lt_of_not_ge h)]; ring

def spike (i : Fin 8) (a : ℤ) : Z8 := fun j => if j=i then a else 0

def pairRoot (x : Z8) (i j : Fin 8) : Z8 :=
  spike i (signedTwo (x i)) + spike j (signedTwo (x j))

theorem spike_sum (i : Fin 8) (a : ℤ) : (∑ k : Fin 8, spike i a k) = a := by
  simp [spike]

theorem spike_dot (x : Z8) (i : Fin 8) (a : ℤ) : dotZ x (spike i a) = x i*a := by
  classical
  simp [dotZ, spike, mul_ite]

theorem dotZ_add (x y z : Z8) : dotZ x (y+z) = dotZ x y + dotZ x z := by
  simp [dotZ, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem pairRoot_dot (x : Z8) (i j : Fin 8) :
    dotZ x (pairRoot x i j) = 2*(|x i|+|x j|) := by
  rw [pairRoot, dotZ_add, spike_dot, spike_dot, signedTwo_dot, signedTwo_dot]
  ring

theorem pairRoot_root (x : Z8) (i j : Fin 8) (h : i ≠ j) : Root (pairRoot x i j) := by
  obtain hi | hi := signedTwo_cases (x i) <;>
    obtain hj | hj := signedTwo_cases (x j)
  all_goals
    constructor
    · constructor
      · intro k
        simp only [pairRoot, Pi.add_apply, hi, hj, spike]
        by_cases hki : k=i <;> by_cases hkj : k=j <;>
          by_cases h0i : (0 : Fin 8)=i <;> by_cases h0j : (0 : Fin 8)=j <;>
          simp [hki,hkj,h0i,h0j]
      · simp only [pairRoot, Pi.add_apply, Finset.sum_add_distrib, spike_sum, hi, hj]
        decide
    · unfold normZ
      rw [pairRoot, dotZ_add, spike_dot, spike_dot]
      simp [Pi.add_apply, spike, h, Ne.symm h, hi, hj]

def other (i : Fin 8) : Fin 8 := if i=0 then 1 else 0

theorem other_ne (i : Fin 8) : other i ≠ i := by
  unfold other
  split <;> rename_i h
  · simp [h]
  · exact Ne.symm h

/-- The doubled E8 lattice admits a norm-decreasing root step at every
nonzero point. This supplies the missing infinite-to-240 reduction. -/
theorem root_step_shape (x : Z8) (hx : Lattice x) (hn : x ≠ 0) :
    ∃ r : Z8, Root r ∧ 8 ≤ dotZ x r ∧
      ((∃ i j : Fin 8, i ≠ j ∧ r = pairRoot x i j) ∨ ∀ i, |r i| = 1) := by
  classical
  by_cases hp : ∃ i j : Fin 8, i ≠ j ∧ 4 ≤ |x i|+|x j|
  · obtain ⟨i,j,hij,hab⟩ := hp
    exact ⟨pairRoot x i j, pairRoot_root x i j hij, by rw [pairRoot_dot]; omega,
      Or.inl ⟨i,j,hij,rfl⟩⟩
  push_neg at hp
  have pairSmall : ∀ i j : Fin 8, i ≠ j → |x i|+|x j| < 4 := hp
  have absSmall (i : Fin 8) : |x i| < 4 := by
    have h := pairSmall i (other i) (Ne.symm (other_ne i))
    have hn := abs_nonneg (x (other i))
    omega
  have coordSmall (i : Fin 8) : -4 < x i ∧ x i < 4 :=
    abs_lt.mp (absSmall i)
  by_cases even : x 0 % 2 = 0
  · have ev (i : Fin 8) : x i % 2 = 0 := (hx.1 i).trans even
    have nz : ∃ i : Fin 8, x i ≠ 0 := by
      by_contra h
      push_neg at h
      exact hn (funext h)
    obtain ⟨i,hi⟩ := nz
    have ai : 2 ≤ |x i| := by
      have h := ev i
      by_cases h' : 0 ≤ x i
      · rw [abs_of_nonneg h']; omega
      · rw [abs_of_neg (lt_of_not_ge h')]; omega
    have rest (j : Fin 8) (hij : j ≠ i) : x j = 0 := by
      have h := pairSmall i j (Ne.symm hij)
      have e := ev j
      by_cases h' : 0 ≤ x j
      · rw [abs_of_nonneg h'] at h; omega
      · rw [abs_of_neg (lt_of_not_ge h')] at h; omega
    have ex : x = spike i (x i) := by
      funext j
      by_cases h : j=i
      · simp [spike,h]
      · simp [spike,h,rest j h]
    have d : 4 ∣ x i := by
      have h := hx.2
      rw [ex, spike_sum] at h
      exact h
    have hs := coordSmall i
    omega
  · have odd (i : Fin 8) : x i % 2 = 1 := by
      have h := hx.1 i
      omega
    have absOne (i : Fin 8) : |x i| = 1 := by
      let j := other i
      have h := pairSmall i j (Ne.symm (other_ne i))
      have oi := odd i
      have oj := odd j
      have hj : 1 ≤ |x j| := by
        by_cases h' : 0 ≤ x j
        · rw [abs_of_nonneg h']; omega
        · rw [abs_of_neg (lt_of_not_ge h')]; omega
      by_cases h' : 0 ≤ x i
      · rw [abs_of_nonneg h'] at h ⊢; omega
      · rw [abs_of_neg (lt_of_not_ge h')] at h ⊢; omega
    have norm : normZ x = 8 := by
      unfold normZ dotZ
      have squares : ∀ i, x i*x i = 1 := by
        intro i
        have h := absOne i
        by_cases h' : 0 ≤ x i
        · rw [abs_of_nonneg h'] at h; rw [h]; norm_num
        · rw [abs_of_neg (lt_of_not_ge h')] at h
          have e : x i = -1 := by omega
          rw [e]; norm_num
      simp [squares]
    exact ⟨x, ⟨hx,norm⟩, by simpa [normZ] using le_of_eq norm.symm, Or.inr absOne⟩

theorem root_step (x : Z8) (hx : Lattice x) (hn : x ≠ 0) :
    ∃ r : Z8, Root r ∧ 8 ≤ dotZ x r := by
  obtain ⟨r,hr,hd,_⟩ := root_step_shape x hx hn
  exact ⟨r,hr,hd⟩

theorem norm_zero (x : Z8) (h : normZ x = 0) : x = 0 := by
  funext i
  have bound : x i*x i ≤ normZ x := by
    unfold normZ dotZ
    exact Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
  rw [h] at bound
  change x i = 0
  have hsq : x i * x i = 0 := le_antisymm bound (mul_self_nonneg _)
  exact (mul_eq_zero.mp hsq).elim id id

/-- No extra root directions beyond the two original source patterns. -/
theorem root_shape (x : Z8) (hx : Root x) :
    (∃ i j : Fin 8, i ≠ j ∧ x = pairRoot x i j) ∨ ∀ i, |x i| = 1 := by
  have hn : x ≠ 0 := by
    intro h
    have e := hx.2
    rw [h] at e
    simp [normZ,dotZ] at e
  obtain ⟨r,hr,hd,shape⟩ := root_step_shape x hx.1 hn
  have h : normZ (x-r) = 0 := by
    have n := norm_nonneg (x-r)
    rw [norm_sub,hx.2,hr.2] at n ⊢
    omega
  have e : x = r := sub_eq_zero.mp (norm_zero (x-r) h)
  rcases shape with ⟨i,j,hij,he⟩ | he
  · exact Or.inl ⟨i,j,hij,e.trans he⟩
  · exact Or.inr (fun i => by rw [e]; exact he i)


def RootCell (u : R8) : Prop :=
  ∀ r : Z8, Root r → 2 * dot u (real r) ≤ (normZ r : ℝ)

def Voronoi (u : R8) : Prop :=
  ∀ v : Z8, Lattice v → 2 * dot u (real v) ≤ (normZ v : ℝ)

/-- Infinite lattice inequalities are exactly the finite root inequalities. -/
theorem rootCell_iff_voronoi (u : R8) : RootCell u ↔ Voronoi u := by
  constructor
  · intro hu
    have claim : ∀ n : ℕ, ∀ v : Z8, Lattice v → (normZ v).toNat = n →
        2 * dot u (real v) ≤ (normZ v : ℝ) := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro v hv hn
        by_cases hz : v = 0
        · subst v
          simp [normZ, dotZ, dot, real]
        obtain ⟨r,hr,hd⟩ := root_step v hv hz
        let w := v-r
        have hw : Lattice w := lattice_sub hv hr.1
        have hnorm : normZ w = normZ v - 2*dotZ v r + 8 := by
          rw [show w = v-r by rfl, norm_sub, hr.2]
        have wn := norm_nonneg w
        have vn := norm_nonneg v
        have hs : (normZ w).toNat < n := by omega
        have bound := ih (normZ w).toNat hs w hw rfl
        have rb := hu r hr
        have he : real v = real w + real r := by
          funext i
          simp [real, w, Int.cast_sub]
        rw [he, dot_add]
        have hcast : (normZ w : ℝ) + (normZ r : ℝ) ≤ (normZ v : ℝ) := by
          exact_mod_cast (show normZ w + normZ r ≤ normZ v by rw [hnorm,hr.2]; omega)
        linarith
    intro v hv
    exact claim (normZ v).toNat v hv rfl
  · intro h r hr
    exact h r hr.1


-- Explicit finite source families: ordered distinct coordinate pairs
-- with two signs (duplicates harmless), and 8 sign bits with the
-- original even parity condition.
def pairCode (i j : Fin 8) (a b : Bool) : Z8 :=
  spike i (if a then 2 else -2) + spike j (if b then 2 else -2)

def halfCode (a : Fin 8 → Bool) : Z8 :=
  fun i => if a i then 1 else -1

theorem root_has_code (r : Z8) (hr : Root r) :
    (∃ i j : Fin 8, ∃ a b : Bool, i ≠ j ∧ r = pairCode i j a b) ∨
    (∃ a : Fin 8 → Bool, r = halfCode a) := by
  rcases root_shape r hr with ⟨i,j,hij,h⟩ | h
  · left
    refine ⟨i,j,decide (0 ≤ r i),decide (0 ≤ r j),hij,?_⟩
    exact h.trans (by simp [pairRoot,pairCode,signedTwo])
  · right
    refine ⟨fun i => decide (r i = 1),?_⟩
    funext i
    have e := h i
    by_cases h' : 0 ≤ r i
    · rw [abs_of_nonneg h'] at e
      simp [halfCode,e]
    · rw [abs_of_neg (lt_of_not_ge h')] at e
      have e' : r i = -1 := by omega
      simp [halfCode,e']

def FiniteCell (u : R8) : Prop :=
  (∀ (i j : Fin 8) (a b : Bool), i ≠ j → Root (pairCode i j a b) →
    2 * dot u (real (pairCode i j a b)) ≤ 8) ∧
  (∀ a : Fin 8 → Bool, Root (halfCode a) →
    2 * dot u (real (halfCode a)) ≤ 8)

theorem finiteCell_iff_rootCell (u : R8) : FiniteCell u ↔ RootCell u := by
  constructor
  · intro h r hr
    rw [hr.2]
    rcases root_has_code r hr with ⟨i,j,a,b,hij,rfl⟩ | ⟨a,rfl⟩
    · simpa using h.1 i j a b hij hr
    · simpa using h.2 a hr
  · intro h
    constructor
    · intro i j a b hij hr
      simpa [hr.2] using h (pairCode i j a b) hr
    · intro a hr
      simpa [hr.2] using h (halfCode a) hr

theorem finiteCell_iff_voronoi (u : R8) : FiniteCell u ↔ Voronoi u :=
  (finiteCell_iff_rootCell u).trans (rootCell_iff_voronoi u)

end DASHI.T5E8VoronoiRootCompleteness
