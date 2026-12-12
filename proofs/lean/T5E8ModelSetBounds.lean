import T5E8ModelSetCompleteness
import T5E8WindowQuadraticCertificate

/- Johl Brown / DASHI, ChatGPT-assisted.
   Exact bounds on the original doubled Table-I geometry. The window
   radius and shifted finite enumeration consume existing root and
   projector owners. Classical lattice and model-set geometry retain credit.
   Source-written; kernel acceptance outstanding. -/
namespace DASHI.T5E8ModelSetBounds
open DASHI.T5E8VoronoiRootCompleteness
open DASHI.T5E8LiteralWindow
open DASHI.T5E8TableIWindowWeld
open DASHI.T5E8ModelSetCompleteness
open scoped BigOperators
noncomputable section

def sq (x : R8) : ℝ := dot x x

theorem sq_nonneg' (x : R8) : 0 ≤ sq x := by
  unfold sq dot
  exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i))

theorem dot_symm (x y : R8) : dot x y = dot y x := by
  unfold dot
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem sq_zero (x : R8) (h : sq x = 0) : x = 0 := by
  funext i
  have b : x i*x i ≤ sq x := by
    unfold sq dot
    exact Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
  rw [h] at b
  have e := le_antisymm b (mul_self_nonneg (x i))
  exact (mul_eq_zero.mp e).elim id id

theorem sq_add (x y : R8) : sq (x+y) = sq x+2*dot x y+sq y := by
  unfold sq
  rw [dot_left_add,dot_add,dot_add,dot_symm y x]
  ring

theorem sq_smul (a : ℝ) (x : R8) : sq (a • x) = a*a*sq x := by
  unfold sq
  rw [dot_smul_left,dot_smul_right]
  ring

theorem split_sq (x : R8) : sq x = sq (physical x)+sq (internal x) := by
  calc
    _ = sq (physical x+internal x) := by rw [recombine]
    _ = _ := by rw [sq_add,orthogonal]; ring

theorem internal_bound (x : R8) : sq (internal x) ≤ sq x := by
  rw [split_sq x]
  linarith [sq_nonneg' (physical x)]

local instance (r : Z8) : Decidable (Root r) := by unfold Root Lattice normZ dotZ; infer_instance

theorem pair_valid : ∀ i j : Fin 8, ∀ a b : Bool,
    i ≠ j → Root (pairCode i j a b) := by decide

theorem spike_read (u : R8) (i : Fin 8) (a : ℤ) :
    dot u (real (spike i a)) = u i*(a:ℝ) := by
  classical
  simp [dot,real,spike,mul_ite]

theorem pair_read (u : R8) (i j : Fin 8) (a b : Bool) :
    dot u (real (pairCode i j a b)) =
      u i*(if a then 2 else -2)+u j*(if b then 2 else -2) := by
  have e : real (pairCode i j a b) =
      real (spike i (if a then 2 else -2)) + real (spike j (if b then 2 else -2)) := by
    funext k
    simp [pairCode,real]
  rw [e,dot_add,spike_read,spike_read]
  cases a <;> cases b <;> norm_num

theorem pair_bound (u : R8) (h : RootCell u) (i j : Fin 8) (hij : i ≠ j) :
    |u i|+|u j| ≤ 2 := by
  by_cases a : 0 ≤ u i <;> by_cases b : 0 ≤ u j
  · have e := h (pairCode i j true true) (pair_valid i j true true hij)
    rw [(pair_valid i j true true hij).2,pair_read] at e
    simp at e
    rw [abs_of_nonneg a,abs_of_nonneg b]; linarith
  · have e := h (pairCode i j true false) (pair_valid i j true false hij)
    rw [(pair_valid i j true false hij).2,pair_read] at e
    simp at e
    rw [abs_of_nonneg a,abs_of_neg (lt_of_not_ge b)]; linarith
  · have e := h (pairCode i j false true) (pair_valid i j false true hij)
    rw [(pair_valid i j false true hij).2,pair_read] at e
    simp at e
    rw [abs_of_neg (lt_of_not_ge a),abs_of_nonneg b]; linarith
  · have e := h (pairCode i j false false) (pair_valid i j false false hij)
    rw [(pair_valid i j false false hij).2,pair_read] at e
    simp at e
    rw [abs_of_neg (lt_of_not_ge a),abs_of_neg (lt_of_not_ge b)]; linarith

theorem abs_square (a b : ℝ) (h : |a| ≤ b) : a*a ≤ b*b := by
  have hb := le_trans (abs_nonneg a) h
  have e := mul_le_mul h h (abs_nonneg a) hb
  simpa [← abs_mul,abs_of_nonneg (mul_self_nonneg a)] using e

/-- Exact radius of the bounding ball used by the original enumerator
(the actual window can be strictly smaller). -/
theorem rootCell_radius (u : R8) (h : RootCell u) : sq u ≤ 8 := by
  classical
  by_cases all : ∀ i : Fin 8, |u i| ≤ 1
  · unfold sq dot
    calc
      _ ≤ ∑ i : Fin 8, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro i hi
        simpa using abs_square (u i) 1 (all i)
      _ = _ := by norm_num
  · push_neg at all
    obtain ⟨i,hi⟩ := all
    let m := |u i|
    have hm : 1 ≤ m := hi.le
    have h2 : m ≤ 2 := by
      have e := pair_bound u h i (other i) (Ne.symm (other_ne i))
      have nn := abs_nonneg (u (other i))
      linarith
    have rest : ∀ j : Fin 8, j ≠ i → u j*u j ≤ (2-m)*(2-m) := by
      intro j hj
      apply abs_square
      have e := pair_bound u h i j (Ne.symm hj)
      linarith
    have hsum : (∑ j ∈ Finset.univ.erase i, u j*u j) ≤ 7*((2-m)*(2-m)) := by
      calc
        _ ≤ ∑ j ∈ Finset.univ.erase i, (2-m)*(2-m) := by
          apply Finset.sum_le_sum
          intro j hj
          exact rest j (Finset.mem_erase.mp hj).1
        _ = _ := by simp; ring
    have e : (∑ j ∈ Finset.univ.erase i, u j*u j) + u i*u i = sq u := by
      unfold sq dot
      exact Finset.sum_erase_add _ _ (Finset.mem_univ i)
    have mi : u i*u i = m*m := by
      dsimp [m]
      rw [← abs_mul,abs_of_nonneg (mul_self_nonneg _)]
    have p := mul_nonneg (show 0 ≤ m-1 by linarith) (show 0 ≤ 2-m by linarith)
    nlinarith

theorem window_radius (y : R8) (h : Window y) : sq y ≤ 8 := by
  obtain ⟨u,hu,rfl⟩ := h
  exact le_trans (internal_bound u) (rootCell_radius u hu)

-- Common infinitesimal shift: the four coefficients are precisely the
-- first four columns of the existing internal projector.
def shiftInput (t : ℝ) : R8 := ![t,t^2,t^3,t^4,0,0,0,0]
def shift (t : ℝ) : R8 := internal (shiftInput t)

theorem shift_bound (t : ℝ) (ht : 0 ≤ t) (hhalf : t ≤ 1/2) : sq (shift t) ≤ 1 := by
  apply le_trans (internal_bound (shiftInput t))
  have h1 : t ≤ 1 := by linarith
  have p2 : t^2 ≤ t := by
    nlinarith [mul_nonneg ht (show 0 ≤ 1-t by linarith)]
  have p3 : t^3 ≤ t^2 := by
    nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 1-t by linarith)]
  have p4 : t^4 ≤ t^3 := by
    nlinarith [mul_nonneg (pow_nonneg ht 3) (show 0 ≤ 1-t by linarith)]
  unfold sq dot
  simp [Fin.sum_univ_succ,shiftInput]
  have bounds : ∀ a : ℝ, 0 ≤ a → a ≤ 1/2 → a*a ≤ 1/4 := by
    intro a ha hb
    nlinarith [mul_nonneg ha (show 0 ≤ 1/2-a by linarith)]
  linarith [bounds t ht hhalf,bounds (t^2) (by positivity) (by linarith),
    bounds (t^3) (by positivity) (by linarith),bounds (t^4) (by positivity) (by linarith)]

/-- Weighted square inequality avoids any approximate norm computation. -/
theorem weighted_difference (x y : R8) : 3*sq (x-y) ≤ 4*sq x+12*sq y := by
  unfold sq dot
  simp only [Pi.sub_apply,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  nlinarith [sq_nonneg (x i+3*y i)]

theorem shifted_star_bound (y : R8) (t : ℝ) (ht : 0 ≤ t) (hh : t ≤ 1/2)
    (h : Window (y+shift t)) : sq y ≤ 16 := by
  have e := weighted_difference (y+shift t) (shift t)
  rw [add_sub_cancel_right] at e
  linarith [window_radius _ h,shift_bound t ht hh]

theorem sphere_envelope (x center : R8) (hc : physical center = center)
    (R2 : ℝ) (hp : sq (physical x-center) ≤ R2)
    (hi : sq (internal x) ≤ 16) : sq (x-center) ≤ R2+16 := by
  have e : physical x-center+internal x = x-center := by
    rw [show physical x-center+internal x = physical x+internal x-center by abel,recombine]
  have hz : dot (physical x-center) (internal x) = 0 := by
    rw [← hc]
    have e' : physical x-physical center = physical (x-center) :=
      (physical_sub x center).symm
    rw [e']
    exact orthogonal _ _
  rw [← e,sq_add,hz]
  linarith

theorem shifted_enumeration_envelope (x center : R8) (hc : physical center = center)
    (R2 t : ℝ) (hp : sq (physical x-center) ≤ R2)
    (ht : 0 ≤ t) (hh : t ≤ 1/2)
    (h : Window (internal x+shift t)) :
    sq (x-center) ≤ R2+16 :=
  sphere_envelope x center hc R2 hp (shifted_star_bound _ t ht hh h)

end
end DASHI.T5E8ModelSetBounds
