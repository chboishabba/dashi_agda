import T5E8LiteralWindow
import Mathlib

/- Johl Brown / DASHI, ChatGPT-assisted. Original Elser–Sloane projected
   Voronoi cell and classical convex/LP geometry retain attribution.
   Formal receiver for the exact three-way certificate types; no assumption
   that all lattice stars avoid boundary. Source-written, not kernel-run. -/
namespace DASHI.T5E8WindowThreeWay
open DASHI.T5E8VoronoiRootCompleteness
open DASHI.T5E8LiteralWindow
open scoped BigOperators
noncomputable section

def StrictWindow (y : R8) : Prop :=
  ∃ u : R8, ∃ δ : ℝ, 0 < δ ∧ internal u = y ∧
    ∀ r : Z8, Root r → dot u (real r) ≤ 4 - δ

def RadialInterior (y : R8) : Prop :=
  ∃ a : ℝ, 1 < a ∧ Window (a • y)

def RadialBoundary (y : R8) : Prop :=
  Window y ∧ ¬ RadialInterior y

theorem strict_closed (y : R8) (hy : StrictWindow y) : Window y := by
  obtain ⟨u,δ,hδ,e,h⟩ := hy
  refine ⟨u,?_,e⟩
  intro r hr
  rw [hr.2]
  have b := h r hr
  norm_num
  linarith

theorem strict_radial (y : R8) (hy : StrictWindow y) : RadialInterior y := by
  obtain ⟨u,δ,hδ,e,h⟩ := hy
  let a : ℝ := 1 + δ/4
  have ha : 1 < a := by dsimp [a]; linarith
  refine ⟨a,ha,a • u,?_,?_⟩
  · intro r hr
    rw [dot_smul_left,hr.2]
    have b := mul_le_mul_of_nonneg_left (h r hr) (by linarith : 0 ≤ a)
    dsimp [a] at b ⊢
    norm_num
    nlinarith [sq_nonneg δ]
  · rw [internal_smul,e]

theorem radial_strict (y : R8) (hy : RadialInterior y) : StrictWindow y := by
  obtain ⟨a,ha,u,hu,e⟩ := hy
  have ap : 0 < a := by linarith
  have an : a ≠ 0 := ne_of_gt ap
  have hp : 0 < 1/a := one_div_pos.mpr ap
  have hl : 1/a < 1 := (div_lt_iff₀ ap).mpr (by linarith)
  refine ⟨(1/a) • u,4*(1-1/a),by linarith,?_,?_⟩
  · rw [internal_smul,e,smul_smul]
    have inv : (1/a)*a = 1 := by field_simp
    rw [inv,one_smul]
  · intro r hr
    rw [dot_smul_left]
    have b := hu r hr
    rw [hr.2] at b
    have br : dot u (real r) ≤ 4 := by norm_num at b; linarith
    have t := mul_le_mul_of_nonneg_left br hp.le
    linarith

theorem strict_iff_radial (y : R8) : StrictWindow y ↔ RadialInterior y :=
  ⟨strict_radial y,radial_strict y⟩

-- A positive-mass equality certificate excludes every radial extension.
-- The same existing strict Farkas receiver is reused, not replaced.
theorem support_boundary {n : ℕ} (y : R8) (hy : Window y)
    (r : Fin n → Z8) (w : Fin n → ℝ)
    (roots : ∀ j, Root (r j)) (nonneg : ∀ j, 0 ≤ w j)
    (mass : 0 < ∑ j, w j)
    (annihilate : K (∑ j, w j • real (r j)) =
      (-s) • (∑ j, w j • real (r j)))
    (tight : dot y (∑ j, w j • real (r j)) = 4 * ∑ j, w j) :
    RadialBoundary y := by
  refine ⟨hy,?_⟩
  rintro ⟨a,ha,hwin⟩
  have hp : 0 < 4 * ∑ j, w j := by positivity
  have hmul : 4 * (∑ j, w j) < a * (4 * ∑ j, w j) := by
    calc
      _ = 1 * (4 * ∑ j, w j) := by ring
      _ < _ := mul_lt_mul_of_pos_right ha hp
  have strict : 4 * (∑ j, w j) <
      dot (a • y) (∑ j, w j • real (r j)) := by
    rw [dot_smul_left,tight]
    exact hmul
  exact (farkas_reject (a • y) r w roots nonneg annihilate strict) hwin

theorem boundary_not_strict (y : R8) (h : RadialBoundary y) :
    ¬ StrictWindow y :=
  fun hs => h.2 (strict_radial y hs)

theorem outside_not_boundary (y : R8) (h : ¬ Window y) :
    ¬ RadialBoundary y :=
  fun hb => h hb.1

theorem outside_not_strict (y : R8) (h : ¬ Window y) :
    ¬ StrictWindow y :=
  fun hi => h (strict_closed y hi)

-- The exact receiver supplies one of these three forms. The finite
-- solver's termination and certificate production remain a separate
-- implementation correspondence, not an axiom of this formal consumer.
inductive Classification (y : R8) : Type where
  | interior (h : StrictWindow y)
  | boundary (h : RadialBoundary y)
  | outside (h : ¬ Window y)

def closedAccepted {y : R8} : Classification y → Bool
  | .interior _ => true
  | .boundary _ => true
  | .outside _ => false

def strictAccepted {y : R8} : Classification y → Bool
  | .interior _ => true
  | .boundary _ => false
  | .outside _ => false

theorem closed_iff {y : R8} (c : Classification y) :
    closedAccepted c = true ↔ Window y := by
  cases c with
  | interior h => simp [closedAccepted,strict_closed y h]
  | boundary h => simp [closedAccepted,h.1]
  | outside h => simp [closedAccepted,h]

theorem strict_iff {y : R8} (c : Classification y) :
    strictAccepted c = true ↔ StrictWindow y := by
  cases c with
  | interior h => simp [strictAccepted,h]
  | boundary h => simp [strictAccepted,boundary_not_strict y h]
  | outside h => simp [strictAccepted,outside_not_strict y h]

end
end DASHI.T5E8WindowThreeWay
