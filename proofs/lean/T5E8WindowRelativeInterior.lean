import T5E8WindowThreeWay
import T5E8ModelSetCompleteness

/- Johl Brown / DASHI, ChatGPT-assisted.
   Consume original closed/strict/radial window owners. Classical
   relative interior and Elser–Sloane geometry retain credit.
   Source-written, not kernel-run. -/
namespace DASHI.T5E8WindowRelativeInterior
open DASHI.T5E8VoronoiRootCompleteness
open DASHI.T5E8LiteralWindow
open DASHI.T5E8WindowThreeWay
open scoped BigOperators
noncomputable section

abbrev InternalPlane := {y : R8 // internal y = y}
def planeWindow : Set InternalPlane := {y | Window y.1}

/-- The root norm supplies a uniform coordinate bound, independent of
the chosen root code or finite enumeration. -/
theorem root_coord (r : Z8) (hr : Root r) (i : Fin 8) :
    |(r i : ℝ)| ≤ 3 := by
  have b : r i * r i ≤ normZ r := by
    unfold normZ dotZ
    exact Finset.single_le_sum (fun j _ => mul_self_nonneg (r j)) (Finset.mem_univ i)
  rw [hr.2] at b
  have br : (r i : ℝ)*(r i : ℝ) ≤ 8 := by exact_mod_cast b
  apply abs_le.mpr
  constructor <;> nlinarith

theorem perturb_bound (e : R8) (r : Z8) (hr : Root r) (a : ℝ)
    (ha : 0 ≤ a) (h : ∀ i, |e i| ≤ a) :
    dot e (real r) ≤ 24*a := by
  unfold dot
  calc
    _ ≤ ∑ i : Fin 8, (a*3) := by
      apply Finset.sum_le_sum
      intro i hi
      calc
        _ ≤ |e i * (real r i)| := le_abs_self _
        _ = |e i| * |(r i : ℝ)| := by rw [abs_mul]; rfl
        _ ≤ a*3 := mul_le_mul (h i) (root_coord r hr i) (abs_nonneg _) ha
    _ = _ := by simp; ring

/-- Explicit neighbourhood radius for every actual strict lift.
The correction is internal, so it does not disturb the missing
physical lift. -/
theorem strict_coordinate_neighbourhood (y : R8) (hy : StrictWindow y) :
    ∃ a : ℝ, 0 < a ∧ ∀ z : R8, internal z = z →
      (∀ i, |z i-y i| < a) → Window z := by
  obtain ⟨u,δ,hδ,hu,hm⟩ := hy
  let a := δ/48
  refine ⟨a,by dsimp [a]; positivity,?_⟩
  intro z hz close
  have e : internal (z-y) = z-y := by
    rw [DASHI.T5E8ModelSetCompleteness.internal_sub,hz,← hu,internal_idem]
  refine ⟨u+(z-y),?_,?_⟩
  · intro r hr
    rw [dot_left_add,hr.2]
    have b := perturb_bound (z-y) r hr a (by dsimp [a]; positivity)
      (fun i => le_of_lt (close i))
    have c := hm r hr
    dsimp [a] at b
    norm_num
    linarith
  · rw [internal_add,hu,e]
    abel

theorem strict_mem_interior (y : InternalPlane) (h : StrictWindow y.1) :
    y ∈ interior planeWindow := by
  obtain ⟨a,ha,hclose⟩ := strict_coordinate_neighbourhood y.1 h
  rw [mem_interior_iff_mem_nhds,Metric.mem_nhds_iff]
  refine ⟨a,ha,?_⟩
  intro z hz
  apply hclose z.1 z.2
  have hd : dist z.1 y.1 < a := hz
  rw [dist_eq_norm] at hd
  intro i
  have hi := (pi_norm_lt_iff ha).mp hd i
  simpa [Real.norm_eq_abs] using hi

/-- A topological neighbourhood in the *internal plane* contains a
strictly larger radial point. The zero case uses the same formula,
since the zero point is already strictly feasible. -/
theorem interior_radial (y : InternalPlane) (h : y ∈ interior planeWindow) :
    RadialInterior y.1 := by
  rw [mem_interior_iff_mem_nhds,Metric.mem_nhds_iff] at h
  obtain ⟨ε,hε,hball⟩ := h
  let d : ℝ := ε/(2*(1+‖y.1‖))
  have hd : 0 < d := by dsimp [d]; positivity
  let z : InternalPlane := ⟨(1+d) • y.1, by rw [internal_smul,y.2]⟩
  have hdist : dist z y < ε := by
    change dist ((1+d) • y.1) y.1 < ε
    rw [dist_eq_norm,show (1+d) • y.1-y.1 = d • y.1 by
      rw [add_smul,one_smul]; abel,norm_smul,Real.norm_eq_abs,abs_of_pos hd]
    have hp : 0 < 2*(1+‖y.1‖) := by positivity
    dsimp [d]
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ hp).mpr
    nlinarith [norm_nonneg y.1]
  exact ⟨1+d,by linarith,hball hdist⟩

theorem strict_iff_relative_interior (y : InternalPlane) :
    StrictWindow y.1 ↔ y ∈ interior planeWindow :=
  ⟨strict_mem_interior y,fun h => radial_strict _ (interior_radial y h)⟩

theorem boundary_not_relative_interior (y : InternalPlane)
    (h : RadialBoundary y.1) : y ∉ interior planeWindow :=
  fun hi => h.2 (interior_radial y hi)

end
end DASHI.T5E8WindowRelativeInterior
