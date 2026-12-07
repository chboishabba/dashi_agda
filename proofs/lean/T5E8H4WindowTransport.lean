import T5E8WindowRelativeInterior
import T5E8TableIWindowWeld

/- Johl Brown / DASHI. Transport of the ORIGINAL four paired H4
   reflection lifts through the literal Table-I chart. Classical H4,
   E8 and Elser–Sloane geometry retain attribution.
   Source-written; no kernel execution. -/
namespace DASHI.T5E8H4WindowTransport
open DASHI.T5E8VoronoiRootCompleteness
open DASHI.T5E8LiteralWindow
open DASHI.T5E8WindowThreeWay
open DASHI.T5E8TableIWindowWeld
noncomputable section

def latticeActor : Fin 4 → Z8 → Z8
  | 0, x => ![(-1) * x 0 + (1) * x 4, (-2) * x 0 + (1) * x 1 + (1) * x 4, (-2) * x 0 + (1) * x 2 + (1) * x 4, (-1) * x 0 + (1) * x 4 + (1) * x 7, (1) * x 4, (1) * x 5, (1) * x 6, (-1) * x 0 + (1) * x 3]
  | 1, x => ![(-1) * x 1 + (1) * x 5 + (1) * x 7, (-1) * x 0 + (-1) * x 1 + (1) * x 4 + (1) * x 5 + (1) * x 7, (-1) * x 0 + (-2) * x 1 + (1) * x 2 + (1) * x 4 + (1) * x 5 + (1) * x 7, (-1) * x 0 + (-1) * x 1 + (1) * x 3 + (1) * x 5 + (1) * x 7, (-1) * x 0 + (1) * x 5 + (1) * x 7, (1) * x 5, (1) * x 6, (-1) * x 1 + (1) * x 4 + (1) * x 7]
  | 2, x => ![(1) * x 1 + (-1) * x 5, (-1) * x 0 + (2) * x 1 + (-1) * x 5, (-2) * x 0 + (3) * x 1 + (1) * x 2 + (-1) * x 3 + (1) * x 4 + (-2) * x 5 + (-1) * x 7, (-2) * x 0 + (3) * x 1 + (1) * x 4 + (-2) * x 5 + (-1) * x 7, (-2) * x 0 + (2) * x 1 + (1) * x 4 + (-2) * x 5, (-2) * x 0 + (2) * x 1 + (-1) * x 5, (-1) * x 0 + (1) * x 1 + (-1) * x 5 + (1) * x 6, (-1) * x 0 + (2) * x 1 + (-1) * x 3 + (1) * x 4 + (-1) * x 5]
  | 3, x => ![(1) * x 0 + (1) * x 2 + (-1) * x 3 + (-1) * x 6 + (-1) * x 7, (1) * x 1 + (2) * x 2 + (-2) * x 3 + (-2) * x 6 + (-2) * x 7, (4) * x 2 + (-3) * x 3 + (-3) * x 6 + (-3) * x 7, (3) * x 2 + (-2) * x 3 + (-2) * x 6 + (-3) * x 7, (2) * x 2 + (-2) * x 3 + (1) * x 4 + (-2) * x 6 + (-2) * x 7, (1) * x 2 + (-1) * x 3 + (1) * x 5 + (-2) * x 6 + (-1) * x 7, (-1) * x 6, (2) * x 2 + (-2) * x 3 + (-1) * x 6 + (-1) * x 7]

def sourceActor : Fin 4 → R8 → R8
  | 0, x => ![((-1) * x 0 + (-1) * x 1 + (-1) * x 2 + (-1) * x 3 + (3) * x 4 + (-1) * x 5 + (-1) * x 6 + (-1) * x 7) / 4, ((-1) * x 0 + (3) * x 1 + (-1) * x 2 + (-1) * x 3 + (-1) * x 4 + (-1) * x 5 + (-1) * x 6 + (-1) * x 7) / 4, ((-1) * x 0 + (-1) * x 1 + (3) * x 2 + (-1) * x 3 + (-1) * x 4 + (-1) * x 5 + (-1) * x 6 + (-1) * x 7) / 4, ((-1) * x 0 + (-1) * x 1 + (-1) * x 2 + (3) * x 3 + (-1) * x 4 + (-1) * x 5 + (-1) * x 6 + (-1) * x 7) / 4, ((3) * x 0 + (-1) * x 1 + (-1) * x 2 + (-1) * x 3 + (-1) * x 4 + (-1) * x 5 + (-1) * x 6 + (-1) * x 7) / 4, ((-1) * x 0 + (-1) * x 1 + (-1) * x 2 + (-1) * x 3 + (-1) * x 4 + (3) * x 5 + (-1) * x 6 + (-1) * x 7) / 4, ((-1) * x 0 + (-1) * x 1 + (-1) * x 2 + (-1) * x 3 + (-1) * x 4 + (-1) * x 5 + (3) * x 6 + (-1) * x 7) / 4, ((-1) * x 0 + (-1) * x 1 + (-1) * x 2 + (-1) * x 3 + (-1) * x 4 + (-1) * x 5 + (-1) * x 6 + (3) * x 7) / 4]
  | 1, x => ![((-4) * x 1) / 4, ((-4) * x 0) / 4, ((4) * x 2) / 4, ((4) * x 3) / 4, ((4) * x 4) / 4, ((-4) * x 6) / 4, ((-4) * x 5) / 4, ((4) * x 7) / 4]
  | 2, x => ![((3) * x 0 + (-1) * x 1 + (1) * x 2 + (1) * x 3 + (-1) * x 4 + (-1) * x 5 + (1) * x 6 + (1) * x 7) / 4, ((-1) * x 0 + (3) * x 1 + (1) * x 2 + (1) * x 3 + (-1) * x 4 + (-1) * x 5 + (1) * x 6 + (1) * x 7) / 4, ((1) * x 0 + (1) * x 1 + (-1) * x 2 + (-1) * x 3 + (1) * x 4 + (1) * x 5 + (3) * x 6 + (-1) * x 7) / 4, ((1) * x 0 + (1) * x 1 + (-1) * x 2 + (3) * x 3 + (1) * x 4 + (1) * x 5 + (-1) * x 6 + (-1) * x 7) / 4, ((-1) * x 0 + (-1) * x 1 + (1) * x 2 + (1) * x 3 + (3) * x 4 + (-1) * x 5 + (1) * x 6 + (1) * x 7) / 4, ((-1) * x 0 + (-1) * x 1 + (1) * x 2 + (1) * x 3 + (-1) * x 4 + (3) * x 5 + (1) * x 6 + (1) * x 7) / 4, ((1) * x 0 + (1) * x 1 + (3) * x 2 + (-1) * x 3 + (1) * x 4 + (1) * x 5 + (-1) * x 6 + (-1) * x 7) / 4, ((1) * x 0 + (1) * x 1 + (-1) * x 2 + (-1) * x 3 + (1) * x 4 + (1) * x 5 + (-1) * x 6 + (3) * x 7) / 4]
  | 3, x => ![((2) * x 0 + (2) * x 1 + (2) * x 2 + (-2) * x 4) / 4, ((2) * x 0 + (2) * x 1 + (-2) * x 2 + (2) * x 4) / 4, ((2) * x 0 + (-2) * x 1 + (2) * x 2 + (2) * x 4) / 4, ((2) * x 3 + (2) * x 5 + (-2) * x 6 + (2) * x 7) / 4, ((-2) * x 0 + (2) * x 1 + (2) * x 2 + (2) * x 4) / 4, ((2) * x 3 + (2) * x 5 + (2) * x 6 + (-2) * x 7) / 4, ((-2) * x 3 + (2) * x 5 + (2) * x 6 + (2) * x 7) / 4, ((2) * x 3 + (-2) * x 5 + (2) * x 6 + (2) * x 7) / 4]

theorem source_involutive (g : Fin 4) (x : R8) : sourceActor g (sourceActor g x) = x := by
  fin_cases g <;> funext i <;> fin_cases i <;> simp [sourceActor] <;> ring

theorem source_orthogonal (g : Fin 4) (x y : R8) :
    dot (sourceActor g x) (sourceActor g y) = dot x y := by
  fin_cases g <;> simp [sourceActor,dot,Fin.sum_univ_succ] <;> ring

theorem source_add (g : Fin 4) (x y : R8) :
    sourceActor g (x+y) = sourceActor g x+sourceActor g y := by
  fin_cases g <;> funext i <;> fin_cases i <;> simp [sourceActor] <;> ring

theorem source_sub (g : Fin 4) (x y : R8) :
    sourceActor g (x-y) = sourceActor g x-sourceActor g y := by
  fin_cases g <;> funext i <;> fin_cases i <;> simp [sourceActor] <;> ring

theorem source_smul (g : Fin 4) (a : ℝ) (x : R8) :
    sourceActor g (a • x) = a • sourceActor g x := by
  fin_cases g <;> funext i <;> fin_cases i <;> simp [sourceActor] <;> ring

theorem source_commute (g : Fin 4) (x : R8) :
    sourceActor g (K x) = K (sourceActor g x) := by
  fin_cases g <;> funext i <;> fin_cases i <;> simp [sourceActor,K] <;> ring

theorem source_chart (g : Fin 4) (x : Z8) :
    sourceActor g (real (chart x)) = real (chart (latticeActor g x)) := by
  fin_cases g <;> funext i <;> fin_cases i <;> simp [sourceActor,latticeActor,chart,real] <;> push_cast <;> ring

theorem source_internal (g : Fin 4) (x : R8) :
    sourceActor g (internal x) = internal (sourceActor g x) := by
  unfold internal
  rw [source_smul,source_sub,source_smul,source_commute]

theorem source_physical (g : Fin 4) (x : R8) :
    sourceActor g (physical x) = physical (sourceActor g x) := by
  unfold physical
  rw [source_smul,source_add,source_smul,source_commute]

theorem source_root (g : Fin 4) (r : Z8) (hr : Root r) :
    ∃ t : Z8, Root t ∧ sourceActor g (real r) = real t := by
  obtain ⟨x,hx⟩ := (chart_image r).mp hr.1
  let t := chart (latticeActor g x)
  have e : sourceActor g (real r) = real t := by rw [← hx,source_chart]; rfl
  refine ⟨t,⟨chart_lattice _,?_⟩,e⟩
  have d := source_orthogonal g (real r) (real r)
  rw [e,cast_dot,cast_dot,← normZ,← normZ,hr.2] at d
  exact_mod_cast d

theorem cell_transport (g : Fin 4) (u : R8) (hu : RootCell u) :
    RootCell (sourceActor g u) := by
  intro r hr
  obtain ⟨t,ht,e⟩ := source_root g r hr
  have h := hu t ht
  have d := source_orthogonal g u (real t)
  rw [← e,source_involutive] at d
  rw [d,hr.2,← ht.2]
  exact h

theorem window_transport (g : Fin 4) (y : R8) (hy : Window y) :
    Window (sourceActor g y) := by
  obtain ⟨u,hu,rfl⟩ := hy
  exact ⟨sourceActor g u,cell_transport g u hu,(source_internal g u).symm⟩

theorem window_iff (g : Fin 4) (y : R8) :
    Window (sourceActor g y) ↔ Window y := by
  constructor
  · intro h
    simpa only [source_involutive] using window_transport g (sourceActor g y) h
  · exact window_transport g y

theorem strict_transport (g : Fin 4) (y : R8) (hy : StrictWindow y) :
    StrictWindow (sourceActor g y) := by
  obtain ⟨u,δ,hδ,e,h⟩ := hy
  refine ⟨sourceActor g u,δ,hδ,?_,?_⟩
  · rw [← source_internal,e]
  · intro r hr
    obtain ⟨t,ht,et⟩ := source_root g r hr
    have d := source_orthogonal g u (real t)
    rw [← et,source_involutive] at d
    rw [d]
    exact h t ht

theorem strict_iff (g : Fin 4) (y : R8) :
    StrictWindow (sourceActor g y) ↔ StrictWindow y := by
  constructor
  · intro h
    simpa only [source_involutive] using strict_transport g (sourceActor g y) h
  · exact strict_transport g y

theorem boundary_iff (g : Fin 4) (y : R8) :
    RadialBoundary (sourceActor g y) ↔ RadialBoundary y := by
  unfold RadialBoundary
  rw [window_iff,← strict_iff_radial,← strict_iff_radial,strict_iff]

theorem accepted_iff (g : Fin 4) (x : Z8) :
    Accepted (latticeActor g x) ↔ Accepted x := by
  unfold Accepted
  rw [← source_chart,← source_internal,window_iff]

-- All finite words in the four actual generators preserve both
-- boundary policies; no assumption about a chosen generic shift.
def wordActor : List (Fin 4) → R8 → R8
  | [],x => x
  | g::gs,x => sourceActor g (wordActor gs x)

theorem word_window (w : List (Fin 4)) (y : R8) :
    Window (wordActor w y) ↔ Window y := by
  induction w with
  | nil => rfl
  | cons g gs ih => exact (window_iff g _).trans ih

theorem word_strict (w : List (Fin 4)) (y : R8) :
    StrictWindow (wordActor w y) ↔ StrictWindow y := by
  induction w with
  | nil => rfl
  | cons g gs ih => exact (strict_iff g _).trans ih

end
end DASHI.T5E8H4WindowTransport
