import ShorCanonicalComplexCharacterExact
import ShorFiniteTicketMeasurementExact
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn

/-!
Same-table Born law -> actual cumulative real selector, using the
canonical Fin/ZMod equivalence. The real comparison is noncomputable.
No executable entropy or physical measurement claim. These two local
source modules must be on LEAN_PATH in the focused validation project.
-/
namespace DASHI.ShorBornCumulativeWeldExact
open scoped BigOperators
open MeasureTheory
open DASHI.ShorCanonicalComplexCharacterExact
open DASHI.ShorFiniteTicketMeasurementExact

noncomputable section
variable {Target : Type*} [Fintype Target]

def weights {N : ℕ+} (T : Matrix (ZMod N) Target ℂ) : List ℝ :=
  List.ofFn (fun i : Fin (N : ℕ) => probability T (ZMod.finEquiv N i))

theorem weights_nonnegative {N : ℕ+} (T : Matrix (ZMod N) Target ℂ)
    (h : 0 < totalMass T) : ∀ w ∈ weights T, 0 ≤ w := by
  intro w hw
  change w ∈ List.ofFn (fun i : Fin (N : ℕ) => probability T (ZMod.finEquiv N i)) at hw
  rw [List.mem_ofFn'] at hw
  obtain ⟨i, rfl⟩ := hw
  exact probabilityNonnegative T h _

theorem weights_normalized {N : ℕ+} (T : Matrix (ZMod N) Target ℂ)
    (h : 0 < totalMass T) : (weights T).sum = 1 := by
  unfold weights
  rw [Fin.sum_ofFn]
  calc
    _ = ∑ k : ZMod N, probability T k :=
      Fintype.sum_equiv (ZMod.finEquiv N).toEquiv _ _ (fun _ => rfl)
    _ = 1 := probabilityNormalized T h

theorem weights_length {N : ℕ+} (T : Matrix (ZMod N) Target ℂ) :
    (weights T).length = (N : ℕ) := by simp [weights]

theorem outcome_mass {N : ℕ+} (T : Matrix (ZMod N) Target ℂ)
    (h : 0 < totalMass T) (i : Fin (N : ℕ)) :
    uniformUnit {u | chooseReal (weights T) u = some i.val} =
      bornPMF T h (ZMod.finEquiv N i) := by
  have hi : i.val < (weights T).length := by rw [weights_length]; exact i.isLt
  rw [chooseReal_exact_mass (weights T) (weights_nonnegative T h)
      (weights_normalized T h) i.val hi, bornPMF_apply]
  simp [weights, List.getElem_ofFn]

theorem reachable_transformed_outcome_mass {N : ℕ+} (T : Matrix (ZMod N) Target ℂ)
    (h : 0 < totalMass T) (i : Fin (N : ℕ)) :
    uniformUnit {u | chooseReal (weights (transform N T)) u = some i.val} =
      ENNReal.ofReal (probability (transform N T) (ZMod.finEquiv N i)) := by
  have h' : 0 < totalMass (transform N T) := by rwa [totalMassPreserved]
  rw [← bornPMF_apply (transform N T) h']
  exact outcome_mass (transform N T) h' i

theorem no_refusal_on_unit {N : ℕ+} (T : Matrix (ZMod N) Target ℂ)
    (h : 0 < totalMass T) {u : ℝ} (hu : u ∈ Set.Ico (0:ℝ) 1) :
    ∃ i, chooseReal (weights T) u = some i :=
  normalized_no_refusal (weights T) (weights_nonnegative T h)
    (weights_normalized T h) hu

#print axioms weights_normalized
#print axioms outcome_mass
#print axioms reachable_transformed_outcome_mass
end
end DASHI.ShorBornCumulativeWeldExact
