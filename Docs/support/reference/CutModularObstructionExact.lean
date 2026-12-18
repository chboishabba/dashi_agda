import Mathlib

/-! Reference cross-check for §136, alongside the native Agda owner.
    Finite-field rejection is necessary, not sufficient, for Boolean feasibility. -/
namespace DASHI.CutModularObstructionExact

theorem combinationSound {R : Type*} [Fintype R] {p : ℕ}
    (w lhs rhs : R → ZMod p) (h : ∀ i, lhs i = rhs i) :
    (∑ i, w i * lhs i) = ∑ i, w i * rhs i := by
  simp only [h]

theorem projectedReject {X : Type*} {p : ℕ}
    (Valid Holds : X → Prop) (evaluate : X → ZMod p)
    (rhs fixed : ZMod p)
    (consequence : ∀ x, Valid x → evaluate x = rhs)
    (retained : ∀ x, Valid x → Holds x → evaluate x = fixed)
    (different : fixed ≠ rhs) :
    ∀ x, Valid x → Holds x → False := by
  intro x hv hh
  exact different ((retained x hv hh).symm.trans (consequence x hv))

theorem selectorF3 (a x₁ x₂ x₃ x₄ : ZMod 3)
    (h₁ : a + x₂ + x₃ + x₄ = 1)
    (h₂ : a + x₁ + x₃ + x₄ = 1)
    (h₃ : a + x₁ + x₂ + x₄ = 1)
    (h₄ : a + x₁ + x₂ + x₃ = 1) : a = 1 := by
  linear_combination h₁ + h₂ + h₃ + h₄

theorem newlyContained {V : Type*} [DecidableEq V]
    (C P : Finset V) (v : V)
    (clean : ¬ C ⊆ P) (hit : C ⊆ insert v P) : v ∈ C := by
  by_contra absent
  apply clean
  intro w hw
  rcases Finset.mem_insert.mp (hit hw) with eq | old
  · subst w
    exact False.elim (absent hw)
  · exact old

theorem extensionClean {G V : Type*} [DecidableEq V]
    (active : G → Finset (Finset V)) (g : G) (P : Finset V) (v : V)
    (clean : ∀ C ∈ active g, ¬ C ⊆ P)
    (posting : ∀ C ∈ active g, v ∈ C → ¬ C ⊆ insert v P) :
    ∀ C ∈ active g, ¬ C ⊆ insert v P := by
  intro C hC hit
  exact posting C hC (newlyContained C P v (clean C hC) hit) hit


-- §137: new matches are confined to the coordinate posting and the
-- active publication difference; retirement introduces no candidate.
theorem publicationCandidate {V : Type*} [DecidableEq V]
    (old current : Finset (Finset V)) (P C : Finset V) (v : V)
    (clean : ∀ D ∈ old, ¬ D ⊆ P)
    (active : C ∈ current) (hit : C ⊆ insert v P) :
    v ∈ C ∨ C ∈ current \ old := by
  classical
  by_cases prev : C ∈ old
  · exact Or.inl (newlyContained C P v (clean C prev) hit)
  · exact Or.inr (Finset.mem_sdiff.mpr ⟨active, prev⟩)

theorem publicationExtensionClean {V : Type*} [DecidableEq V]
    (old current : Finset (Finset V)) (P : Finset V) (v : V)
    (clean : ∀ C ∈ old, ¬ C ⊆ P)
    (posting : ∀ C ∈ current, v ∈ C → ¬ C ⊆ insert v P)
    (journal : ∀ C ∈ current \ old, ¬ C ⊆ insert v P) :
    ∀ C ∈ current, ¬ C ⊆ insert v P := by
  intro C active hit
  rcases publicationCandidate old current P C v clean active hit with coord | fresh
  · exact posting C active coord hit
  · exact journal C fresh hit

theorem retirementClean {V : Type*} [DecidableEq V]
    (old current : Finset (Finset V)) (P : Finset V)
    (clean : ∀ C ∈ old, ¬ C ⊆ P) (survives : current ⊆ old) :
    ∀ C ∈ current, ¬ C ⊆ P := by
  intro C hC
  exact clean C (survives hC)

-- Sparse support containment is exactly blockwise containment; empty
-- blocks impose no condition. No bound on the number of blocks is used.
theorem blockwiseContainment {V W : Type*} (block : V → W)
    (C P : Set V) :
    C ⊆ P ↔ ∀ w : W, ∀ x ∈ C, block x = w → x ∈ P := by
  constructor
  · intro h w x hx _
    exact h hx
  · intro h x hx
    exact h (block x) x hx rfl

end DASHI.CutModularObstructionExact
