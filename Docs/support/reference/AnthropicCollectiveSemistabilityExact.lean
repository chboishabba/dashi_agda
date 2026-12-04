/-!
Collective semistability from actual canonical-term invariance.
Anthropic formal-math/lattices, Apache-2.0, revision
487d55985d80f85f6b749248c513ec43eae38336 owns the original canonical
filtration predicates and invariance theorem. Classical reflection
irreducibility supplies the finite certificate-side argument.

The graph-to-real-span and integral matrix-to-isometry bindings remain
separate proof obligations. No native kernel acceptance asserted.
-/
import QL.Lattice.Filtration.Canonical
import AnthropicProjectedFlagExact

namespace DASHI.AnthropicCollectiveSemistabilityExact
open QL QL.Euclid

section Canonical
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {X : Submodule ℤ F} {ι : Type}

/-- If a family of genuine lattice isometries has no nonzero proper
saturated common invariant sublattice, the actual first canonical term
is the entire lattice. No assumed semistability or filtration is used. -/
theorem semistable_of_collective_invariance
    (h : IsDiscreteLattice X) (h0 : X ≠ ⊥)
    (f : ι → F →ₗ[ℝ] F)
    (onto : ∀ i, linearImage (f i) X = X)
    (metric : ∀ i, ∀ x ∈ linearSpan X, ‖f i x‖ = ‖x‖)
    (only : ∀ W : Submodule ℤ F, IsSaturated W X → W ≠ ⊥ →
      (∀ i, linearImage (f i) W = W) → W = X) :
    Semistable X := by
  have d := isDestabilizing_term_one h h0
  have sat := (isCanonical_term h).isSat 1 (h.len_pos h0)
  have e : term h 1 = X :=
    only (term h 1) sat d.1.2.1
      (fun i => linearImage_term_eq h (f i) (onto i) (metric i) 1)
  rw [e] at d
  exact isDestabilizing_self_iff.mp d

end Canonical

section Reflection
variable {F : Type} [AddCommGroup F] [Module ℝ F]

/-- A real invariant span containing a vector and its nontrivial
reflection contains the reflection root. This is the graph propagation
step, not the whole graph-to-span induction. -/
theorem reflection_root_mem (W : Submodule ℝ F) (x root : F) (c : ℝ)
    (hx : x ∈ W) (hs : x - c • root ∈ W) (hc : c ≠ 0) :
    root ∈ W := by
  have hcr : c • root ∈ W := by
    have h := W.sub_mem hx hs
    have e : x - (x - c • root) = c • root := by abel
    rwa [e] at h
  have h := W.smul_mem c⁻¹ hcr
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h

end Reflection

#print axioms semistable_of_collective_invariance
#print axioms reflection_root_mem
end DASHI.AnthropicCollectiveSemistabilityExact
