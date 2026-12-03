/-!
Anthropic P01 projected flag adapter. Classical Schur complement and slope
filtration; Anthropic formal-math/lattices, Apache-2.0, revision
487d55985d80f85f6b749248c513ec43eae38336, owns the actual predicates and
canonicality theorem. DASHI owns only this certificate-side composition.

The existing orthogonal-group route is retained. The new route accepts
projected quotient witnesses, without assuming integral orthogonal lifts.
Source-written; no native acceptance or hidden flag discovery asserted.
-/
import AnthropicScaledUnimodularFiltrationExact

namespace DASHI.AnthropicProjectedFlagExact

open Matrix QL QL.Euclid QL.ModuleLattices QL.P01

section Matrix
variable {m n : ℕ}

/-- The integral flag need not be orthogonally split. A rational solution
H * P = C is the projection-coordinate witness. -/
theorem cross_zero
    (H : Matrix (Fin m) (Fin m) ℚ)
    (C P : Matrix (Fin m) (Fin n) ℚ)
    (h : H * P = C) : C - H * P = 0 := by
  rw [h, sub_self]

/-- Expand the Gram of the projected complement, then cancel using the
same rational coordinate witness. No inverse or rounding is assumed. -/
theorem projected_gram
    (H : Matrix (Fin m) (Fin m) ℚ)
    (C P : Matrix (Fin m) (Fin n) ℚ)
    (D : Matrix (Fin n) (Fin n) ℚ)
    (h : H * P = C) :
    D - Pᵀ * C - Cᵀ * P + Pᵀ * H * P = D - Cᵀ * P := by
  rw [Matrix.mul_assoc Pᵀ H P, h]
  abel

end Matrix

section Chain
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F]

/-- Consume the actual projected Euclidean quotients in the existing
canonical-chain theorem. The quotient-identification and semistability
proofs are explicit obligations, not inferred from matrix checks. -/
theorem canonical_from_projected_groups
    {L : Submodule ℤ F} {Y N : ℕ → Submodule ℤ F} {s : ℕ}
    (hL : IsDiscreteLattice L)
    (sat : IsSaturatedChain L Y s)
    (q : ∀ i < s, quotientLattice (Y i) (Y (i+1)) = N i)
    (stable : ∀ i < s, Semistable (N i))
    (rise : ∀ i, i+1 < s → normalizedDet (N i) < normalizedDet (N (i+1))) :
    IsCanonical L Y s := by
  apply (isCanonical_iff_isStableChain hL).2
  exact { toIsSaturatedChain := sat
          semistable := fun i hi => (q i hi).symm ▸ stable i hi
          rises := fun i hi => by
            rw [q i (by omega), q (i+1) hi]
            exact rise i hi }

end Chain

#print axioms projected_gram
#print axioms canonical_from_projected_groups
end DASHI.AnthropicProjectedFlagExact
