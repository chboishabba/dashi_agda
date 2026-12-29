/-!
Primitive prefixes of supplied integral bases. Uses the actual upstream
latOf, latticePoint, IsSaturated and stable-chain definitions; no discovery.
Anthropic formal-math pinned 487d55985d80f85f6b749248c513ec43eae38336.
-/
import AnthropicScaledUnimodularFiltrationExact

namespace DASHI.AnthropicIntegralPrefixExact
open Matrix QL QL.Euclid
open scoped BigOperators

section
variable {r : ℕ} {F : Type} [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (b : Fin r → F)

-- Literal coordinate subgroup: all coordinates outside I vanish.
def supportGroup (I : Set (Fin r)) : Submodule ℤ (Fin r → ℤ) where
  carrier := {z | ∀ j, j ∉ I → z j = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy j hj
    change x j + y j = 0
    rw [hx j hj, hy j hj]; simp
  smul_mem' := by
    intro a x hx j hj
    change a * x j = 0
    rw [hx j hj]; simp

def stage (I : Set (Fin r)) : Submodule ℤ F := latOf b (supportGroup I)

-- Recover coordinates by the actual independent basis. The map is only
-- needed on its span; arbitrary extension outside it is irrelevant.
theorem exists_coordinate_read (hb : LinearIndependent ℝ b) :
    ∃ f : F →ₗ[ℝ] (Fin r → ℝ),
      ∀ z : Fin r → ℤ, f (latticePoint b z) = fun j => (z j : ℝ) := by
  classical
  obtain ⟨f, hf⟩ := hb.exists_comp_eq (fun i : Fin r => Pi.single i (1 : ℝ))
  refine ⟨f, ?_⟩
  intro z
  funext j
  simp only [latticePoint_apply, map_sum, map_zsmul, Finset.sum_apply]
  simp [← Function.comp_apply (f := f) (g := b), hf, Pi.single_apply,
    Finset.sum_ite_eq', Finset.mem_univ]

theorem stage_saturated (hb : LinearIndependent ℝ b) (I : Set (Fin r)) :
    IsSaturated (stage b I) (latOf b ⊤) := by
  obtain ⟨f, hf⟩ := exists_coordinate_read b hb
  refine ⟨latOf_mono le_top, ?_⟩
  intro x hx hsp
  obtain ⟨z, _, rfl⟩ := hx
  refine ⟨z, ?_, rfl⟩
  intro j hj
  let readj : F →ₗ[ℝ] ℝ := (LinearMap.proj j).comp f
  have hker : linearSpan (stage b I) ≤ readj.ker := by
    apply Submodule.span_le.2
    rintro _ ⟨w, hw, rfl⟩
    change f (latticePoint b w) j = 0
    rw [hf]
    exact_mod_cast hw j hj
  have hzero := hker hsp
  change f (latticePoint b z) j = 0 at hzero
  rw [hf] at hzero
  exact_mod_cast hzero

-- No search for the direct-sum basis: the caller supplies the actual
-- reversible integer matrix U,V from the native certificate.
theorem full_lattice_transport (U V : Matrix (Fin r) (Fin r) ℤ)
    (huv : U * V = 1) :
    latOf (fun i => latticePoint b (Uᵀ i)) ⊤ = latOf b ⊤ := by
  rw [← latOf_map_vecMul]
  congr 1
  apply Submodule.eq_top_iff'.2
  intro z
  refine ⟨z ᵥ* Vᵀ, trivial, ?_⟩
  change (z ᵥ* Vᵀ) ᵥ* Uᵀ = z
  rw [vecMul_vecMul, ← Matrix.transpose_mul, huv, Matrix.transpose_one, vecMul_one]

-- HNF certificates are mutual row span witnesses, not mere equal rank.
theorem rowSpan_transport {a h : ℕ}
    (A : Matrix (Fin a) (Fin r) ℤ) (H : Matrix (Fin h) (Fin r) ℤ)
    (T : Matrix (Fin h) (Fin a) ℤ) (V : Matrix (Fin a) (Fin h) ℤ)
    (forward : T * A = H) (back : V * H = A) :
    latOf b (rowSpan A) = latOf b (rowSpan H) := by
  rw [latOf_rowSpan, latOf_rowSpan]
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · rintro _ ⟨i,rfl⟩
    have e : A i = V i ᵥ* H := by
      funext j
      simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct] using congrFun (congrFun back i) j |>.symm
    rw [e, ← latPoint_vecMul]
    rw [← latOf_top]
    exact ⟨V i, trivial, rfl⟩
  · rintro _ ⟨i,rfl⟩
    have e : H i = T i ᵥ* A := by
      funext j
      simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct] using congrFun (congrFun forward i) j |>.symm
    rw [e, ← latPoint_vecMul]
    rw [← latOf_top]
    exact ⟨T i, trivial, rfl⟩

end
#print axioms stage_saturated
#print axioms full_lattice_transport
#print axioms rowSpan_transport
end DASHI.AnthropicIntegralPrefixExact
