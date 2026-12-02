/-!
Reuse the original normalized cyclic DFT of sneed-and-feed/adelic-spectral-zeta,
revision 0c3e98c144796f99534f372b4aba977e6b76ee19,
formalization/MathlibUpstream/Analysis/DFT.lean.
Run in that pinned Lake environment (MathlibUpstream is a lean_lib).
No claim of importing a Lean theorem into the Agda kernel.
-/
import MathlibUpstream.Analysis.DFT

namespace DASHI.ShorPinnedDFTColumnEndpointExact
open Matrix Finset Complex
open scoped BigOperators

variable {N : ℕ+} (zeta : ℂ) (hzeta : IsPrimitiveRoot zeta N)
variable {Target : Type*} [Fintype Target]

-- Every target column is retained. Use the actual original source matrix.
noncomputable def transform (T : Matrix (ZMod N) Target ℂ) :=
  dftMatrix zeta hzeta * T

noncomputable def inverse (T : Matrix (ZMod N) Target ℂ) :=
  dftMatrix_star zeta hzeta * T

theorem inverse_forward (T : Matrix (ZMod N) Target ℂ) :
    inverse zeta hzeta (transform zeta hzeta T) = T := by
  unfold inverse transform
  rw [← Matrix.mul_assoc, dft_star_mul, Matrix.one_mul]

theorem forward_inverse (T : Matrix (ZMod N) Target ℂ) :
    transform zeta hzeta (inverse zeta hzeta T) = T := by
  unfold inverse transform
  rw [← Matrix.mul_assoc, dft_mul_star, Matrix.one_mul]

theorem source_star :
    (dftMatrix zeta hzeta)ᴴ = dftMatrix_star zeta hzeta := by
  rfl

-- Stronger than total norm: the complete target-column Gram is invariant.
theorem column_gram (T : Matrix (ZMod N) Target ℂ) :
    (transform zeta hzeta T)ᴴ * transform zeta hzeta T = Tᴴ * T := by
  unfold transform
  rw [Matrix.conjTranspose_mul, source_star]
  calc
    _ = Tᴴ * ((dftMatrix_star zeta hzeta * dftMatrix zeta hzeta) * T) := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [dft_star_mul, Matrix.one_mul]

theorem diagonal_weight (T : Matrix (ZMod N) Target ℂ) (j : Target) :
    (∑ k, star (transform zeta hzeta T k j) * transform zeta hzeta T k j) =
    ∑ k, star (T k j) * T k j := by
  have h := congrFun (congrFun (column_gram zeta hzeta T) j) j
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply] using h

theorem total_weight (T : Matrix (ZMod N) Target ℂ) :
    (∑ j, ∑ k, star (transform zeta hzeta T k j) * transform zeta hzeta T k j) =
    ∑ j, ∑ k, star (T k j) * T k j := by
  apply Finset.sum_congr rfl
  intro j _
  exact diagonal_weight zeta hzeta T j

-- The literal zero-character column has no zero entries.
theorem zero_column (k : ZMod N) :
    dftMatrix zeta hzeta k 0 = (1 / (Real.sqrt N : ℂ)) := by
  simp [dftMatrix, AddChar.map_zero_eq_one]

theorem zero_column_nonzero (k : ZMod N) :
    dftMatrix zeta hzeta k 0 ≠ 0 := by
  rw [zero_column]
  have h : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (by positivity)
  exact div_ne_zero one_ne_zero (by exact_mod_cast h.ne')

#print axioms inverse_forward
#print axioms column_gram
#print axioms total_weight
#print axioms zero_column_nonzero
end DASHI.ShorPinnedDFTColumnEndpointExact
