/-!
Same-object mathematical comparison with Anthropic PBC's public
formal-math/lattices, Apache-2.0, pinned
487d55985d80f85f6b749248c513ec43eae38336.
Use the upstream Lake environment with the DASHI E8 owner on its Lean
module path. Classical integral unimodular semistability and their
canonical filtration/HNF theorems are reused with attribution.
No solver, secret search, or new resource bound.
-/
import TetracodeE8FullLattice
import QL.P01.Decode.Trusted
import QL.P01.ExactNP
import QL.Named.Papers01Filtration

namespace DASHI.AnthropicE8ModuleFiltrationExact

open Matrix QL QL.Euclid QL.ModuleLattices QL.P01
open DASHI.TetracodeE8FullLattice
open scoped BigOperators

abbrev Ambient := EuclideanSpace ℝ (Fin 8)

-- Same physical basis as the existing doubled E8 chart.
noncomputable def physicalBasis (j : Fin 8) : Ambient :=
  WithLp.toLp 2 (fun i => (doubledBasis i j : ℝ) / 2)

theorem physical_gram :
    Matrix.gram ℝ physicalBasis = gramQ.map (fun x => (x : ℝ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.gram_apply, physicalBasis, PiLp.inner_apply,
      Fin.sum_univ_succ, doubledBasis, gramQ, gramMatrix]

theorem physical_independent : LinearIndependent ℝ physicalBasis := by
  apply Fintype.linearIndependent_iff.2
  intro c hc i
  have h0 := congrArg (fun v : Ambient => v (0 : Fin 8)) hc
  have h1 := congrArg (fun v : Ambient => v (1 : Fin 8)) hc
  have h2 := congrArg (fun v : Ambient => v (2 : Fin 8)) hc
  have h3 := congrArg (fun v : Ambient => v (3 : Fin 8)) hc
  have h4 := congrArg (fun v : Ambient => v (4 : Fin 8)) hc
  have h5 := congrArg (fun v : Ambient => v (5 : Fin 8)) hc
  have h6 := congrArg (fun v : Ambient => v (6 : Fin 8)) hc
  have h7 := congrArg (fun v : Ambient => v (7 : Fin 8)) hc
  norm_num [physicalBasis, doubledBasis, Fin.sum_univ_succ] at h0 h1 h2 h3 h4 h5 h6 h7
  fin_cases i <;> linarith only [h0,h1,h2,h3,h4,h5,h6,h7]

theorem physical_isGram : QL.IsGram gramQ physicalBasis :=
  ⟨physical_gram, physical_independent⟩

-- Literal upstream Definition 9.3, not a locally weakened substitute.
noncomputable def e8Module : ModuleLattice where
  n := 2
  k := 4
  r := 8
  b := physicalBasis
  G := gramQ
  Z := actionQ
  pow_two := ⟨1, by decide⟩
  one_le := by decide
  rank := by decide
  isGram := physical_isGram
  integral := actionQ_integral
  isometry := actionQ_isometry
  root := actionQ_root

theorem same_data : e8Module.data = (gramQ, actionQ) := rfl

-- Integer determinant computation is a closed proof obligation, not a
-- JS receipt imported as an axiom. Allow the kernel reduction to run.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gram_det : gramMatrix.det = 1 := by decide

theorem gramQ_det : gramQ.det = 1 := by
  change (gramMatrix.map (Int.castRingHom ℚ)).det = 1
  rw [← RingHom.map_det, gram_det]
  simp

-- General integral-Gram covolume lower bound, reusing the actual
-- upstream HNF/Gram constructor. This extends their unit-Gram argument
-- in QL.Algo.Lattice.Given.Sizes to the supplied integral Gram.
theorem integral_covol_sq_ge_one {r : ℕ}
    (G : Matrix (Fin r) (Fin r) ℤ)
    {b : Fin r → EuclideanSpace ℝ (Fin r)}
    (hb : QL.IsGram (G.map (Int.castRingHom ℚ)) b)
    (W : Submodule ℤ (Fin r → ℤ)) :
    1 ≤ covolume (latOf b W) ^ 2 := by
  have he : (gramOf (G.map (Int.castRingHom ℚ)) W).det =
      ((hnfOf W * G * (hnfOf W)ᵀ).det : ℤ) := by
    rw [Int.cast_det]
    congr 1
    rw [gramOf, rowsGram_eq]
    simp [Matrix.map_mul, Matrix.transpose_map]
  have hp := pow_pos (hb.isLat W).covol_pos 2
  rw [hb.covol_sq, he, Rat.cast_intCast] at hp ⊢
  exact_mod_cast hp

theorem full_covol_one : covolume (spannedLattice e8Module.b) = 1 := by
  have hs := physical_isGram.covol_top_sq
  rw [gramQ_det] at hs
  have hp := (physical_isGram.isLat ⊤).covol_pos
  have h : covolume (latOf physicalBasis ⊤) = 1 :=
    (sq_eq_sq₀ hp.le (by norm_num)).1 (by simpa using hs)
  change covolume (spannedLattice physicalBasis) = 1
  rw [lat_eq_latOf, h]

theorem e8_semistable : Semistable (spannedLattice e8Module.b) := by
  apply (e8Module.isLat.semistable_iff_forall e8Module.lattice_ne_bot).2
  intro W hW hne
  let U := W.comap (latticePoint e8Module.b)
  have hU : latOf e8Module.b U = W := by
    change (W.comap (latticePoint e8Module.b)).map (latticePoint e8Module.b) = W
    apply Submodule.map_comap_eq_self
    rw [← Submodule.map_top, ← latOf, ← lat_eq_latOf]
    exact hW
  have hs : 1 ≤ covolume W ^ 2 := by
    rw [← hU]
    exact integral_covol_sq_ge_one gramMatrix physical_isGram U
  have hwpos := (e8Module.isLat.mono hW).covol_pos
  have hw : 1 ≤ covolume W :=
    (sq_le_sq₀ (by norm_num) hwpos.le).1 (by simpa using hs)
  unfold normalizedDet
  rw [full_covol_one, Real.one_rpow]
  exact Real.one_le_rpow hw (by positivity)

-- Reuse their literal theorem that a semistable Gram has exactly the
-- zero and full stages. Do not invent a distinct filtration predicate.
theorem e8_filtrationOf :
    filtrationOf gramQ = [⊥, ⊤] := by
  apply (physical_isGram.semistable_iff).2
  rw [← lat_eq_latOf]
  exact e8_semistable

noncomputable def writtenChain : List (List (Fin 8 → ℤ)) :=
  ([⊥, ⊤] : List (Submodule ℤ (Fin 8 → ℤ))).map basisRows

theorem writtenChain_exact : IsWrittenFiltration e8Module writtenChain := by
  constructor
  · intro W hW
    obtain ⟨U, _, rfl⟩ := List.mem_map.mp hW
    exact isHNF_basisRows U
  · change e8Module.HasFiltration writtenChain
    apply e8Module.hasFiltration_iff.2
    change writtenChain.map (listSpan ℤ) = filtrationOf gramQ
    unfold writtenChain
    rw [map_listSpan_basisRows, e8_filtrationOf]

theorem same_input_has_canonical_output :
    ∃ Y, IsWrittenFiltration e8Module Y :=
  ⟨writtenChain, writtenChain_exact⟩

#print axioms physical_independent
#print axioms e8Module
#print axioms gram_det
#print axioms integral_covol_sq_ge_one
#print axioms e8_semistable
#print axioms writtenChain_exact

end DASHI.AnthropicE8ModuleFiltrationExact
