/-!
Degree-two action on the actual full binary Golay Leech chart.
Classical signed-permutation automorphisms of the Leech lattice; use the
explicit original B,N,G matrices, not an inference from a root shell.
Anthropic formal-math pinned 487d55985d80f85f6b749248c513ec43eae38336.
-/
import AnthropicLeechFiltrationExact
namespace DASHI.AnthropicLeechCyclotomicExact
open Matrix QL QL.ModuleLattices QL.P01
open DASHI.LeechGolayFullChartExact
open DASHI.AnthropicLeechFiltrationExact

def signedPermutation : Matrix (Fin 24) (Fin 24) ℤ :=
  !![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0;
  0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0;
  0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0;
  0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0;
  0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0;
  0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0;
  0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
  -1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]

def actionZ : Matrix (Fin 24) (Fin 24) ℤ :=
  !![1,2,0,0,3,1,1,4,3,4,3,4,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2,4,4;
  0,1,0,0,2,0,0,2,2,2,2,2,0,0,0,0,0,0,0,0,0,0,4,0;
  0,-1,0,0,-1,0,0,-1,-1,-1,-1,-2,0,0,0,0,0,0,0,0,0,0,-2,0;
  0,-1,-1,-1,-2,-1,0,-2,-2,-1,-2,-1,0,0,0,-2,0,0,0,0,0,0,-2,0;
  -1,-1,-1,0,-2,0,-1,-2,-2,-1,-1,-2,0,0,0,0,0,-2,0,0,0,0,-2,0;
  0,-1,0,0,-1,0,0,-1,-1,-2,-1,-1,0,0,0,0,0,0,0,0,0,0,-2,0;
  1,0,0,1,0,1,0,-1,-1,0,0,-1,0,0,0,0,0,0,0,2,0,0,-2,0;
  1,0,1,1,-1,1,1,-1,0,-1,-1,-1,0,2,0,0,0,0,0,0,0,0,-2,0;
  0,0,1,0,0,1,1,-1,-1,-1,0,0,0,0,0,0,0,0,0,0,2,0,-2,0;
  0,0,0,0,-1,1,0,-1,-1,-1,-1,-1,0,0,0,0,0,0,0,0,0,0,-2,0;
  0,0,0,1,0,1,1,-1,0,0,-1,0,0,0,0,0,2,0,0,0,0,0,-2,0;
  0,0,1,0,-1,0,0,-1,-1,-1,-1,-1,0,0,0,0,0,0,0,0,0,0,-2,0;
  0,0,-1,0,0,-2,-1,1,1,1,1,0,1,1,1,1,0,1,1,1,0,2,3,-2;
  -1,0,0,0,0,-1,-1,0,1,0,0,0,1,1,1,2,1,1,1,0,0,1,2,-2;
  -1,1,0,-1,3,-1,0,3,3,2,2,3,0,-1,0,1,0,1,-1,-1,0,0,5,0;
  0,2,0,0,3,-1,-1,4,3,3,3,3,0,-1,0,1,-1,1,0,0,-1,0,6,0;
  0,1,0,0,3,-1,0,4,4,3,2,3,0,0,0,1,0,1,0,-1,-1,0,6,0;
  -1,0,-1,-1,1,-2,-1,1,1,0,0,1,1,0,1,1,1,2,1,0,0,1,3,-2;
  -1,0,0,0,1,-1,-1,1,0,0,1,0,1,0,2,2,0,1,1,1,1,1,2,-2;
  0,0,1,0,1,-1,-1,1,1,0,1,0,1,1,1,2,0,2,1,1,1,1,2,-2;
  0,1,0,-1,2,-1,0,3,2,2,2,3,0,0,0,0,-1,1,0,-1,0,0,5,0;
  -2,-1,-1,-1,0,-3,-2,1,0,-1,0,-1,0,0,1,2,0,1,1,0,0,1,3,-2;
  0,0,-1,-1,2,-2,-1,3,2,2,2,2,0,-1,0,0,-1,1,0,0,-1,0,5,0;
  -4,2,-2,-3,8,-9,-5,11,9,6,7,7,3,0,4,7,0,7,3,0,0,4,22,-7]

set_option maxHeartbeats 0 in
theorem chart_action : basis8 * actionZ = signedPermutation * basis8 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [basis8, actionZ, signedPermutation, Matrix.mul_apply, Fin.sum_univ_succ]

set_option maxHeartbeats 0 in
theorem action_square : actionZ * actionZ = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [actionZ, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ]

set_option maxHeartbeats 0 in
theorem action_gram : actionZᵀ * gramMatrix * actionZ = gramMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [actionZ, gramMatrix, Matrix.mul_apply, Fin.sum_univ_succ]

theorem write_action (c : Z24) :
    write (actionZ *ᵥ c) = signedPermutation *ᵥ write c := by
  unfold write
  rw [mulVec_mulVec, chart_action, ← mulVec_mulVec]

theorem standard_action (u : Z24) (hu : standardMember u) :
    standardMember (signedPermutation *ᵥ u) := by
  have h := write_read u (standard_to_admitted u hu)
  rw [← h, ← write_action]
  exact write_standard _

def actionQ : Matrix (Fin 24) (Fin 24) ℚ := actionZ.map (Int.castRingHom ℚ)

noncomputable def leechModule2 : ModuleLattice where
  n := 2
  k := 12
  r := 24
  b := physicalBasis
  G := gramQ
  Z := actionQ
  pow_two := ⟨1, by decide⟩
  one_le := by decide
  rank := by decide
  isGram := physical_isGram
  integral := fun i j => ⟨actionZ i j, rfl⟩
  isometry := by
    have h := congrArg (fun M : Matrix (Fin 24) (Fin 24) ℤ =>
      M.map (Int.castRingHom ℚ)) action_gram
    simpa [actionQ, gramQ, Matrix.map_mul, Matrix.transpose_map] using h
  root := by
    have h := congrArg (fun M : Matrix (Fin 24) (Fin 24) ℤ =>
      M.map (Int.castRingHom ℚ)) action_square
    simpa [actionQ, pow_two, Matrix.map_mul] using h

theorem writtenChain_exact2 : IsWrittenFiltration leechModule2 writtenChain := by
  constructor
  · intro W hW
    obtain ⟨U, _, rfl⟩ := List.mem_map.mp hW
    exact isHNF_basisRows U
  · change leechModule2.HasFiltration writtenChain
    apply leechModule2.hasFiltration_iff.2
    change writtenChain.map (listSpan ℤ) = filtrationOf gramQ
    unfold writtenChain
    rw [map_listSpan_basisRows, leech_filtrationOf]

#print axioms chart_action
#print axioms standard_action
#print axioms leechModule2
#print axioms writtenChain_exact2
end DASHI.AnthropicLeechCyclotomicExact
