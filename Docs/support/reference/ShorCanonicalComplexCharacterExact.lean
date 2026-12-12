import MathlibUpstream.Analysis.DFT
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.Complex.BigOperators
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Data.ENNReal.BigOperators

/-!
Concrete positive-dimension endpoint for the original upstream normalized DFT.
Pinned upstream sneed-and-feed/adelic-spectral-zeta 0c3e98c144796f99534f372b4aba977e6b76ee19;
Mathlib 20bc12820422504f9e52ee6caebf8182a9015336.
This inhabits the scalar witnesses on Lean's actual complex carrier.
It does not assert that a Lean proof is an Agda equality.
-/
namespace DASHI.ShorCanonicalComplexCharacterExact
open Matrix Finset Complex
open scoped BigOperators

noncomputable def root (N : ℕ+) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (N : ℂ))

theorem rootPrimitive (N : ℕ+) : IsPrimitiveRoot (root N) (N : ℕ) := by
  unfold root
  exact Complex.isPrimitiveRoot_exp (N : ℕ) N.ne_zero

noncomputable def character (N : ℕ+) (x : ZMod N) : ℂ :=
  zmodChar_C (root N) (rootPrimitive N) x

noncomputable def alpha (N : ℕ+) : ℂ := 1 / (Real.sqrt N : ℂ)

theorem alphaReal (N : ℕ+) : star (alpha N) = alpha N := by
  simp [alpha]

theorem alphaNonzero (N : ℕ+) : alpha N ≠ 0 := by
  unfold alpha
  have h : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (by positivity)
  exact div_ne_zero one_ne_zero (by exact_mod_cast h.ne')

theorem alphaSquared (N : ℕ+) : alpha N ^ 2 = 1 / (N : ℂ) := by
  have hs : (Real.sqrt N : ℂ) ^ 2 = (N : ℂ) := by
    norm_cast
    exact Real.sq_sqrt (by positivity)
  rw [alpha, div_pow, one_pow, hs]

theorem normalizedTrivial (N : ℕ+) :
    (alpha N * alpha N) * (∑ _ : ZMod N, (1 : ℂ)) = 1 := by
  rw [← pow_two, alphaSquared]
  simp only [sum_const, nsmul_eq_mul, ZMod.card, mul_one]
  rw [one_div, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr N.ne_zero)]

theorem characterZero (N : ℕ+) : character N 0 = 1 := by
  simp [character, AddChar.map_zero_eq_one]

theorem characterAdd (N : ℕ+) (x y : ZMod N) :
    character N (x + y) = character N x * character N y := by
  exact AddChar.map_add_eq_mul _ _ _

theorem characterStar (N : ℕ+) (x : ZMod N) :
    star (character N x) = character N (-x) :=
  char_star (root N) (rootPrimitive N) x

theorem characterPower (N : ℕ+) (x k : ZMod N) :
    character N (x * k) = character N x ^ k.val := by
  change AddChar.zmodChar N (rootPrimitive N).pow_eq_one (x * k) =
    (AddChar.zmodChar N (rootPrimitive N).pow_eq_one x) ^ k.val
  rw [AddChar.zmodChar_apply, AddChar.zmodChar_apply, ZMod.val_mul, ← pow_mul]
  exact (pow_eq_pow_mod (x.val * k.val) (rootPrimitive N).pow_eq_one).symm

theorem characterCloses (N : ℕ+) (x : ZMod N) :
    character N x ^ (N : ℕ) = 1 := by
  change (AddChar.zmodChar N (rootPrimitive N).pow_eq_one x) ^ (N : ℕ) = 1
  rw [AddChar.zmodChar_apply, ← pow_mul, Nat.mul_comm, pow_mul,
    (rootPrimitive N).pow_eq_one, one_pow]

theorem characterApart (N : ℕ+) (x : ZMod N) (hx : x ≠ 0) :
    character N x ≠ 1 := by
  change root N ^ x.val ≠ 1
  exact (rootPrimitive N).pow_ne_one_of_pos_of_lt
    (fun h => hx ((ZMod.val_eq_zero x).1 h)) (ZMod.val_lt x)

-- The exact Cut 41 inverse-difference witness, not a supplied
-- orthogonality or DFT-inversion premise.
noncomputable def differenceInverse (N : ℕ+) (x : ZMod N) : ℂ :=
  (character N x - 1)⁻¹

theorem differenceWitness (N : ℕ+) (x : ZMod N) (hx : x ≠ 0) :
    differenceInverse N x * character N x = differenceInverse N x + 1 := by
  have hn : character N x - 1 ≠ 0 := sub_ne_zero.mpr (characterApart N x hx)
  unfold differenceInverse
  calc
    _ = (character N x - 1)⁻¹ * ((character N x - 1) + 1) := by ring
    _ = 1 + (character N x - 1)⁻¹ := by
      rw [mul_add, inv_mul_cancel₀ hn, mul_one]
    _ = _ := add_comm _ _

-- Both raw pair orientations agree with the actual upstream character.
theorem leftPairPower (N : ℕ+) (i j k : ZMod N) :
    star (character N (k * i)) * character N (k * j) =
      character N (j - i) ^ k.val := by
  rw [characterStar, ← characterAdd, ← characterPower]
  congr 1
  ring

theorem rightPairPower (N : ℕ+) (i j k : ZMod N) :
    character N (i * k) * star (character N (j * k)) =
      character N (i - j) ^ k.val := by
  rw [characterStar, ← characterAdd, ← characterPower]
  congr 1
  ring

theorem leftDiagonal (N : ℕ+) (i k : ZMod N) :
    star (character N (k * i)) * character N (k * i) = 1 := by
  rw [leftPairPower, sub_self, characterZero, one_pow]

theorem rightDiagonal (N : ℕ+) (i k : ZMod N) :
    character N (i * k) * star (character N (i * k)) = 1 := by
  rw [rightPairPower, sub_self, characterZero, one_pow]

-- The source matrix has the same coefficient and normalization, with
-- no new choice of Fourier convention or of primitive root.
theorem literalEntry (N : ℕ+) (i j : ZMod N) :
    dftMatrix (root N) (rootPrimitive N) i j =
      alpha N * character N (i * j) := rfl

theorem literalInverseEntry (N : ℕ+) (i j : ZMod N) :
    dftMatrix_star (root N) (rootPrimitive N) i j =
      alpha N * star (character N (j * i)) := by
  change star (alpha N * character N (j * i)) = _
  rw [star_mul', alphaReal]

theorem canonicalLeft (N : ℕ+) :
    dftMatrix_star (root N) (rootPrimitive N) *
      dftMatrix (root N) (rootPrimitive N) = 1 :=
  dft_star_mul _ _

theorem canonicalRight (N : ℕ+) :
    dftMatrix (root N) (rootPrimitive N) *
      dftMatrix_star (root N) (rootPrimitive N) = 1 :=
  dft_mul_star _ _

-- The scalar cancellation assumptions used by Agda are actual laws
-- on this same Lean carrier, not new axioms.
theorem additiveCancellation (a b c : ℂ) (h : a + b = a + c) : b = c :=
  add_left_cancel h

#print axioms rootPrimitive
#print axioms normalizedTrivial
#print axioms differenceWitness
#print axioms leftPairPower
#print axioms canonicalLeft


-- Instantiate the existing finite Born weight semantics on the same
-- original matrix state. This is a mathematical probability law,
-- not an implementation of physical or random sampling.
section Born
variable {Target : Type*} [Fintype Target]

noncomputable def transform (N : ℕ+) (T : Matrix (ZMod N) Target ℂ) :
    Matrix (ZMod N) Target ℂ :=
  dftMatrix (root N) (rootPrimitive N) * T

noncomputable def rowMass {N : ℕ+} (T : Matrix (ZMod N) Target ℂ) (i : ZMod N) : ℝ :=
  ∑ j, Complex.normSq (T i j)

noncomputable def totalMass {N : ℕ+} (T : Matrix (ZMod N) Target ℂ) : ℝ :=
  ∑ i, rowMass T i

noncomputable def probability {N : ℕ+} (T : Matrix (ZMod N) Target ℂ) (i : ZMod N) : ℝ :=
  rowMass T i / totalMass T

theorem rowMassNonnegative {N : ℕ+} (T : Matrix (ZMod N) Target ℂ) (i : ZMod N) :
    0 ≤ rowMass T i := by
  unfold rowMass
  exact Finset.sum_nonneg (fun j _ => Complex.normSq_nonneg (T i j))

theorem probabilityNonnegative {N : ℕ+} (T : Matrix (ZMod N) Target ℂ)
    (h : 0 < totalMass T) (i : ZMod N) : 0 ≤ probability T i :=
  div_nonneg (rowMassNonnegative T i) h.le

theorem probabilityNormalized {N : ℕ+} (T : Matrix (ZMod N) Target ℂ)
    (h : 0 < totalMass T) : (∑ i, probability T i) = 1 := by
  unfold probability
  rw [← Finset.sum_div]
  exact div_self h.ne'

theorem starMulReal (z : ℂ) : (star z * z).re = Complex.normSq z := by
  rw [mul_comm]
  change (z * Complex.conj z).re = _
  rw [Complex.mul_conj]
  rfl

theorem gram (N : ℕ+) (T : Matrix (ZMod N) Target ℂ) :
    (transform N T)ᴴ * transform N T = Tᴴ * T := by
  unfold transform
  rw [Matrix.conjTranspose_mul]
  change (Tᴴ * dftMatrix_star (root N) (rootPrimitive N)) *
    (dftMatrix (root N) (rootPrimitive N) * T) = _
  calc
    _ = Tᴴ * ((dftMatrix_star (root N) (rootPrimitive N) *
      dftMatrix (root N) (rootPrimitive N)) * T) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [canonicalLeft, Matrix.one_mul]

theorem columnMass (N : ℕ+) (T : Matrix (ZMod N) Target ℂ) (j : Target) :
    (∑ k, Complex.normSq (transform N T k j)) =
    ∑ k, Complex.normSq (T k j) := by
  have h := congrArg Complex.re (congrFun (congrFun (gram N T) j) j)
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum,
    starMulReal] using h

theorem totalMassPreserved (N : ℕ+) (T : Matrix (ZMod N) Target ℂ) :
    totalMass (transform N T) = totalMass T := by
  unfold totalMass rowMass
  calc
    (∑ k, ∑ j, Complex.normSq (transform N T k j)) =
        ∑ j, ∑ k, Complex.normSq (transform N T k j) := by rw [Finset.sum_comm]
    _ = ∑ j, ∑ k, Complex.normSq (T k j) := by
      apply Finset.sum_congr rfl
      intro j _
      exact columnMass N T j
    _ = ∑ k, ∑ j, Complex.normSq (T k j) := by rw [Finset.sum_comm]

theorem transformedProbabilityNormalized (N : ℕ+) (T : Matrix (ZMod N) Target ℂ)
    (h : 0 < totalMass T) : (∑ i, probability (transform N T) i) = 1 := by
  apply probabilityNormalized
  rwa [totalMassPreserved]

#print axioms transformedProbabilityNormalized
end Born



/-! Cut 46: arbitrary-order faithful scalar carrier and stochastic law.
The intermediate field is a subtype of the SAME complex coefficients as
the pinned DFT; it cannot inherit the split-normalization zero divisors.
This is a mathematical Lean carrier, not native Agda executable reduction.
-/
section ArbitraryOrder
open scoped BigOperators

noncomputable def normalizedField (N : ℕ+) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ ({root N, alpha N} : Set ℂ)

theorem rootMem (N : ℕ+) : root N ∈ normalizedField N :=
  IntermediateField.subset_adjoin ℚ _ (by simp)

theorem alphaMem (N : ℕ+) : alpha N ∈ normalizedField N :=
  IntermediateField.subset_adjoin ℚ _ (by simp)

noncomputable def rootK (N : ℕ+) : normalizedField N := ⟨root N, rootMem N⟩
noncomputable def alphaK (N : ℕ+) : normalizedField N := ⟨alpha N, alphaMem N⟩

theorem primitiveK (N : ℕ+) : IsPrimitiveRoot (rootK N) (N : ℕ) := by
  constructor
  · apply Subtype.ext
    exact (rootPrimitive N).pow_eq_one
  · intro k hk
    exact (rootPrimitive N).dvd_of_pow_eq_one k (congrArg Subtype.val hk)

theorem characterMem (N : ℕ+) (x : ZMod N) : character N x ∈ normalizedField N := by
  change root N ^ x.val ∈ normalizedField N
  exact (normalizedField N).pow_mem (rootMem N) _

noncomputable def characterK (N : ℕ+) (x : ZMod N) : normalizedField N :=
  ⟨character N x, characterMem N x⟩

noncomputable def differenceK (N : ℕ+) (x : ZMod N) : normalizedField N :=
  (characterK N x - 1)⁻¹

theorem differenceKExact (N : ℕ+) (x : ZMod N) (hx : x ≠ 0) :
    differenceK N x * characterK N x = differenceK N x + 1 := by
  apply Subtype.ext
  exact differenceWitness N x hx

theorem fieldEntry (N : ℕ+) (i j : ZMod N) :
    ((alphaK N * characterK N (i * j) : normalizedField N) : ℂ) =
      dftMatrix (root N) (rootPrimitive N) i j :=
  (literalEntry N i j).symm

theorem fieldInverseEntry (N : ℕ+) (i j : ZMod N) :
    ((alphaK N * characterK N (-(j * i)) : normalizedField N) : ℂ) =
      dftMatrix_star (root N) (rootPrimitive N) i j := by
  change alpha N * character N (-(j * i)) = _
  rw [literalInverseEntry, characterStar]

theorem fieldNormalization (N : ℕ+) :
    (alphaK N * alphaK N) * (∑ _ : ZMod N, (1 : normalizedField N)) = 1 := by
  apply Subtype.ext
  push_cast
  exact normalizedTrivial N

theorem fieldInterpretationFaithful (N : ℕ+) :
    Function.Injective (fun x : normalizedField N => (x : ℂ)) :=
  Subtype.val_injective

theorem physicalNormZero (N : ℕ+) (x : normalizedField N) :
    Complex.normSq (x : ℂ) = 0 ↔ x = 0 := by
  rw [Complex.normSq_eq_zero]
  constructor
  · exact fun h => Subtype.ext h
  · exact fun h => congrArg Subtype.val h

#print axioms primitiveK
#print axioms differenceKExact
#print axioms fieldNormalization
#print axioms physicalNormZero
end ArbitraryOrder



-- Canonical polynomial representatives of the arbitrary-order base,
-- before adjoining the actual positive normalization. Reuse the
-- pinned Mathlib irreducibility and monic remainder implementation.
section QuotientBase
open Polynomial
noncomputable abbrev cyclo (N : ℕ+) : ℚ[X] := cyclotomic (N : ℕ) ℚ
abbrev CycloBase (N : ℕ+) := AdjoinRoot (cyclo N)

local instance cycloIrreducible (N : ℕ+) : Fact (Irreducible (cyclo N)) :=
  ⟨Polynomial.cyclotomic.irreducible_rat (Nat.pos_of_ne_zero N.ne_zero)⟩

theorem cycloRootEval (N : ℕ+) :
    (cyclo N).eval₂ (algebraMap ℚ ℂ) (root N) = 0 := by
  rw [← Polynomial.eval_map, cyclo, Polynomial.map_cyclotomic]
  exact (rootPrimitive N).isRoot_cyclotomic (Nat.pos_of_ne_zero N.ne_zero)

noncomputable def evalBase (N : ℕ+) : CycloBase N →+* ℂ :=
  AdjoinRoot.lift (algebraMap ℚ ℂ) (root N) (cycloRootEval N)

theorem evalBase_injective (N : ℕ+) : Function.Injective (evalBase N) :=
  (evalBase N).injective

theorem evalBase_root (N : ℕ+) :
    evalBase N (AdjoinRoot.root (cyclo N)) = root N :=
  AdjoinRoot.lift_root _

theorem basePrimitive (N : ℕ+) :
    IsPrimitiveRoot (AdjoinRoot.root (cyclo N)) (N : ℕ) := by
  apply IsPrimitiveRoot.of_map_of_injective (f := evalBase N) _ (evalBase_injective N)
  rw [evalBase_root]
  exact rootPrimitive N

noncomputable def representative (N : ℕ+) (x : CycloBase N) : ℚ[X] :=
  AdjoinRoot.modByMonicHom (Polynomial.cyclotomic.monic (N : ℕ) ℚ) x

theorem representative_roundtrip (N : ℕ+) (x : CycloBase N) :
    AdjoinRoot.mk (cyclo N) (representative N x) = x :=
  AdjoinRoot.mk_leftInverse (Polynomial.cyclotomic.monic (N : ℕ) ℚ) x

theorem representative_eq_iff (N : ℕ+) (x y : CycloBase N) :
    representative N x = representative N y ↔ x = y := by
  constructor
  · intro h
    simpa only [representative_roundtrip] using congrArg (AdjoinRoot.mk (cyclo N)) h
  · exact congrArg (representative N)

theorem representative_mul (N : ℕ+) (x y : CycloBase N) :
    representative N (x * y) =
      (representative N x * representative N y) %ₘ cyclo N := by
  have h : x * y = AdjoinRoot.mk (cyclo N) (representative N x * representative N y) := by
    rw [map_mul, representative_roundtrip, representative_roundtrip]
  rw [h]
  exact AdjoinRoot.modByMonicHom_mk (Polynomial.cyclotomic.monic (N : ℕ) ℚ) _

theorem representative_add (N : ℕ+) (x y : CycloBase N) :
    representative N (x + y) =
      (representative N x + representative N y) %ₘ cyclo N := by
  have h : x + y = AdjoinRoot.mk (cyclo N) (representative N x + representative N y) := by
    rw [map_add, representative_roundtrip, representative_roundtrip]
  rw [h]
  exact AdjoinRoot.modByMonicHom_mk (Polynomial.cyclotomic.monic (N : ℕ) ℚ) _

theorem evalRepresentative (N : ℕ+) (x : CycloBase N) :
    (representative N x).eval₂ (algebraMap ℚ ℂ) (root N) = evalBase N x := by
  rw [← AdjoinRoot.lift_mk (cycloRootEval N), representative_roundtrip]
  rfl

#print axioms evalBase_injective
#print axioms representative_mul
#print axioms basePrimitive
end QuotientBase

section StochasticLaw
variable {Target : Type*} [Fintype Target]

-- A genuine normalized probability mass function on the actual row
-- weights, not a deterministic support scan or a claimed hardware RNG.
noncomputable def bornPMF {N : ℕ+} (T : Matrix (ZMod N) Target ℂ)
    (h : 0 < totalMass T) : PMF (ZMod N) :=
  PMF.ofFintype (fun k => ENNReal.ofReal (probability T k)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg
      (fun k _ => probabilityNonnegative T h k), probabilityNormalized T h]
    simp)

theorem bornPMF_apply {N : ℕ+} (T : Matrix (ZMod N) Target ℂ)
    (h : 0 < totalMass T) (k : ZMod N) :
    bornPMF T h k = ENNReal.ofReal (probability T k) := rfl

theorem bornPMF_support {N : ℕ+} (T : Matrix (ZMod N) Target ℂ)
    (h : 0 < totalMass T) (k : ZMod N) :
    k ∈ (bornPMF T h).support ↔ 0 < rowMass T k := by
  rw [PMF.mem_support_iff, bornPMF_apply, ENNReal.ofReal_ne_zero_iff]
  exact div_pos_iff_of_pos_right h

-- Success/refusal is an actual pushforward of this law. The event
-- must be supplied by the real certified consumer, not chosen to
-- manufacture a successful outcome.
noncomputable def eventLaw {N : ℕ+} (T : Matrix (ZMod N) Target ℂ)
    (h : 0 < totalMass T) (event : ZMod N → Bool) : PMF Bool :=
  (bornPMF T h).map event

theorem eventLaw_exact {N : ℕ+} (T : Matrix (ZMod N) Target ℂ)
    (h : 0 < totalMass T) (event : ZMod N → Bool) :
    eventLaw T h event true =
      ∑ k, if true = event k then ENNReal.ofReal (probability T k) else 0 := by
  classical
  rw [eventLaw, PMF.map_apply, tsum_fintype]
  rfl

theorem transformedBornLaw {N : ℕ+} (T : Matrix (ZMod N) Target ℂ)
    (h : 0 < totalMass T) :
    ∃ p : PMF (ZMod N), ∀ k,
      p k = ENNReal.ofReal (probability (transform N T) k) := by
  have h' : 0 < totalMass (transform N T) := by rwa [totalMassPreserved]
  exact ⟨bornPMF (transform N T) h', fun k => bornPMF_apply _ _ k⟩

#print axioms bornPMF
#print axioms eventLaw_exact
end StochasticLaw

end DASHI.ShorCanonicalComplexCharacterExact
