import MathlibUpstream.Analysis.DFT
import Mathlib.RingTheory.RootsOfUnity.Complex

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
  exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr N.ne_zero)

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

end DASHI.ShorCanonicalComplexCharacterExact
