import Mathlib

/-!
Source: WHIR (Arnon, Chiesa, Fenzi, Yogev, EUROCRYPT 2025),
World Foundation WHIR fork d2b16529d0a4fad4f53d088281e9062898d35f5b.
Classical quotient-ring arithmetic and linearity of evaluation.
DASHI consumer weld; not a proof of WHIR soundness or a new field library.
No new axioms or sorry; kernel pending.
-/
namespace WorldWHIR

@[ext] structure Cubic (F : Type*) where
  a : F
  b : F
  c : F

namespace Cubic
variable {F : Type*} [CommRing F]

def add (x y : Cubic F) : Cubic F :=
  ⟨x.a+y.a,x.b+y.b,x.c+y.c⟩

def mul (x y : Cubic F) : Cubic F :=
  ⟨x.a*y.a+2*(x.b*y.c+x.c*y.b),
   x.a*y.b+x.b*y.a+2*x.c*y.c,
   x.a*y.c+x.b*y.b+x.c*y.a⟩

def base (x : F) : Cubic F := ⟨x,0,0⟩
def u : Cubic F := ⟨0,1,0⟩

theorem mul_assoc (x y z : Cubic F) :
    mul (mul x y) z = mul x (mul y z) := by
  ext <;> simp [mul] <;> ring

theorem mul_comm (x y : Cubic F) : mul x y = mul y x := by
  ext <;> simp [mul] <;> ring

theorem mul_add (x y z : Cubic F) :
    mul x (add y z) = add (mul x y) (mul x z) := by
  ext <;> simp [mul, add] <;> ring

theorem base_mul (x y : F) : mul (base x) (base y) = base (x*y) := by
  ext <;> simp [mul, base]

theorem base_add (x y : F) : add (base x) (base y) = base (x+y) := by
  ext <;> simp [add, base]

theorem base_injective : Function.Injective (base : F → Cubic F) := by
  intro x y h
  exact congrArg Cubic.a h

theorem u_cube : mul (mul (u : Cubic F) u) u = base 2 := by
  ext <;> norm_num [mul, u, base]

-- These laws do not establish irreducibility, or an inverse for every
-- nonzero triple. Need the actual quotient-field/irreducibility weld.
end Cubic

section Opening
variable {F : Type*} [CommRing F]

-- A row stores one contiguous coefficient block, as in the pinned
-- PolynomialSegment and IRS tests. No stride/bit-order substitution.
def rowEval {n : ℕ} (v : Fin n → F) (x : F) : F :=
  ∑ i, v i * x^(i.val)

def foldRows {m n : ℕ} (w : Fin m → F)
    (v : Fin m → Fin n → F) : Fin n → F :=
  fun i => ∑ j, w j * v j i

-- The actual algebra behind weighted IRS openings. Covers arbitrary
-- weights including tensor-product/batching weights; authentication
-- of opened rows, challenge ordering and mixed field lifts are separate.
theorem fold_open_commute {m n : ℕ} (w : Fin m → F)
    (v : Fin m → Fin n → F) (x : F) :
    rowEval (foldRows w v) x = ∑ j, w j * rowEval (v j) x := by
  classical
  simp only [rowEval, foldRows, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

-- The coefficient domain may include the appended mask. The identity
-- holds on the combined block, not on unmasked data alone.
theorem masked_fold_open_commute {m n : ℕ} (w : Fin m → F)
    (maskedCoefficients : Fin m → Fin n → F) (x : F) :
    rowEval (foldRows w maskedCoefficients) x =
      ∑ j, w j * rowEval (maskedCoefficients j) x :=
  fold_open_commute w maskedCoefficients x

-- The final sumcheck quotient needs a nonzero denominator, or an
-- explicit separate terminal branch. Multiplicative equality alone
-- cannot determine the linear-form claim at a zero polynomial value.
theorem terminal_claim_unique {K : Type*} [Field K]
    (p c d : K) (hp : p ≠ 0) (h : p*c = p*d) : c = d := by
  have hz : p*(c-d) = 0 := by rw [mul_sub, h, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hp)

theorem zero_terminal_collision :
    (0 : ℚ)*0 = 0*1 ∧ (0 : ℚ) ≠ 1 := by norm_num
end Opening
end WorldWHIR
