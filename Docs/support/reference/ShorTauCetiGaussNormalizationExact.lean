import TauCeti.NumberTheory.ModularForms.JacobiTheta.GaussSum
import Mathlib

/-!
Separate donor-toolchain reference, NOT imported by the pinned original
Shor validation project. Tau Ceti contributors, Apache-2.0:
https://github.com/TauCetiProject/TauCeti/blob/3ae1cb004d1803b2ae9befd668560f1ff4a18b6b/TauCeti/NumberTheory/ModularForms/JacobiTheta/GaussSum.lean
Source blob 581e3f71d06bb35600f87846ee4ab1b663ea9fdb.
Donor Lean v4.37.0-rc1, Mathlib 9a422c5b432b4aff2bbb4f8c6a3dd49f0c778e52.
No dependency upgrade, no cross-kernel coercion, not locally checked.
The same positive root and alpha expressions as the original source.
-/
namespace DASHI.ShorTauCetiGaussNormalizationExact
open scoped BigOperators
open Complex

noncomputable def enlargedRoot (N : ℕ) : ℂ :=
  exp (2 * (Real.pi : ℂ) * I / (4 * (N : ℂ)))

theorem phasePow (N a : ℕ) :
    enlargedRoot N ^ a = exp (2 * (Real.pi : ℂ) * I * (a : ℂ) / (4 * (N : ℂ))) := by
  unfold enlargedRoot
  rw [← Complex.exp_natCast_mul]
  congr 1
  ring

theorem originalRoot (N : ℕ) (h : 0 < N) :
    enlargedRoot N ^ 4 = exp (2 * (Real.pi : ℂ) * I / (N : ℂ)) := by
  rw [phasePow]
  have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h.ne'
  congr 1
  push_cast
  field_simp [hn] <;> ring

theorem quarterRoot (N : ℕ) (h : 0 < N) : enlargedRoot N ^ N = I := by
  rw [phasePow]
  have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h.ne'
  rw [show 2 * (Real.pi : ℂ) * I * (N : ℂ) / (4 * (N : ℂ)) =
      (Real.pi : ℂ) / 2 * I by field_simp [hn] <;> ring]
  exact Complex.exp_pi_div_two_mul_I

theorem orderPower (N : ℕ) (h : 0 < N) :
    enlargedRoot N ^ (4*N) = 1 := by
  rw [Nat.mul_comm, pow_mul, quarterRoot N h, Complex.I_pow_four]

noncomputable def foldedHalf (N : ℕ) : ℂ :=
  ∑ a ∈ Finset.range (2*N), enlargedRoot N ^ ((a*a) % (4*N))

theorem foldedHalf_exact (N : ℕ) (h : 0 < N) :
    foldedHalf N = (1+I) * (Real.sqrt (N : ℝ) : ℂ) := by
  unfold foldedHalf
  calc
    _ = ∑ a ∈ Finset.range (2*N),
        exp (2 * (Real.pi : ℂ) * I * ((a : ℂ)^2 / (4*(N : ℂ)))) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [← pow_eq_pow_mod (a*a) (orderPower N h), phasePow]
      push_cast
      congr 1
      ring
    _ = _ := TauCeti.sum_range_two_mul_cexp_two_pi_I_sq_div_four_mul N

theorem foldedNormalization (N : ℕ) (h : 0 < N) :
    (1-enlargedRoot N^N)*foldedHalf N/(2*(N : ℂ)) =
      1/(Real.sqrt (N : ℝ) : ℂ) := by
  rw [quarterRoot N h, foldedHalf_exact N h]
  have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h.ne'
  have hs : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast h)
  have hs0 : (Real.sqrt (N : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  have hsq : (Real.sqrt (N : ℝ) : ℂ)^2 = (N : ℂ) := by
    norm_cast
    exact Real.sq_sqrt (by positivity)
  rw [show (1-I)*((1+I)*(Real.sqrt (N : ℝ) : ℂ)) =
      2*(Real.sqrt (N : ℝ) : ℂ) by
    calc
      _ = (1-I^2)*(Real.sqrt (N : ℝ) : ℂ) := by ring
      _ = _ := by rw [Complex.I_sq]; ring]
  apply (div_eq_div_iff (mul_ne_zero (by norm_num) hn) hs0).2
  calc
    _ = 2 * (Real.sqrt (N : ℝ) : ℂ)^2 := by ring
    _ = 1 * (2*(N : ℂ)) := by rw [hsq]; ring

#print axioms foldedHalf_exact
#print axioms foldedNormalization


-- Whole-system R2: interpret the literal folded polynomial and its
-- monic remainder at the SAME positive primitive enlarged root.
-- This lives on the separate donor toolchain, not the native kernel.
open Polynomial

noncomputable def foldedInputPoly (N : ℕ) : ℚ[X] :=
  (1-X^N) * ∑ a ∈ Finset.range (2*N), X^((a*a)%(4*N))

theorem foldedInputPoly_eval (N : ℕ) :
    (foldedInputPoly N).eval₂ (algebraMap ℚ ℂ) (enlargedRoot N) =
      (1-enlargedRoot N^N)*foldedHalf N := by
  simp [foldedInputPoly, foldedHalf, eval₂_mul, eval₂_sub, eval₂_sum, eval₂_pow]

theorem enlargedRootPrimitive (N : ℕ) (h : 0 < N) :
    IsPrimitiveRoot (enlargedRoot N) (4*N) := by
  have hn : 4*N ≠ 0 := by omega
  simpa [enlargedRoot, Nat.cast_mul] using Complex.isPrimitiveRoot_exp (4*N) hn

theorem enlargedCycloRoot (N : ℕ) (h : 0 < N) :
    (cyclotomic (4*N) ℚ).eval₂ (algebraMap ℚ ℂ) (enlargedRoot N) = 0 := by
  rw [← Polynomial.eval_map, Polynomial.map_cyclotomic]
  exact (enlargedRootPrimitive N h).isRoot_cyclotomic (by omega)

noncomputable def foldedReducedPoly (N : ℕ) : ℚ[X] :=
  foldedInputPoly N %ₘ cyclotomic (4*N) ℚ

theorem foldedReducedNormalization (N : ℕ) (h : 0 < N) :
    (foldedReducedPoly N).eval₂ (algebraMap ℚ ℂ) (enlargedRoot N) /
      (2*(N : ℂ)) = 1/(Real.sqrt (N : ℝ) : ℂ) := by
  unfold foldedReducedPoly
  rw [eval₂_modByMonic_eq_self_of_root (enlargedCycloRoot N h),
      foldedInputPoly_eval]
  exact foldedNormalization N h

#print axioms foldedInputPoly_eval
#print axioms enlargedRootPrimitive
#print axioms foldedReducedNormalization



-- Consume the actual scaled-alpha conservation equation. No premise
-- about the sign, square, or reality of a is used: the original
-- folded positive-root Gauss evaluation supplies all three.
theorem foldedReceiptNormalization (N : ℕ) (h : 0 < N)
    (a q : ℚ[X])
    (receipt : foldedInputPoly N =
      C (2*(N : ℚ))*a + cyclotomic (4*N) ℚ*q) :
    a.eval₂ (algebraMap ℚ ℂ) (enlargedRoot N) =
      1/(Real.sqrt (N : ℝ) : ℂ) := by
  have he := congrArg (fun p : ℚ[X] =>
    p.eval₂ (algebraMap ℚ ℂ) (enlargedRoot N)) receipt
  rw [foldedInputPoly_eval, eval₂_add, eval₂_mul, eval₂_C, eval₂_mul,
      enlargedCycloRoot N h, zero_mul, add_zero] at he
  have hscale : algebraMap ℚ ℂ (2*(N : ℚ)) = 2*(N : ℂ) := by push_cast; norm_num
  rw [hscale] at he
  have hd : 2*(N : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr h.ne')
  calc
    a.eval₂ (algebraMap ℚ ℂ) (enlargedRoot N) =
        (1-enlargedRoot N^N)*foldedHalf N/(2*(N : ℂ)) := by
          apply (eq_div_iff hd).2
          rw [mul_comm]
          exact he.symm
    _ = _ := foldedNormalization N h

#print axioms foldedReceiptNormalization

end DASHI.ShorTauCetiGaussNormalizationExact
