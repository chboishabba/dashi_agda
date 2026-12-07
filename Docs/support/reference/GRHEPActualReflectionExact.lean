import GRHEPDivisorFiberExact
import GRHEPCanonicalKernelExact
import Mathlib.Analysis.Calculus.LogDeriv

/-! DASHI reflection on the actual completed Dirichlet actor. Direct use
of the zeta23 functional equation, no auxiliary character conjugation
premise. PNT+ and zeta23 original attribution retained (Apache-2.0).
Source-written, unelaborated. -/
noncomputable section
namespace Dashi.GRHEPActualReflectionExact
open Complex Complex.Hadamard Set Zeta23 Zeta23.ThmE DirichletCharacter
open Dashi.GRHEPDivisorFiberExact
open Dashi.GRHEPCanonicalKernelExact

-- Differentiate the *existing* functional equation. The constant root
-- number cancels; no conjugate differentiation or branch choice.
theorem completed_logDeriv_reflect_inv {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1 < q) (hp : χ.IsPrimitive)
    (z : ℂ) :
    logDeriv (completedLSym χ) (1-z) =
      -logDeriv (completedLSym χ⁻¹) z := by
  have hd := differentiable_completedLSym (ne_one_of_primitive hq hp)
  let g : ℂ → ℂ := fun w => 1-w
  have hg : HasDerivAt g (-1) z := by
    simpa [g] using (hasDerivAt_id z).const_sub (1:ℂ)
  have he : completedLSym χ ∘ g =
      fun w => rootNumber χ * completedLSym χ⁻¹ w :=
    funext (completedLSym_one_sub hp)
  have hl := logDeriv_comp (f := completedLSym χ) (g := g)
    (x := z) (hd (g z)) hg.differentiableAt
  rw [he,logDeriv_const_mul z (rootNumber χ) (rootNumber_ne_zero hq hp),
    hg.deriv] at hl
  change logDeriv (completedLSym χ⁻¹) z =
    logDeriv (completedLSym χ) (1-z)*(-1) at hl
  linear_combination hl

theorem completed_ne_of_re_outside {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1 < q) (hp : χ.IsPrimitive)
    {z : ℂ} (hz : z.re ≤ 0 ∨ 1 ≤ z.re) : completedLSym χ z ≠ 0 := by
  intro H
  have hr := (completedLSym_eq_zero_iff hq hp).mp H
  rcases hz with H | H <;> linarith [hr.2.1,hr.2.2]

-- Literal pointwise identity on the critical line, with all signs
-- explicit; no zero symmetry or multiplicity assumption needed here.
theorem reflected_kernel_eq (r : ℂ) (h : ℝ) (hr : r.re = 1/2) :
    1/((2:ℂ)+(h:ℂ)*I-r)-1/((-1:ℂ)+(h:ℂ)*I-r) =
      ((3/(9/4+(r.im-h)^2):ℝ):ℂ) := by
  have e : r = (1/2:ℂ)+(r.im:ℂ)*I := by
    apply Complex.ext <;> simp [hr]
  have h1 : (2:ℂ)+(h:ℂ)*I-r ≠ 0 := by
    intro H
    have H' := congrArg Complex.re H
    simp [hr] at H'
    norm_num at H'
  have h2 : (-1:ℂ)+(h:ℂ)*I-r ≠ 0 := by
    intro H
    have H' := congrArg Complex.re H
    simp [hr] at H'
    norm_num at H'
  have h3 : (9/4+(r.im-h)^2:ℝ) ≠ 0 := by positivity
  rw [Complex.ofReal_div]
  push_cast
  field_simp [h1,h2,show ((9/4+(r.im-h)^2:ℝ):ℂ) ≠ 0 by exact_mod_cast h3]
  nth_rw 1 [e]
  simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,Complex.div_im,Complex.re_ofNat,Complex.im_ofNat,
    zero_mul,mul_zero,mul_one,zero_add,add_zero] at *
  ring_nf
  simp [Complex.I_sq]
  ring

-- The actual completed pair is a sum of nonnegative real kernels.
-- Inverse character is kept, so no conjugation theorem is required for
-- obtaining an upper bound from the two right-line estimates.
theorem reflected_actual_mass_complex {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1 < q) (hp : χ.IsPrimitive)
    (ho : EntireOfOrderAtMost 1 (completedLSym χ))
    (hGRH : ∀ r, IsNontrivialZeroL χ r → r.re = 1/2) (h : ℝ) :
    logDeriv (completedLSym χ) ((2:ℂ)+(h:ℂ)*I) +
      logDeriv (completedLSym χ⁻¹) ((2:ℂ)-(h:ℂ)*I) =
        ∑' r : (LZeros (LSeam_of hq hp)).carrier,
          (zeroMultL χ r : ℂ)*((3/(9/4+((r:ℂ).im-h)^2):ℝ):ℂ) := by
  let w : ℂ := 2+(h:ℂ)*I
  let v : ℂ := -1+(h:ℂ)*I
  let z : ℂ := 2-(h:ℂ)*I
  have hw : completedLSym χ w ≠ 0 :=
    completed_ne_of_re_outside χ hq hp (Or.inr (by simp [w]))
  have hv : completedLSym χ v ≠ 0 :=
    completed_ne_of_re_outside χ hq hp (Or.inl (by simp [v]))
  have ev : v = 1-z := by dsimp [v,z]; ring
  have hf := completed_logDeriv_reflect_inv χ hq hp z
  rw [← ev] at hf
  have H := completed_paired_actual χ hq hp ho hw hv
  rw [hf,sub_neg_eq_add] at H
  change logDeriv (completedLSym χ) w + logDeriv (completedLSym χ⁻¹) z = _
  rw [H]
  apply tsum_congr
  intro r
  rw [show 1/(w-(r:ℂ))-1/(v-(r:ℂ)) =
      ((3/(9/4+((r:ℂ).im-h)^2):ℝ):ℂ) from reflected_kernel_eq r h (hGRH r r.2)]

end Dashi.GRHEPActualReflectionExact
