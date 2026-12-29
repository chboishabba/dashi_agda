import GRHEPPerronPairedExact
import Zeta23.ThmE.FullLineChi
import Zeta23.WeilEF.ZeroSummability

/-! Recover the original reciprocal-square summability owner, rather than
introducing another zero enumeration. Alpöge–Furman / Anthropic zeta23
and Mathlib contributors retain attribution (Apache-2.0); DASHI supplies
the canonical-product kernel comparison. Source-written, unelaborated. -/
noncomputable section
namespace Dashi.GRHEPCanonicalKernelExact
open Complex Set Filter Zeta23 Zeta23.ThmE Zeta23.WeilEF
open Dashi.GRHEPPerronPairedExact

theorem primitive_weight_summable {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1 < q) (hp : χ.IsPrimitive) :
    Summable (fun ρ : (LZeros (LSeam_of hq hp)).carrier =>
      ((LZeros (LSeam_of hq hp)).mult ρ : ℝ) /
        (1 + Complex.normSq (gammaOf ρ))) := by
  obtain ⟨A,hA,hloc⟩ := localCountChi hq hp
  apply zero_sum_inv_sq_gen (LZeros (LSeam_of hq hp)) hA
  intro t
  rw [LZeros_N]
  exact hloc t

def canonicalKernel (s r : ℂ) : ℂ := (s-r)⁻¹+r⁻¹

theorem canonical_eq_paired (s r : ℂ) :
    canonicalKernel s r = (s-r)⁻¹-((0:ℂ)-r)⁻¹ := by
  simp [canonicalKernel]

theorem canonical_difference (s w r : ℂ) :
    canonicalKernel s r-canonicalKernel w r =
      (s-r)⁻¹-(w-r)⁻¹ := by
  unfold canonicalKernel
  ring

-- Uniform comparison outside a single compact ordinate window. Neither
-- the critical-line hypothesis nor distinct-zero counting is required.
theorem paired_compact_weight {s w r : ℂ} {R : ℝ}
    (hR : 0 ≤ R) (hs : ‖s‖ ≤ R) (hw : ‖w‖ ≤ R)
    (hr : 0 ≤ r.re ∧ r.re ≤ 1)
    (ht : 2*R+2 ≤ |r.im|) :
    ‖(s-r)⁻¹-(w-r)⁻¹‖ ≤
      16*R/(1+Complex.normSq (gammaOf r)) := by
  let y := |r.im|
  have hy : 2 ≤ y := by dsimp [y]; linarith
  have hri : y ≤ ‖r‖ := Complex.abs_im_le_norm _
  have hd : y/2 ≤ ‖s-r‖ := by
    have H := norm_le_norm_sub_add r s
    rw [norm_sub_rev r s] at H
    dsimp [y] at *
    linarith
  have he : y/2 ≤ ‖w-r‖ := by
    have H := norm_le_norm_sub_add r w
    rw [norm_sub_rev r w] at H
    dsimp [y] at *
    linarith
  have hc : ‖w-s‖ ≤ 2*R := (norm_sub_le _ _).trans (by linarith)
  have hg : 1+Complex.normSq (gammaOf r) ≤ 2*y^2 := by
    rw [Complex.normSq_apply,gammaOf_re,gammaOf_im]
    dsimp [y] at *
    rw [sq_abs]
    have h1 : (1/2-r.re)^2 ≤ (1/4:ℝ) := by
      nlinarith [mul_nonneg hr.1 (sub_nonneg.mpr hr.2)]
    nlinarith [sq_abs r.im, sq_nonneg (|r.im|-2)]
  have hpos : 0 < 1+Complex.normSq (gammaOf r) := by
    linarith [Complex.normSq_nonneg (gammaOf r)]
  calc
    _ ≤ (2*R)/((y/2)*(y/2)) :=
      paired_norm_bound (by linarith) (by linarith) hd he hc
    _ = 8*R/y^2 := by field_simp [show y ≠ 0 by linarith] <;> ring
    _ ≤ _ := by
      apply (div_le_div_iff₀ (by positivity : 0 < y^2) hpos).2
      nlinarith [mul_le_mul_of_nonneg_left hg (show 0 ≤ 8*R by positivity)]

theorem canonical_compact_weight {s r : ℂ} {R : ℝ}
    (hR : 0 ≤ R) (hs : ‖s‖ ≤ R)
    (hr : 0 ≤ r.re ∧ r.re ≤ 1)
    (ht : 2*R+2 ≤ |r.im|) :
    ‖canonicalKernel s r‖ ≤ 16*R/(1+Complex.normSq (gammaOf r)) := by
  rw [canonical_eq_paired]
  exact paired_compact_weight hR hs (by simpa using hR) hr ht

-- Same actual carrier, with a finite exceptional window. The donor
-- summability theorem is applied directly; no GRH or BMOR premise.
theorem primitive_canonical_summable {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1 < q) (hp : χ.IsPrimitive)
    (s : ℂ) :
    Summable (fun ρ : (LZeros (LSeam_of hq hp)).carrier =>
      (((LZeros (LSeam_of hq hp)).mult ρ : ℂ))*canonicalKernel s ρ) := by
  classical
  let Z := LZeros (LSeam_of hq hp)
  let R : ℝ := ‖s‖
  let B : ℝ := 2*R+2
  have hR : 0 ≤ R := norm_nonneg _
  have hB : 0 < B := by dsimp [B]; linarith
  have hweight := (primitive_weight_summable χ hq hp).mul_left (16*R)
  refine Summable.of_norm_bounded_eventually hweight ?_
  have hfin : (Z.window (-B) B).Finite := Z.finite_window _ _
  have hf : ((fun ρ : Z.carrier => (ρ : ℂ)) ⁻¹' (Z.window (-B) B)).Finite :=
    hfin.preimage Subtype.val_injective.injOn
  filter_upwards [hf.compl_mem_cofinite] with ρ hρ
  simp only [Set.mem_compl_iff, Set.mem_preimage, ZeroConfig.window,
    Set.mem_inter_iff, Set.mem_setOf_eq, not_and, not_le] at hρ
  have ht : B ≤ |(ρ:ℂ).im| := by
    by_contra h
    rw [not_le,abs_lt] at h
    exact absurd (hρ ρ.2 h.1) (not_lt.mpr h.2.le)
  have H := canonical_compact_weight hR (show ‖s‖ ≤ R from le_rfl)
    (Z.strip _ ρ.2) ht
  rw [norm_mul,Complex.norm_natCast]
  calc
    _ ≤ (Z.mult ρ : ℝ)*(16*R/(1+Complex.normSq (gammaOf ρ))) :=
      mul_le_mul_of_nonneg_left H (Nat.cast_nonneg _)
    _ = 16*R*((Z.mult ρ : ℝ)/(1+Complex.normSq (gammaOf ρ))) := by ring

-- Constant cancellation at two regular points after canonical sums are
-- admitted. The actual Hadamard identity is a separate source weld.
theorem primitive_paired_tsum {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1 < q) (hp : χ.IsPrimitive)
    (s w : ℂ) :
    (∑' ρ : (LZeros (LSeam_of hq hp)).carrier,
      ((LZeros (LSeam_of hq hp)).mult ρ : ℂ)*canonicalKernel s ρ) -
    (∑' ρ : (LZeros (LSeam_of hq hp)).carrier,
      ((LZeros (LSeam_of hq hp)).mult ρ : ℂ)*canonicalKernel w ρ) =
    ∑' ρ : (LZeros (LSeam_of hq hp)).carrier,
      ((LZeros (LSeam_of hq hp)).mult ρ : ℂ)*
        ((s-(ρ:ℂ))⁻¹-(w-(ρ:ℂ))⁻¹) := by
  rw [← (primitive_canonical_summable χ hq hp s).tsum_sub
    (primitive_canonical_summable χ hq hp w)]
  apply tsum_congr
  intro ρ
  rw [← mul_sub,canonical_difference]


/-- Centered pair of actual reflected zeros. The center must be removed
separately if it is a zero. For nonreal characters the reflected
partner is on the inverse-character divisor, not necessarily the same one. -/
theorem reflected_center_pair_exact (z r : ℂ) (hr : r ≠ 0)
    (hm : z-r ≠ 0) (hp : z+r ≠ 0) :
    canonicalKernel z r + canonicalKernel z (-r) = 2*z/(z^2-r^2) := by
  have hd : z^2-r^2 ≠ 0 := by
    rw [show z^2-r^2=(z-r)*(z+r) by ring]
    exact mul_ne_zero hm hp
  unfold canonicalKernel
  rw [sub_neg_eq_add, inv_neg]
  field_simp [hr,hm,hp,hd] <;> ring

private theorem reflected_geometric_telescoping (x : ℂ) (n : ℕ) :
    (1-x)*(∑ j ∈ Finset.range n, x^j)=1-x^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,mul_add,ih,pow_succ]
    ring

/-- Reflection-paired expansion pays two orders of the centered
reciprocal moment per depth, with a literal signed remainder. -/
theorem reflected_center_pair_expansion (z r : ℂ) (n : ℕ)
    (hr : r ≠ 0) (hm : z-r ≠ 0) (hp : z+r ≠ 0) :
    2*z/(z^2-r^2) =
      (-2*z/r^2)*(∑ j ∈ Finset.range n, (z^2/r^2)^j) +
      (z^2/r^2)^n*(2*z/(z^2-r^2)) := by
  let x := z^2/r^2
  let P := 2*z/(z^2-r^2)
  have hd : z^2-r^2 ≠ 0 := by
    rw [show z^2-r^2=(z-r)*(z+r) by ring]
    exact mul_ne_zero hm hp
  have h : (1-x)*P = -2*z/r^2 := by
    dsimp [x,P]
    field_simp [hr,hd] <;> ring
  change P=(-2*z/r^2)*(∑ j ∈ Finset.range n, x^j)+x^n*P
  calc
    P = ((1-x)*(∑ j ∈ Finset.range n, x^j)+x^n)*P := by
      rw [reflected_geometric_telescoping]
      ring
    _ = ((1-x)*P)*(∑ j ∈ Finset.range n, x^j)+x^n*P := by ring
    _ = _ := by rw [h]

theorem reflected_center_pair_remainder (z r : ℂ) (n : ℕ) (q : ℝ)
    (hr : r ≠ 0) (hm : z-r ≠ 0) (hp : z+r ≠ 0)
    (hq : ‖z^2/r^2‖ ≤ q^2) :
    ‖2*z/(z^2-r^2) -
      (-2*z/r^2)*(∑ j ∈ Finset.range n, (z^2/r^2)^j)‖ ≤
      (q^2)^n * ‖2*z/(z^2-r^2)‖ := by
  have h := reflected_center_pair_expansion z r n hr hm hp
  have he : 2*z/(z^2-r^2) -
      (-2*z/r^2)*(∑ j ∈ Finset.range n, (z^2/r^2)^j) =
      (z^2/r^2)^n*(2*z/(z^2-r^2)) := by
    linear_combination h
  rw [he,norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) hq n) (norm_nonneg _)

#print axioms reflected_center_pair_exact
#print axioms reflected_center_pair_remainder


/-- Finite Hausdorff difference test on the actual centered reciprocal
square coordinate. The infinite positive moment and pole-exclusion
argument is separate; this is its exact local refinement algebra. -/
def pointedMomentWeight {F : Type*} [CommRing F]
    (w x : F) (n k : ℕ) : F := w*x^n*(1-x)^k

theorem pointedMomentWeight_refine {F : Type*} [CommRing F]
    (w x : F) (n k : ℕ) :
    pointedMomentWeight w x n k =
      pointedMomentWeight w x (n+1) k +
      pointedMomentWeight w x n (k+1) := by
  simp only [pointedMomentWeight, pow_succ]
  ring

theorem pointedMomentWeight_nonneg (w x : ℝ) (n k : ℕ)
    (hw : 0 ≤ w) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ pointedMomentWeight w x n k := by
  unfold pointedMomentWeight
  exact mul_nonneg (mul_nonneg hw (pow_nonneg hx _))
    (pow_nonneg (sub_nonneg.mpr hx1) _)

#print axioms pointedMomentWeight_refine
#print axioms pointedMomentWeight_nonneg


/-- A nonreal reciprocal-square atom has a negative real quadratic
probe. Conjugate interpolation assigns the conjugate value to its
partner; real polynomial interpolation and infinite tail isolation
are separate analytic obligations. -/
theorem nonreal_atom_negative_square_probe (a b : ℝ) (hb : b ≠ 0) :
    ∃ u v : ℝ, a*(u*u-v*v)-2*b*u*v < 0 := by
  by_cases ha : a < 0
  · exact ⟨1,0,by nlinarith⟩
  by_cases hp : 0 < a
  · exact ⟨0,1,by nlinarith⟩
  have hz : a=0 := le_antisymm (le_of_not_gt hp) (le_of_not_gt ha)
  by_cases hpos : 0 < b
  · exact ⟨1,1,by nlinarith⟩
  · have hn : b < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hb
    exact ⟨1,-1,by nlinarith⟩

theorem reciprocal_atom_square_real_part (w v : ℂ) :
    (w*v^2).re = w.re*(v.re*v.re-v.im*v.im) -
      2*w.im*v.re*v.im := by
  simp only [pow_two,Complex.mul_re,Complex.mul_im]
  ring

#print axioms nonreal_atom_negative_square_probe
#print axioms reciprocal_atom_square_real_part


/-- The same actual reflected pair is the logarithmic derivative of
the squared-coordinate factor 1+w*z², with w=-1/r².  This identifies
the moment producer without choosing a different zero multiset. -/
theorem reflected_pair_square_coordinate (z r : ℂ)
    (hr : r ≠ 0) (hd : z^2-r^2 ≠ 0) :
    2*z/(z^2-r^2) =
      2*z*(-1/r^2)/(1+(-1/r^2)*z^2) := by
  have hden : 1+(-1/r^2)*z^2 ≠ 0 := by
    intro h
    have hh : r^2-z^2=0 := by
      field_simp [hr] at h
      linear_combination h
    exact hd (by linear_combination -hh)
  field_simp [hr,hd,hden] <;> ring

#print axioms reflected_pair_square_coordinate


/-- For the original normalized even central Taylor coefficients, the
classical strict Turan inequality for gamma_n=n! e_n pays the second
reciprocal power sum. The actual xi kernel inequality is external
analytic input, not inferred from this algebra. -/
theorem second_reciprocal_moment_of_turan (e1 e2 : ℝ)
    (h : 2*e2 < e1^2) : 0 < e1^2-2*e2 := sub_pos.mpr h

/-- The first nontrivial two by two reciprocal moment determinant.
The Turan input above does not by itself control this expression. -/
theorem first_hankel_minor_taylor (e1 e2 e3 : ℝ) :
    e1*(e1^3-3*e1*e2+3*e3)-(e1^2-2*e2)^2 =
      e1^2*e2+3*e1*e3-4*e2^2 := by ring

#print axioms second_reciprocal_moment_of_turan
#print axioms first_hankel_minor_taylor


/-- The two-atom contribution to the actual first Hankel minor is
strictly positive for distinct positive reciprocal-square addresses. -/
theorem two_positive_atom_hankel (a b : ℝ) :
    (a+b)*(a^3+b^3)-(a^2+b^2)^2 = a*b*(a-b)^2 := by ring

theorem two_positive_atom_hankel_strict (a b : ℝ)
    (ha : 0<a) (hb : 0<b) (hab : a ≠ b) :
    0 < (a+b)*(a^3+b^3)-(a^2+b^2)^2 := by
  rw [two_positive_atom_hankel]
  exact mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hab))

#print axioms two_positive_atom_hankel_strict


/-- Relative high-divisor perturbation of the verified low polynomial
quadratic form. The ratio is supplied by the actual interval
interpolation certificate; not an all-degree positivity assumption. -/
theorem verified_polynomial_form_positive (low tail c : ℝ)
    (hl : 0<low) (hc : c<1) (ht : |tail|≤c*low) :
    0<low+tail := by
  have h1 := neg_abs_le tail
  have h2 : 0 < (1-c)*low := mul_pos (sub_pos.mpr hc) hl
  nlinarith only [h1,h2,ht]

#print axioms verified_polynomial_form_positive


/-- The nonnegative-coefficient Schur factor in a generalized
Vandermonde comparison only decreases when one positive coordinate
is replaced by a smaller modulus. This finite receiver takes the
individual monomial bounds from the actual tableau expansion. -/
theorem positive_monomial_sum_bound {ι : Type*}
    (s : Finset ι) (c a b : ι → ℝ)
    (hc : ∀ i ∈ s, 0 ≤ c i)
    (hab : ∀ i ∈ s, a i ≤ b i) :
    ∑ i ∈ s, c i*a i ≤ ∑ i ∈ s, c i*b i := by
  exact Finset.sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (hab i hi) (hc i hi)

#print axioms positive_monomial_sum_bound


/-- The two real interpolation coordinates of a nonreal conjugate
pair have a phase-independent negative determinant. -/
theorem conjugate_pair_block_det (x y m : ℝ) :
    (2*m*x)*(-2*m*x)-(-2*m*y)^2 = -4*m^2*(x^2+y^2) := by
  ring

#print axioms conjugate_pair_block_det


/-- Selecting the least weighted evaluation in each actual interval
can charge its multiplicity. This receiver does not certify the
external zero census or select actual zeros. -/
theorem interval_multiplicity_charge {ι : Type*}
    (S : Finset ι) (f : ι → ℝ) (b : ℝ)
    (h : ∀ i ∈ S, b ≤ f i) :
    (S.card : ℝ)*b ≤ ∑ i ∈ S, f i := by
  calc
    (S.card : ℝ)*b = ∑ _i ∈ S, b := by simp [nsmul_eq_mul]
    _ ≤ ∑ i ∈ S, f i := Finset.sum_le_sum h

#print axioms interval_multiplicity_charge

end Dashi.GRHEPCanonicalKernelExact
