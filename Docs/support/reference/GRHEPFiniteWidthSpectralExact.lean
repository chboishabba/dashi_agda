import GRHEPFiniteCutoffKernelExact

/-! Johl Brown / DASHI. Actual finite spectral composite of the finite
arctangent kernel, original multiplicities, and reflected mass.
Use the existing clipped inverse identity; no infinite sum/integral
interchange. The analytic upper cap on widthMass is the original remaining
right-line/digamma transport, not a replacement zero-count premise.
Source-written, unelaborated. -/
noncomputable section
namespace Dashi.GRHEPFiniteWidthSpectralExact
open MeasureTheory Set Complex Zeta23 Zeta23.ThmE
open Dashi.GRHEPFiniteCutoffKernelExact
open Dashi.GRHEPVariableWidthMassExact
open Dashi.GRHEPRealMassExact
open Dashi.GRHEPBoundedHeightExact

theorem cutoff_nonneg {B y : ℝ} : 0 ≤ cutoffIntegral B y := by
  unfold cutoffIntegral
  exact setIntegral_nonneg measurableSet_Icc
    (fun w _ => by positivity)

theorem clipped_point {B y : ℝ} (hB : 1 ≤ B) (hy : 0 ≤ y) :
    spectralWeight y ≤ 0.71*widthKernel 1 y+
      (2/Real.pi)*cutoffIntegral B y+1/max B y := by
  have hB0 : 0<B := by linarith
  by_cases h : y≤B
  · rw [max_eq_left h]
    have hc : (2/Real.pi:ℝ)≤1 := by
      apply (div_le_iff₀ Real.pi_pos).2
      linarith [Real.pi_gt_three]
    exact (finite_cutoff_kernel hB hy).trans
      (add_le_add_left (by simpa using div_le_div_of_nonneg_right hc hB0.le) _)
  · rw [max_eq_right (le_of_not_ge h)]
    have hh : 0<y := by linarith
    have H := spectral_large hh
    have h1 := widthKernel_nonneg (y:=y) (by norm_num : (0:ℝ)≤1)
    have h2 := cutoff_nonneg (B:=B) (y:=y)
    have h3 : 0 ≤ (2/Real.pi)*cutoffIntegral B y :=
      mul_nonneg (by positivity) h2
    linarith

theorem low_point {B y : ℝ} (hB : 1 ≤ B) (hy : 0 ≤ y) (hyB : y≤B) :
    spectralWeight y ≤ 0.71*widthKernel 1 y+
      (2/Real.pi)*cutoffIntegral B y+(2/3)*widthKernel B y := by
  have hB0 : 0<B := by linarith
  have hc : 2/Real.pi ≤ (2/3:ℝ) := by
    apply (div_le_iff₀ Real.pi_pos).2
    linarith [Real.pi_gt_three]
  have h := width_endpoint_ge hB0 (by rwa [abs_of_nonneg hy])
  have h1 := div_le_div_of_nonneg_right hc hB0.le
  have h2 := mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤2/3)
  have H : (2/Real.pi)/B ≤ (2/3)*widthKernel B y := by
    exact h1.trans (by simpa [div_eq_mul_inv] using h2)
  exact (finite_cutoff_kernel hB hy).trans (add_le_add_left H _)

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : 1<q) (hp : χ.IsPrimitive)

abbrev C := Carrier χ hq hp

def mult (r : C χ hq hp) : ℝ := zeroMultL χ r
def y (r : C χ hq hp) : ℝ := |(r:ℂ).im|

theorem mult_nonneg (r : C χ hq hp) : 0 ≤ mult χ hq hp r := by
  unfold mult
  positivity

theorem width_abs (w : ℝ) (r : C χ hq hp) :
    mult χ hq hp r*widthKernel w (y χ hq hp r) =
      widthTerm χ hq hp w r := by
  simp [mult,y,widthKernel,widthTerm,sq_abs]

-- Exact finite integral transport, before ANY comparison to the
-- infinite positive mass. All denominators are positive on Icc 1 B.
theorem finite_integral_identity {B : ℝ} (hB : 1≤B)
    (S : Finset (C χ hq hp)) :
    (∑ r ∈ S, mult χ hq hp r*((2/Real.pi)*cutoffIntegral B (y χ hq hp r))) =
      (1/Real.pi)*∫ w in Icc (1:ℝ) B,
        (∑ r ∈ S, widthTerm χ hq hp w r)/w := by
  classical
  have hterm : ∀ r ∈ S, IntegrableOn
      (fun w : ℝ => widthTerm χ hq hp w r/w) (Icc (1:ℝ) B) := by
    intro r hr
    have hc : ContinuousOn (fun w : ℝ => widthTerm χ hq hp w r/w)
        (Icc (1:ℝ) B) := by
      unfold widthTerm widthKernel
      apply ContinuousOn.div
      · apply continuousOn_const.mul
        apply ContinuousOn.div (continuousOn_const.mul continuousOn_id)
          ((continuousOn_id.pow 2).add continuousOn_const)
        intro w hw
        exact ne_of_gt (by have := hw.1; positivity)
      · exact continuousOn_id
      · intro w hw; linarith [hw.1]
    exact hc.integrableOn_compact isCompact_Icc
  have hsum : (fun w : ℝ => (∑ r ∈ S, widthTerm χ hq hp w r)/w) =
      fun w => ∑ r ∈ S, widthTerm χ hq hp w r/w := by
    funext w
    rw [Finset.sum_div]
  rw [hsum,integral_finset_sum S hterm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  unfold cutoffIntegral
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro w hw
  unfold widthTerm widthKernel mult y
  rw [sq_abs]
  have hw0 : w≠0 := by linarith [hw.1]
  field_simp [hw0,Real.pi_ne_zero] <;> ring

-- Low cutoff: pay the exact endpoint mass, not an independent count.
theorem low_spectral_finite
    (hGRH : ∀ r, IsNontrivialZeroL χ r → r.re=1/2)
    {B : ℝ} (hB : 1≤B) (S : Finset (C χ hq hp))
    (hS : ∀ r ∈ S, y χ hq hp r≤B)
    {F : ℝ → ℝ} (hF : IntegrableOn F (Icc (1:ℝ) B))
    (hcap : ∀ w ∈ Icc (1:ℝ) B, widthMass χ hq hp w/w≤F w) :
    (∑ r ∈ S, mult χ hq hp r*spectralWeight (y χ hq hp r)) ≤
      0.71*widthMass χ hq hp 1+(1/Real.pi)*∫ w in Icc (1:ℝ) B, F w+
      (2/3)*widthMass χ hq hp B := by
  have h1 := finite_width_mass_le χ hq hp hGRH (by norm_num : (0:ℝ)<1) S
  have hB0 : 0<B := by linarith
  have h2 := finite_width_mass_le χ hq hp hGRH hB0 S
  have hi := finite_width_integral_le χ hq hp hGRH hB S hF hcap
  have hpoint : ∀ r ∈ S,
      mult χ hq hp r*spectralWeight (y χ hq hp r) ≤
        0.71*widthTerm χ hq hp 1 r+
        mult χ hq hp r*((2/Real.pi)*cutoffIntegral B (y χ hq hp r))+
        (2/3)*widthTerm χ hq hp B r := by
    intro r hr
    have H := mul_le_mul_of_nonneg_left
      (low_point hB (abs_nonneg _) (hS r hr)) (mult_nonneg χ hq hp r)
    rw [mul_add,mul_add,
      show mult χ hq hp r*(0.71*widthKernel 1 (y χ hq hp r))=
        0.71*widthTerm χ hq hp 1 r by rw [← width_abs]; ring,
      show mult χ hq hp r*((2/3)*widthKernel B (y χ hq hp r))=
        (2/3)*widthTerm χ hq hp B r by rw [← width_abs]; ring] at H
    exact H
  have H := Finset.sum_le_sum hpoint
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    ← Finset.mul_sum,finite_integral_identity χ hq hp hB S] at H
  exact H.trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left h1 (by norm_num))
    (mul_le_mul_of_nonneg_left hi (by positivity)))
    (mul_le_mul_of_nonneg_left h2 (by norm_num)))

-- High cutoff: the exact clipped inverse receiver at B replaces
-- the endpoint penalty. N_S is the original cumulative mass of S.
theorem hybrid_spectral_finite
    (hGRH : ∀ r, IsNontrivialZeroL χ r → r.re=1/2)
    {B U : ℝ} (hB : 1≤B) (hBU : B≤U)
    (S : Finset (C χ hq hp))
    (hS : ∀ r ∈ S, y χ hq hp r≤U)
    {F : ℝ → ℝ} (hF : IntegrableOn F (Icc (1:ℝ) B))
    (hcap : ∀ w ∈ Icc (1:ℝ) B, widthMass χ hq hp w/w≤F w) :
    (∑ r ∈ S, mult χ hq hp r*spectralWeight (y χ hq hp r)) ≤
      0.71*widthMass χ hq hp 1+(1/Real.pi)*∫ w in Icc (1:ℝ) B, F w+
      cumulative S (y χ hq hp) (mult χ hq hp) U/U+
      ∫ t in Icc B U, cumulative S (y χ hq hp) (mult χ hq hp) t/t^2 := by
  have h1 := finite_width_mass_le χ hq hp hGRH (by norm_num : (0:ℝ)<1) S
  have hi := finite_width_integral_le χ hq hp hGRH hB S hF hcap
  have hpoint : ∀ r ∈ S,
      mult χ hq hp r*spectralWeight (y χ hq hp r) ≤
        0.71*widthTerm χ hq hp 1 r+
        mult χ hq hp r*((2/Real.pi)*cutoffIntegral B (y χ hq hp r))+
        mult χ hq hp r/max B (y χ hq hp r) := by
    intro r hr
    have H := mul_le_mul_of_nonneg_left
      (clipped_point hB (abs_nonneg _)) (mult_nonneg χ hq hp r)
    rw [mul_add,mul_add,
      show mult χ hq hp r*(0.71*widthKernel 1 (y χ hq hp r))=
        0.71*widthTerm χ hq hp 1 r by rw [← width_abs]; ring,
      show mult χ hq hp r*(1/max B (y χ hq hp r))=
        mult χ hq hp r/max B (y χ hq hp r) by ring] at H
    exact H
  have H := Finset.sum_le_sum hpoint
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    finite_integral_identity χ hq hp hB S,
    clipped_inverse_identity S (y χ hq hp) (mult χ hq hp)
      (by linarith : 0<B) hBU hS] at H
  have H' := H.trans (add_le_add_right (add_le_add
    (mul_le_mul_of_nonneg_left h1 (by norm_num))
    (mul_le_mul_of_nonneg_left hi (by positivity))) _)
  linarith only [H']

end Dashi.GRHEPFiniteWidthSpectralExact
