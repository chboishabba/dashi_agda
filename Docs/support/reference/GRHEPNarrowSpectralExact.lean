import GRHEPNarrowCutoffExact
import GRHEPFiniteWidthSpectralExact

/-! DASHI / Johl Brown. The actual narrow finite spectral composition,
reusing the original finite width integration, multiplicity and clipped
Abel owners. This replaces their numerical lower width and endpoint
constant on the BMOR-free route. Source-written, unelaborated. -/
noncomputable section
namespace Dashi.GRHEPNarrowSpectralExact
open MeasureTheory Set Complex Zeta23 Zeta23.ThmE
open Dashi.GRHEPFiniteCutoffKernelExact Dashi.GRHEPVariableWidthMassExact
open Dashi.GRHEPRealMassExact Dashi.GRHEPBoundedHeightExact
open Dashi.GRHEPFiniteWidthSpectralExact Dashi.GRHEPNarrowCutoffExact
open Dashi.GRHEPShiftedCountExact

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : 1<q) (hp : χ.IsPrimitive)

-- Exact finite integral transport, before ANY comparison to the
-- infinite positive mass. All denominators are positive on Icc 1 B.
theorem narrow_finite_integral_identity {B : ℝ} (hB : b≤B)
    (S : Finset (C χ hq hp)) :
    (∑ r ∈ S, mult χ hq hp r*((2/Real.pi)*narrowIntegral B (y χ hq hp r))) =
      (1/Real.pi)*∫ w in Icc b B,
        (∑ r ∈ S, widthTerm χ hq hp w r)/w := by
  classical
  have hterm : ∀ r ∈ S, IntegrableOn
      (fun w : ℝ => widthTerm χ hq hp w r/w) (Icc b B) := by
    intro r hr
    have hc : ContinuousOn (fun w : ℝ => widthTerm χ hq hp w r/w)
        (Icc b B) := by
      unfold widthTerm widthKernel
      apply ContinuousOn.div
      · apply continuousOn_const.mul
        apply ContinuousOn.div (continuousOn_const.mul continuousOn_id)
          ((continuousOn_id.pow 2).add continuousOn_const)
        intro w hw
        exact ne_of_gt (by have hw0 := (by norm_num [b] : (0:ℝ)<b).trans_le hw.1; positivity)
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
  unfold narrowIntegral
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro w hw
  unfold widthTerm widthKernel mult y
  rw [sq_abs]
  have hw0 : w≠0 := by have hb0 : 0<b := by norm_num [b]; linarith [hw.1]
  field_simp [hw0,Real.pi_ne_zero] <;> ring

-- Low cutoff: pay the exact endpoint mass, not an independent count.
theorem narrow_low_spectral_finite
    (hGRH : ∀ r, IsNontrivialZeroL χ r → r.re=1/2)
    {B : ℝ} (hB : b≤B) (S : Finset (C χ hq hp))
    (hS : ∀ r ∈ S, y χ hq hp r≤B)
    {F : ℝ → ℝ} (hF : IntegrableOn F (Icc b B))
    (hcap : ∀ w ∈ Icc b B, widthMass χ hq hp w/w≤F w) :
    (∑ r ∈ S, mult χ hq hp r*spectralWeight (y χ hq hp r)) ≤
      0.402*widthMass χ hq hp b+(1/Real.pi)*∫ w in Icc b B, F w+
      (1/2)*widthMass χ hq hp B := by
  have h1 := finite_width_mass_le χ hq hp hGRH (by norm_num [b] : (0:ℝ)<b) S
  have hB0 : 0<B := (by norm_num [b] : (0:ℝ)<b).trans_le hB
  have h2 := finite_width_mass_le χ hq hp hGRH hB0 S
  have hi := finite_width_integral_le_from χ hq hp hGRH (by norm_num [b] : (0:ℝ)<b) hB S hF hcap
  have hpoint : ∀ r ∈ S,
      mult χ hq hp r*spectralWeight (y χ hq hp r) ≤
        0.402*widthTerm χ hq hp b r+
        mult χ hq hp r*((2/Real.pi)*narrowIntegral B (y χ hq hp r))+
        (1/2)*widthTerm χ hq hp B r := by
    intro r hr
    have H := mul_le_mul_of_nonneg_left
      (narrow_low_point hB (abs_nonneg _) (hS r hr)) (mult_nonneg χ hq hp r)
    rw [mul_add,mul_add,
      show mult χ hq hp r*(0.402*widthKernel b (y χ hq hp r))=
        0.402*widthTerm χ hq hp b r by rw [← width_abs]; ring,
      show mult χ hq hp r*((1/2)*widthKernel B (y χ hq hp r))=
        (1/2)*widthTerm χ hq hp B r by rw [← width_abs]; ring] at H
    exact H
  have H := Finset.sum_le_sum hpoint
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    ← Finset.mul_sum,narrow_finite_integral_identity χ hq hp hB S] at H
  exact H.trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left h1 (by norm_num))
    (mul_le_mul_of_nonneg_left hi (by positivity)))
    (mul_le_mul_of_nonneg_left h2 (by norm_num)))

-- High cutoff: the exact clipped inverse receiver at B replaces
-- the endpoint penalty. N_S is the original cumulative mass of S.
theorem narrow_hybrid_spectral_finite
    (hGRH : ∀ r, IsNontrivialZeroL χ r → r.re=1/2)
    {B U : ℝ} (hB : b≤B) (hBU : B≤U)
    (S : Finset (C χ hq hp))
    (hS : ∀ r ∈ S, y χ hq hp r≤U)
    {F : ℝ → ℝ} (hF : IntegrableOn F (Icc b B))
    (hcap : ∀ w ∈ Icc b B, widthMass χ hq hp w/w≤F w) :
    (∑ r ∈ S, mult χ hq hp r*spectralWeight (y χ hq hp r)) ≤
      0.402*widthMass χ hq hp b+(1/Real.pi)*∫ w in Icc b B, F w+
      cumulative S (y χ hq hp) (mult χ hq hp) U/U+
      ∫ t in Icc B U, cumulative S (y χ hq hp) (mult χ hq hp) t/t^2 := by
  have h1 := finite_width_mass_le χ hq hp hGRH (by norm_num [b] : (0:ℝ)<b) S
  have hi := finite_width_integral_le_from χ hq hp hGRH (by norm_num [b] : (0:ℝ)<b) hB S hF hcap
  have hpoint : ∀ r ∈ S,
      mult χ hq hp r*spectralWeight (y χ hq hp r) ≤
        0.402*widthTerm χ hq hp b r+
        mult χ hq hp r*((2/Real.pi)*narrowIntegral B (y χ hq hp r))+
        mult χ hq hp r/max B (y χ hq hp r) := by
    intro r hr
    have H := mul_le_mul_of_nonneg_left
      (narrow_clipped_point hB (abs_nonneg _)) (mult_nonneg χ hq hp r)
    rw [mul_add,mul_add,
      show mult χ hq hp r*(0.402*widthKernel b (y χ hq hp r))=
        0.402*widthTerm χ hq hp b r by rw [← width_abs]; ring,
      show mult χ hq hp r*(1/max B (y χ hq hp r))=
        mult χ hq hp r/max B (y χ hq hp r) by ring] at H
    exact H
  have H := Finset.sum_le_sum hpoint
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    narrow_finite_integral_identity χ hq hp hB S,
    clipped_inverse_identity S (y χ hq hp) (mult χ hq hp)
      ((by norm_num [b] : (0:ℝ)<b).trans_le hB) hBU hS] at H
  have H' := H.trans (add_le_add_right (add_le_add
    (mul_le_mul_of_nonneg_left h1 (by norm_num))
    (mul_le_mul_of_nonneg_left hi (by positivity))) _)
  linarith only [H']


-- For an exact original closed window U, the cumulative finite
-- subtype sum at t<=U equals the same closed multiplicity count.
theorem cumulative_closedCarrier {t U : ℝ} (ht : t≤U) :
    cumulative (closedCarrier χ hq hp U) (y χ hq hp) (mult χ hq hp) t =
      closedCount (LZeros (LSeam_of hq hp)) t := by
  classical
  unfold cumulative
  rw [← Finset.sum_filter]
  have he : (closedCarrier χ hq hp U).filter
      (fun r => y χ hq hp r≤t)=closedCarrier χ hq hp t := by
    ext r
    simp only [Finset.mem_filter,mem_closedCarrier,y]
    exact ⟨fun h => h.2,fun h => ⟨h.trans ht,h⟩⟩
  rw [he]
  exact closedCarrier_count χ hq hp t

end Dashi.GRHEPNarrowSpectralExact
