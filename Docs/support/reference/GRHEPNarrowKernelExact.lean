import GRHEPFiniteCutoffKernelExact

/-! DASHI / Johl Brown. Exact rational positivity certificate for the
narrow real-width spectral kernel b=13/20, c=.402. Finite arctangent
integrals only; no improper Stieltjes substitution. All polynomial
identities are checked by ring; SymPy was used to discover the
nonnegative coefficients. Source-written, unelaborated. -/
noncomputable section
namespace Dashi.GRHEPNarrowKernelExact
open MeasureTheory Set
open Dashi.GRHEPFiniteCutoffKernelExact Dashi.GRHEPVariableWidthMassExact

theorem small_poly {u : ℝ} (hu : 0≤u) (h1 : u≤1) :
    (1+u)^2 ≤ ((10/13:ℝ)^2+u)*
      (0.804+(7/11)*(1-u/3)*(1+u))^2 := by
  have he : ((10/13:ℝ)^2+u)*(0.804+(7/11)*(1-u/3)*(1+u))^2-(1+u)^2 =
      (2908896/12780625:ℝ)*(1-u)^5+
      (7422256147/3834187500:ℝ)*u*(1-u)^4+
      (15626996566/2875640625:ℝ)*u^2*(1-u)^3+
      (12319977941/1917093750:ℝ)*u^3*(1-u)^2+
      (2877401522/958546875:ℝ)*u^4*(1-u)+
      (3985737341/11502562500:ℝ)*u^5 := by ring
  have h0 : 0≤1-u := sub_nonneg.mpr h1
  have H : 0≤((10/13:ℝ)^2+u)*(0.804+(7/11)*(1-u/3)*(1+u))^2-(1+u)^2 := by
    rw [he]
    positivity
  linarith

theorem large_poly {u : ℝ} (hu : 0≤u) (h1 : u≤1) :
    0≤0.804-0.637*(1+u^2)*(1-u^2/3+u^4/5)+u*(1+u^2)/5 := by
  have he : (0.804:ℝ)-0.637*(1+u^2)*(1-u^2/3+u^4/5)+u*(1+u^2)/5 =
      (167/1000:ℝ)*(1-u)^6+(601/500:ℝ)*u*(1-u)^5+
      (9241/3000:ℝ)*u^2*(1-u)^4+(2881/750:ℝ)*u^3*(1-u)^3+
      (39629/15000:ℝ)*u^4*(1-u)^2+(2683/2500:ℝ)*u^5*(1-u)+
      (749/7500:ℝ)*u^6 := by ring
  have h0 : 0≤1-u := sub_nonneg.mpr h1
  rw [he]
  positivity

theorem sqrt_chord_poly {u : ℝ} (hu : 0≤u) (h1 : u≤1) :
    1≤(1+(10/13:ℝ)^2*u)*(1-u/5)^2 := by
  have he : (1+(10/13:ℝ)^2*u)*(1-u/5)^2-1 =
      (162/845:ℝ)*u*(1-u)^2+(789/4225:ℝ)*u^2*(1-u)+
      (79/4225:ℝ)*u^3 := by ring
  have h0 : 0≤1-u := sub_nonneg.mpr h1
  have H : 0≤(1+(10/13:ℝ)^2*u)*(1-u/5)^2-1 := by rw [he]; positivity
  linarith

theorem arctan_taylor_bounds {t : ℝ} (ht : 0≤t) :
    t-t^3/3≤Real.arctan t ∧ Real.arctan t≤t-t^3/3+t^5/5 := by
  have hmid : Continuous (fun x : ℝ => 1/(1+x^2)) :=
    continuous_const.div (continuous_const.add (continuous_id.pow 2))
      (fun x => by positivity)
  have hlo : Continuous (fun x : ℝ => 1-x^2) := by fun_prop
  have hhi : Continuous (fun x : ℝ => 1-x^2+x^4) := by fun_prop
  have hL := intervalIntegral.integral_mono_on ht
    (hlo.intervalIntegrable 0 t) (hmid.intervalIntegrable 0 t)
    (fun x _ => (le_div_iff₀ (by positivity : (0:ℝ)<1+x^2)).2
      (by nlinarith [pow_nonneg (sq_nonneg x) 2]))
  have hU := intervalIntegral.integral_mono_on ht
    (hmid.intervalIntegrable 0 t) (hhi.intervalIntegrable 0 t)
    (fun x _ => (div_le_iff₀ (by positivity : (0:ℝ)<1+x^2)).2
      (by nlinarith [pow_nonneg (sq_nonneg x) 3]))
  have h2 := (continuous_id.pow 2).intervalIntegrable (0:ℝ) t
  have h4 := (continuous_id.pow 4).intervalIntegrable (0:ℝ) t
  rw [intervalIntegral.integral_sub intervalIntegrable_const h2,
    integral_one,integral_pow,integral_one_div_one_add_sq,
    Real.arctan_zero] at hL
  rw [integral_one_div_one_add_sq,Real.arctan_zero,
    intervalIntegral.integral_add (hlo.intervalIntegrable 0 t) h4,
    intervalIntegral.integral_sub intervalIntegrable_const h2,
    integral_one,integral_pow,integral_pow] at hU
  constructor <;> norm_num at * <;> linarith

theorem coefficient_pi :
    (7/11:ℝ)≤2/Real.pi ∧ 2/Real.pi≤(0.637:ℝ) := by
  constructor
  · apply (le_div_iff₀ Real.pi_pos).2
    linarith [Real.pi_lt_d4]
  · apply (div_le_iff₀ Real.pi_pos).2
    linarith [Real.pi_gt_d2]

-- A general positive-square cancellation, used instead of a numerical
-- sqrt comparison.
theorem le_of_nonneg_sq {a b : ℝ} (ha : 0≤a) (hb : 0≤b)
    (h : a^2≤b^2) : a≤b := by
  by_contra! hn
  have H := mul_pos (sub_pos.mpr hn) (show 0<a+b by linarith)
  nlinarith only [H,h]

theorem scaled_small {t : ℝ} (ht : 0<t) (h1 : t≤1) :
    1/Real.sqrt ((10/13:ℝ)^2+t^2) ≤
      0.804/(1+t^2)+(2/Real.pi)*(Real.arctan t/t) := by
  have hu : 0≤t^2 := sq_nonneg _
  have hU : t^2≤1 := by nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show 0≤1+t by positivity)]
  let A : ℝ := 0.804+(7/11)*(1-t^2/3)*(1+t^2)
  let B : ℝ := Real.sqrt ((10/13:ℝ)^2+t^2)
  have hB : 0<B := Real.sqrt_pos.2 (by positivity)
  have hA : 0≤A := by
    dsimp [A]
    have : 0≤1-t^2/3 := by linarith
    positivity
  have hBs : B^2=(10/13:ℝ)^2+t^2 := Real.sq_sqrt (by positivity)
  have H := small_poly hu hU
  have hs : (1+t^2)^2≤(A*B)^2 := by
    calc
      _ ≤ ((10/13:ℝ)^2+t^2)*A^2 := H
      _ = (A*B)^2 := by rw [mul_pow,hBs]; ring
  have hab := le_of_nonneg_sq (by positivity) (mul_nonneg hA hB.le) hs
  have hrat : 1/B≤A/(1+t^2) :=
    (div_le_div_iff₀ hB (by positivity)).2 (by simpa [mul_comm] using hab)
  have htaylor := (arctan_taylor_bounds ht.le).1
  have ht' : 1-t^2/3≤Real.arctan t/t := by
    apply (le_div_iff₀ ht).2
    nlinarith only [htaylor]
  have hh : (7/11:ℝ)*(1-t^2/3)≤(2/Real.pi)*(Real.arctan t/t) :=
    mul_le_mul coefficient_pi.1 ht' (by linarith) (by positivity)
  calc
    _ ≤ A/(1+t^2) := hrat
    _ = 0.804/(1+t^2)+(7/11)*(1-t^2/3) := by
      dsimp [A]; field_simp <;> ring
    _ ≤ _ := add_le_add_left hh _

theorem scaled_large {t : ℝ} (ht : 1≤t) :
    1/Real.sqrt ((10/13:ℝ)^2+t^2) ≤
      0.804/(1+t^2)+(2/Real.pi)*(Real.arctan t/t) := by
  let v : ℝ := 1/t
  have ht0 : 0<t := by linarith
  have hv : 0<v := one_div_pos.mpr ht0
  have hv1 : v≤1 := by dsimp [v]; exact (div_le_iff₀ ht0).2 (by linarith)
  have hu : 0≤v^2 := sq_nonneg _
  have hU : v^2≤1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hv1) (show 0≤1+v by positivity)]
  let B : ℝ := Real.sqrt (1+(10/13:ℝ)^2*v^2)
  have hB : 0<B := Real.sqrt_pos.2 (by positivity)
  have hBs : B^2=1+(10/13:ℝ)^2*v^2 := Real.sq_sqrt (by positivity)
  have hC : 0≤1-v^2/5 := by linarith
  have hs : (1:ℝ)^2≤((1-v^2/5)*B)^2 := by
    rw [mul_pow,hBs]
    nlinarith only [sqrt_chord_poly hu hU]
  have hsq := le_of_nonneg_sq (by norm_num : (0:ℝ)≤1) (mul_nonneg hC hB.le) hs
  have hchord : 1/B≤1-v^2/5 := (div_le_iff₀ hB).2 hsq
  have hscale : Real.sqrt ((10/13:ℝ)^2+t^2)=t*B := by
    have he : (10/13:ℝ)^2+t^2=t^2*(1+(10/13:ℝ)^2*v^2) := by
      dsimp [v]; field_simp [ht0.ne'] <;> ring
    rw [he,Real.sqrt_mul (sq_nonneg t),Real.sqrt_sq_eq_abs,abs_of_pos ht0]
    rfl
  have hweight : 1/Real.sqrt ((10/13:ℝ)^2+t^2)≤v*(1-v^2/5) := by
    rw [hscale]
    change 1/(t*B)≤(1/t)*(1-v^2/5)
    rw [one_div_mul_one_div.symm]
    exact mul_le_mul_of_nonneg_left hchord (one_div_nonneg.mpr ht0.le)
  have hpol := large_poly hv.le hv1
  -- Use the already established positive polynomial after clearing
  -- its strictly positive denominator.
  have hpoly : 0.637*(1-v^2/3+v^4/5)-v/5≤0.804/(1+v^2) := by
    apply (le_div_iff₀ (by positivity : (0:ℝ)<1+v^2)).2
    nlinarith only [hpol]
  have hat := (arctan_taylor_bounds hv.le).2
  have hA : 0≤Real.arctan v := by
    exact Real.arctan_nonneg.mpr hv.le
  have hAt : (2/Real.pi)*Real.arctan v≤0.637*(v-v^3/3+v^5/5) :=
    mul_le_mul coefficient_pi.2 hat hA (by norm_num)
  have hinv : Real.arctan t=Real.pi/2-Real.arctan v := by
    have H := Real.arctan_inv_of_pos ht0
    dsimp [v]
    linarith [H]
  have he : 0.804/(1+t^2)+(2/Real.pi)*(Real.arctan t/t) =
      v+v^2*(0.804/(1+v^2))-(2/Real.pi)*v*Real.arctan v := by
    rw [hinv]
    dsimp [v]
    field_simp [ht0.ne',Real.pi_ne_zero] <;> ring
  rw [he]
  have H1 := mul_le_mul_of_nonneg_left hAt hv.le
  have H2 := mul_le_mul_of_nonneg_left hpoly hu
  nlinarith only [hweight,H1,H2]

end Dashi.GRHEPNarrowKernelExact
