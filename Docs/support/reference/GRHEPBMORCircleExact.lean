import Mathlib
import GRHEPBMORBacklundGeometryExact

/-! BMOR Definition 5.9 and the elementary primitives underlying
Definition 5.12 and Proposition 5.13. Bennett–Martin–O'Bryant–
Rechnitzer attribution retained (Math. Comp. 90 (2021)).
DASHI scalar transport; source-written, not elaborated. -/
noncomputable section
namespace Dashi.GRHEPBMORCircleExact
open Real MeasureTheory

def Lstar (j c r θ : ℝ) : ℝ :=
  2*r*sin θ-4+(7/19)*((j+c+r*cos θ)^2+(r*sin θ-2)^2)

def coeffA (j c r : ℝ) : ℝ :=
  -4+(7/19)*((j+c)^2+r^2+4)

def coeffB (j c r : ℝ) : ℝ := (14/19)*r*(j+c)
def coeffC (r : ℝ) : ℝ := (10/19)*r

theorem Lstar_affine (j c r θ : ℝ) :
    Lstar j c r θ = coeffA j c r + coeffB j c r*cos θ + coeffC r*sin θ := by
  unfold Lstar coeffA coeffB coeffC
  have H : r^2*(sin θ^2+cos θ^2) = r^2*1 := by rw [sin_sq_add_cos_sq]
  nlinarith

-- Pointwise bound on L_j from BMOR. Write H=T+2, y=r sin θ.
-- The quadratic remainder is nonnegative; only that term uses 1/H<=7/19.
theorem log_circle_bound (x y T : ℝ) (hT : 5/7 ≤ T)
    (hN : 0 < x^2+(T+y)^2) :
    log ((x^2+(T+y)^2)/(T+2)^2) ≤
      (2*y-4+(7/19)*(x^2+(y-2)^2))/(T+2) := by
  have hH : 0 < T+2 := by linarith
  have hH2 : 0 < (T+2)^2 := by positivity
  have H := log_le_sub_one_of_pos (div_pos hN hH2)
  have hrem : 0 ≤ x^2+(y-2)^2 := by positivity
  have hI : 1/(T+2) ≤ (7/19:ℝ) := by
    apply (div_le_iff₀ hH).2
    linarith
  have hmul := mul_le_mul_of_nonneg_right hI hrem
  have he : (x^2+(T+y)^2)/(T+2)^2-1 =
      (2*y-4+(x^2+(y-2)^2)/(T+2))/(T+2) := by
    field_simp [hH.ne'] <;> ring
  apply H.trans
  rw [he]
  apply div_le_div_of_nonneg_right _ hH.le
  rw [div_eq_mul_inv,one_div] at *
  nlinarith

-- One primitive handles all affine cosine weighted L*_j terms.
def primitive (A B C a b θ : ℝ) : ℝ :=
  a*A*θ+(a*B+b*A)*sin θ-a*C*cos θ+
    b*B*(θ/2+sin (2*θ)/4)+b*C*(sin θ)^2/2

theorem hasDerivAt_primitive (A B C a b θ : ℝ) :
    HasDerivAt (primitive A B C a b)
      ((a+b*cos θ)*(A+B*cos θ+C*sin θ)) θ := by
  have hθ := hasDerivAt_id θ
  have hs := Real.hasDerivAt_sin θ
  have hc := Real.hasDerivAt_cos θ
  have hs2 := (Real.hasDerivAt_sin (2*θ)).comp θ (hθ.const_mul 2)
  have h1 := hθ.const_mul (a*A)
  have h2 := hs.const_mul (a*B+b*A)
  have h3 := hc.const_mul (a*C)
  have h4 := ((hθ.div_const 2).add (hs2.div_const 4)).const_mul (b*B)
  have h5 := ((hs.pow 2).const_mul (b*C)).div_const 2
  convert (((h1.add h2).sub h3).add h4).add h5 using 1
  · rfl
  · rw [Real.cos_two_mul]
    have H : b*B*(sin θ^2+cos θ^2) = b*B*1 := by rw [sin_sq_add_cos_sq]
    nlinarith

theorem integral_affine_Lstar (j c r a b lo hi : ℝ) (h : lo ≤ hi) :
    (∫ θ in lo..hi, (a+b*cos θ)*Lstar j c r θ) =
      primitive (coeffA j c r) (coeffB j c r) (coeffC r) a b hi -
      primitive (coeffA j c r) (coeffB j c r) (coeffC r) a b lo := by
  have hcont : Continuous (fun θ => (a+b*cos θ)*Lstar j c r θ) := by
    unfold Lstar
    fun_prop
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ _ => ?_) (hcont.intervalIntegrable lo hi)
  rw [Lstar_affine]
  exact hasDerivAt_primitive _ _ _ _ _ _

-- Scalar positivity behind BMOR Lemma 5.14's convexity proof.
-- Cosine lower bound -.505 and log 2 lower bound .69 are independently
-- certified by rational Taylor / atanh bounds, not admitted here.
theorem convexity_scalar (x L : ℝ) (hx : -(101/200:ℝ) ≤ x)
    (hx1 : x ≤ 1) (hL : (69/100:ℝ) ≤ L) :
    0 ≤ x+L*(1-x^2) := by
  have h0 : 0 ≤ 1-x^2 := by
    nlinarith [mul_nonneg (show 0 ≤ 1-x by linarith) (show 0 ≤ 1+x by linarith)]
  by_cases H : 0 ≤ x
  · exact add_nonneg H (mul_nonneg (by linarith) h0)
  · have hx2 : x^2 ≤ (101/200:ℝ)^2 := by
      nlinarith [mul_nonneg (show 0 ≤ 101/200+x by linarith) (show 0 ≤ 101/200-x by linarith)]
    have hl := mul_le_mul_of_nonneg_right hL h0
    linarith

-- Explicit weight nonnegativity for the three left/central slabs.
theorem central_weight_nonneg {η σ : ℝ} (h : σ ≤ 1+η) :
    0 ≤ (1+η-σ)/4 := by linarith

theorem shell_weight_nonneg {σ j : ℝ} (h : σ ≤ -j+1/2) :
    0 ≤ (1-2*σ-2*j)/4 := by linarith

end Dashi.GRHEPBMORCircleExact
