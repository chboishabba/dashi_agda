import Mathlib

/-! Exact scalar algebra for CS1–5, on the actual selected-link
dispersion and signed covariance consumer. Analytic gamma estimates,
original Haar disintegration and physical L5 are separate. See
Docs/physics/YMClayP408CoherentStapleShape20261215.md. -/
set_option autoImplicit false
namespace DASHI.YM.CoherentStapleShape

def dispersion (s b A C T : ℝ) : ℝ :=
  s^2*A+s*b*C+b^2*T

theorem homogeneousDispersion (s b A C T k : ℝ) :
    dispersion (k*s) (k*b) A C T = k^2 * dispersion s b A C T := by
  unfold dispersion
  ring

theorem isotropicSignedNumerator (b A C T : ℝ) :
    3*(6*b)*(b*(2*A+C))-24*dispersion b b A C T =
      6*b^2*(2*A-C-4*T) := by
  unfold dispersion
  ring

theorem shapeTangent (s b w u r B : ℝ)
    (hr : r=s*w+b*u) (hB : B=4*s+2*b) :
    B*w-4*r=2*b*(w-2*u) := by
  rw [hr,hB]
  ring

theorem commonShapeCancellation (s b qs qt : ℝ)
    (h : s*qs+b*qt=0) (hb : s=b) :
    b*(qs+qt)=0 := by
  rw [hb] at h
  linarith

theorem axisPairCancellation (AA BB CC AB AC BC : ℝ) :
    (-4*AA+2*BB+2*CC-AB-AC+2*BC)
    +(2*AA-4*BB+2*CC-AB+2*AC-BC)
    +(2*AA+2*BB-4*CC+2*AB-AC-BC)=0 := by ring

theorem weightedAxisCancellation (W AA BB CC AB AC BC : ℝ) :
    W*(-4*AA+2*BB+2*CC-AB-AC+2*BC)
    +W*(2*AA-4*BB+2*CC-AB+2*AC-BC)
    +W*(2*AA+2*BB-4*CC+2*AB-AC-BC)=0 := by ring

theorem invariantWeightRemoval (x y z W₁ W₂ W₃ Wbar : ℝ)
    (h : x+y+z=0) :
    W₁*x+W₂*y+W₃*z =
      (W₁-Wbar)*x+(W₂-Wbar)*y+(W₃-Wbar)*z := by
  calc
    W₁*x+W₂*y+W₃*z =
        (W₁-Wbar)*x+(W₂-Wbar)*y+(W₃-Wbar)*z
          +Wbar*(x+y+z) := by ring
    _ = _ := by rw [h, mul_zero, add_zero]

theorem fixedDirectionDoesNotCancel :
    (2:ℝ)+(-1)+(-1)=0 ∧ (1:ℝ)*2+0*(-1)+0*(-1)≠0 := by
  constructor <;> norm_num

end DASHI.YM.CoherentStapleShape
