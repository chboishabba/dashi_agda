import T5E8ComplexEigen
import Integration.BishopVendoredTranscendentalExtraction

/- Johl Brown / DASHI: consume the existing dashi_lean4 convergence compiler
   at 126aaa72dbb7353be42f913122de1b36f2475a46. Machin and classical
   arctangent/Euler identities retain prior art. Compile with both Lean
   source roots available. Source-written, not kernel-run; does not fabricate
   the serialized Agda convergence mirror or native Agda limit equality. -/
namespace DASHI.T5E8BishopPhaseReceiver
noncomputable section
open Integration.BishopVendoredRealEvaluation
open Integration.BishopVendoredOrderConvergenceEvaluation
open Integration.BishopVendoredTranscendentalExtraction
open Integration.BishopVendoredMachinPiSemantics
open DASHI.T5E8ComplexEigen

def imaginaryExpEval (A : VendoredArithmeticMirror)
    (T : VendoredTranscendentalMirror A) (x : RegularRatReal) : ℂ :=
  Complex.mk
    (eval (A.mul (T.expB A.zero) (T.cosB x)))
    (eval (A.mul (T.expB A.zero) (T.sinB x)))

theorem imaginaryExpEval_eq (A : VendoredArithmeticMirror)
    (T : VendoredTranscendentalMirror A) (x : RegularRatReal) :
    imaginaryExpEval A T x = Complex.exp ((eval x : ℂ) * Complex.I) := by
  apply Complex.ext <;>
    simp [imaginaryExpEval, A.eval_mul, T.eval_exp, T.eval_cos,
      T.eval_sin, A.eval_zero]

def angleB (A : VendoredArithmeticMirror)
    (C : VendoredTranscendentalConvergenceMirror A) : RegularRatReal :=
  A.mul (rational (1 / 15 : ℚ)) (machinPiB A C.machinMirror)

theorem angleB_eval (A : VendoredArithmeticMirror)
    (C : VendoredTranscendentalConvergenceMirror A) :
    eval (angleB A C) = Real.pi / 15 := by
  rw [angleB, A.eval_mul, eval_rational, eval_machinPi_eq_real_pi]
  norm_num <;> ring

def phaseB (A : VendoredArithmeticMirror)
    (C : VendoredTranscendentalConvergenceMirror A) : ℂ :=
  imaginaryExpEval A (semanticMirrorFromConvergence A C) (angleB A C)

theorem phaseB_eq (A : VendoredArithmeticMirror)
    (C : VendoredTranscendentalConvergenceMirror A) :
    phaseB A C = primitivePhase := by
  rw [phaseB, imaginaryExpEval_eq, angleB_eval]
  unfold primitivePhase
  congr 1
  push_cast
  ring

theorem phaseB_primitive (A : VendoredArithmeticMirror)
    (C : VendoredTranscendentalConvergenceMirror A) :
    IsPrimitiveRoot (phaseB A C) 30 := by
  rw [phaseB_eq]
  exact primitivePhase_spec

theorem sourceModesRecover (A : VendoredArithmeticMirror)
    (C : VendoredTranscendentalConvergenceMirror A) (x : V) :
    reconstruct (phaseB A C) (modeRead (phaseB A C) x) = x := by
  rw [phaseB_eq]
  exact reconstruct_read _ primitivePhase_phi x

theorem doubleAtanCayley (t : ℝ) :
    Complex.exp (((2 * Real.arctan t : ℝ) : ℂ) * Complex.I) =
      Complex.mk ((1 - t^2)/(1+t^2)) (2*t/(1+t^2)) := by
  have hpos : 0 < 1 + t^2 := by positivity
  have hs : Real.sqrt (1+t^2)^2 = 1+t^2 := Real.sq_sqrt hpos.le
  have hn : Real.sqrt (1+t^2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  apply Complex.ext
  · simp only [Complex.exp_ofReal_mul_I_re]
    change Real.cos (2 * Real.arctan t) = (1-t^2)/(1+t^2)
    rw [Real.cos_two_mul, Real.cos_sq_arctan]
    field_simp <;> ring
  · simp only [Complex.exp_ofReal_mul_I_im]
    change Real.sin (2 * Real.arctan t) = 2*t/(1+t^2)
    rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
    field_simp <;> nlinarith [hs]

theorem sourceFiveCayley (A : VendoredArithmeticMirror)
    (C : VendoredTranscendentalConvergenceMirror A) :
    imaginaryExpEval A (semanticMirrorFromConvergence A C)
      (A.add C.machinMirror.atanOneFifth C.machinMirror.atanOneFifth) =
        Complex.mk (12/13) (5/13) := by
  rw [imaginaryExpEval_eq, A.eval_add, eval_atanOneFifth, ← two_mul]
  convert doubleAtanCayley (1/5) using 1 <;> norm_num

theorem source239Cayley (A : VendoredArithmeticMirror)
    (C : VendoredTranscendentalConvergenceMirror A) :
    imaginaryExpEval A (semanticMirrorFromConvergence A C)
      (A.add C.machinMirror.atanOneTwoHundredThirtyNinth
        C.machinMirror.atanOneTwoHundredThirtyNinth) =
        Complex.mk (28560/28561) (239/28561) := by
  rw [imaginaryExpEval_eq, A.eval_add, eval_atanOneTwoHundredThirtyNinth, ← two_mul]
  convert doubleAtanCayley (1/239) using 1 <;> norm_num

end
end DASHI.T5E8BishopPhaseReceiver
