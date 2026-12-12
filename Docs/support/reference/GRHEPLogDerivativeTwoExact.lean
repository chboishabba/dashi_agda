import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.DirichletContinuation

/-! EP Lemma 16, s=2, actual Mathlib LFunction receiver.
The remaining numerical series bound is explicit; the independently
executed integer certificate is not a Lean proof of that premise. -/
noncomputable section
namespace Dashi.GRHEPLogDerivativeTwoExact
open Complex ArithmeticFunction LSeries
open scoped LSeries.notation

theorem logDerivativeTwo_eq {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) :
    LSeries (↗χ * ↗Λ) (2:ℂ) =
      -deriv χ.LFunction (2:ℂ)/χ.LFunction (2:ℂ) := by
  have hs : 1 < (2:ℂ).re := by norm_num
  rw [χ.deriv_LFunction_eq_deriv_LSeries hs,χ.LFunction_eq_LSeries hs]
  exact DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs

theorem term_twist_norm_le {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖LSeries.term (↗χ * ↗Λ) (2:ℂ) n‖ ≤
      ‖LSeries.term (↗Λ) (2:ℂ) n‖ := by
  apply LSeries.norm_term_le
  change ‖χ (n:ZMod q)*(Λ n:ℂ)‖ ≤ ‖(Λ n:ℂ)‖
  rw [norm_mul]
  simpa using mul_le_mul_of_nonneg_right (χ.norm_le_one (n:ZMod q))
    (norm_nonneg (Λ n:ℂ))

def MangoldtTwoCap : Prop :=
  (∑' n : ℕ, ‖LSeries.term (↗Λ) (2:ℂ) n‖) < (0.570:ℝ)

theorem logDerivativeTwo_bound {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hcap : MangoldtTwoCap) :
    ‖deriv χ.LFunction (2:ℂ)/χ.LFunction (2:ℂ)‖ < (0.570:ℝ) := by
  have hs : 1 < (2:ℂ).re := by norm_num
  have hχ : Summable (fun n => ‖LSeries.term (↗χ * ↗Λ) (2:ℂ) n‖) :=
    (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs).norm
  have hΛ : Summable (fun n => ‖LSeries.term (↗Λ) (2:ℂ) n‖) :=
    (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).norm
  have h1 := norm_tsum_le_tsum_norm hχ
  have h2 := tsum_le_tsum (term_twist_norm_le χ) hχ hΛ
  have h3 : ‖LSeries (↗χ * ↗Λ) (2:ℂ)‖ < (0.570:ℝ) :=
    (h1.trans h2).trans_lt hcap
  rw [logDerivativeTwo_eq χ,neg_div,norm_neg] at h3
  exact h3

end Dashi.GRHEPLogDerivativeTwoExact
