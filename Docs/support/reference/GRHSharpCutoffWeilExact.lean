import GRHSharpCutoffGlueExact
import Zeta23.ThmE.MainChi

/-! Direct same-object use of the original zeta23 Weil theorem.
This module belongs in the version-matched zeta23 workspace with the
cutoff reference sources available on LEAN_PATH. No replacement analytic
premise is introduced. Original Alpöge–Furman / Anthropic authorship and
zeta23 Apache-2.0 attribution retained. -/
noncomputable section
namespace Dashi.GRHSharpCutoffExact

open Zeta23 Zeta23.ThmE Complex MeasureTheory
open scoped BigOperators ArithmeticFunction

def cutoffGamma (κ q x h : ℕ) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) * ∫ r : ℝ, paperFT (cutoffTest x h) r *
    ((((Complex.digamma (1/4 + (κ : ℂ)/2 + I*r/2)).re +
      Real.log (q / Real.pi) : ℝ)) : ℂ)

theorem primitive_smoothed_exact {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1 < q) (hp : χ.IsPrimitive)
    (x h : ℕ) (hh : 0 < h) :
    smooth (twistedCoeff χ) x h =
      cutoffGamma (parity χ) q x h -
        ∑' ρ : (LZeros (LSeam_of hq hp)).carrier,
          ((LZeros (LSeam_of hq hp)).mult ρ : ℂ) *
            paperFT (cutoffTest x h) (gammaOf ρ) := by
  have hhR : (0:ℝ) < h := by exact_mod_cast hh
  have hxR : (0:ℝ) < (x:ℝ)+h := by positivity
  obtain ⟨_,he⟩ := EF_lit_chi_L hq hp (cutoffTest x h)
    (cutoffTest_contDiff x h) (cutoffTest_compact hhR hxR)
  change (∑' ρ : (LZeros (LSeam_of hq hp)).carrier,
    ((LZeros (LSeam_of hq hp)).mult ρ : ℂ) *
      paperFT (cutoffTest x h) (gammaOf ρ)) =
    -(∑' n : ℕ, weilPrimeTerm χ x h n) + cutoffGamma (parity χ) q x h at he
  rw [weilPrimeSum_eq_smooth χ x h hh] at he
  linear_combination he

theorem primitive_sharp_error {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1 < q) (hp : χ.IsPrimitive)
    (x h : ℕ) (hh : 0 < h) :
    ‖sharp (twistedCoeff χ) x -
      (cutoffGamma (parity χ) q x h -
        ∑' ρ : (LZeros (LSeam_of hq hp)).carrier,
          ((LZeros (LSeam_of hq hp)).mult ρ : ℂ) *
            paperFT (cutoffTest x h) (gammaOf ρ))‖ ≤
      (h:ℝ)*Real.log (x+h : ℕ) := by
  rw [← primitive_smoothed_exact χ hq hp x h hh, norm_sub_rev]
  exact twisted_boundary_norm χ x h

end Dashi.GRHSharpCutoffExact
