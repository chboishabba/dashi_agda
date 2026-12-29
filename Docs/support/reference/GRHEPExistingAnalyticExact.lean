import Zeta23.ThmE.FullLineChiProof
import Zeta23.ThmE.FullLineChi
import Zeta23.ThmE.GammaSideChi
import Zeta23.Analytic.RectangleLogDeriv
import Mathlib.Tactic

/-! Direct consumers of the existing zeta23 proof bodies for the EP
Perron route. No new zero list, local partial-fraction hypothesis,
or Gamma transport axiom. Original Alpöge–Furman / Anthropic authorship
and Apache-2.0 attribution retained. DASHI owns this composition.
This is a version-matched source candidate, not a kernel receipt. -/

noncomputable section
namespace Dashi.GRHEPExistingAnalyticExact
open Complex Zeta23 Zeta23.ThmE DirichletCharacter
open scoped ArithmeticFunction

-- Direct good-height owner: no independent gap construction.
theorem perron_good_height {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1 < q) (hp : χ.IsPrimitive) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, 7 ≤ j →
      ∃ R : ℝ, (j : ℝ) ≤ R ∧ R ≤ (j : ℝ)+1 ∧
        ∀ s : ℂ, (s.im = R ∨ s.im = -R) → 1/2 ≤ s.re → s.re ≤ 2 →
          χ.LFunction s ≠ 0 ∧
          ‖logDeriv χ.LFunction s‖ ≤
            C * (Real.log ((q:ℝ)*((j:ℝ)+3)))^2 :=
  good_heights_chi hq hp

theorem perron_right_bound {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1 < q) (hp : χ.IsPrimitive)
    {c : ℝ} (hc : 1 < c) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ,
      ‖logDeriv χ.LFunction ((c:ℂ)+t*I)‖ ≤ M :=
  norm_logDeriv_L_le_of_one_lt_re (ne_one_of_primitive hq hp) hc

-- The source in the finite-height Perron integrand is literally the
-- twisted von Mangoldt series, not a separately supplied function.
theorem perron_integrand_source {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1 < q) (hp : χ.IsPrimitive)
    (x : ℝ) {s : ℂ} (hs : 1 < s.re) :
    (-logDeriv χ.LFunction s)*((x:ℂ)^s/s) =
      LSeries (fun n : ℕ => (χ n : ℂ)*(Λ n : ℂ)) s*((x:ℂ)^s/s) := by
  rw [neg_logDeriv_LFunction_eq (ne_one_of_primitive hq hp) hs]

-- Cancel the conductor and pi constants by actual arch factor
-- identities, before any global Hadamard representation is used.
theorem completed_paired_arch {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1 < q) (hp : χ.IsPrimitive)
    {s w : ℂ} (hs : 0 < s.re) (hw : 0 < w.re)
    (hsL : χ.LFunction s ≠ 0) (hwL : χ.LFunction w ≠ 0) :
    logDeriv (completedLSym χ) s-logDeriv (completedLSym χ) w =
      (logDeriv χ.LFunction s-logDeriv χ.LFunction w) +
      (Complex.digamma ((s+(parity χ:ℂ))/2)-
        Complex.digamma ((w+(parity χ:ℂ))/2))/2 := by
  have hn := ne_one_of_primitive hq hp
  have h1 := logDeriv_completedLSym_sub_L hq hn hs hsL
  have h2 := logDeriv_completedLSym_sub_L hq hn hw hwL
  rw [logDeriv_archChi q (parity χ) hs] at h1
  rw [logDeriv_archChi q (parity χ) hw] at h2
  linear_combination h1-h2

-- The exact completed actor has the same zeros and same multiplicities
-- as the original uncompleted L-function on the actual carrier.
theorem completed_zero_and_mult {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1 < q) (hp : χ.IsPrimitive)
    {r : ℂ} (hr : IsNontrivialZeroL χ r) :
    completedLSym χ r = 0 ∧
      analyticOrderNatAt (completedLSym χ) r = zeroMultL χ r :=
  ⟨(completedLSym_eq_zero_iff hq hp).2 hr,
    analyticOrderNatAt_completedLSym hq (ne_one_of_primitive hq hp) hr.2.1⟩

end Dashi.GRHEPExistingAnalyticExact
