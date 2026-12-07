import GRHEPRealMassExact
import Mathlib

/-! Actual same-carrier cutoff correction for EP Theorem 29.
Original Ernvall-Hytönen–Palojärvi, PNT+, zeta23, Mathlib attribution
retained; Johl Brown / DASHI reflected mass transport.
Source-written, not kernel-elaborated. -/
noncomputable section
namespace Dashi.GRHEPContourBandMassExact
open Complex Zeta23 Zeta23.ThmE
open Dashi.GRHEPRealMassExact
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : 1 < q) (hp : χ.IsPrimitive)

-- No count authority: split the literal omitted finite family by
-- sign and use the earlier same-carrier near multiplicity theorem.
theorem signed_band_mass
    (hz : ∀ r, IsNontrivialZeroL χ r → r.re = 1/2)
    {T : ℝ} (hT : 1 ≤ T)
    (s : Finset (Carrier χ hq hp))
    (hs : ∀ r ∈ s, T-1 ≤ |(r:ℂ).im| ∧ |(r:ℂ).im| ≤ T+1) :
    (∑ r ∈ s, (zeroMultL χ r:ℝ)) ≤
      (13/12)*(mass χ hq hp T+mass χ hq hp (-T)) := by
  classical
  let p := fun r : Carrier χ hq hp => 0 ≤ (r:ℂ).im
  have hpos : ∀ r ∈ s.filter p, |(r:ℂ).im-T| ≤ 1 := by
    intro r hr
    obtain ⟨hrS,hrP⟩ := Finset.mem_filter.mp hr
    have H := hs r hrS
    rw [abs_of_nonneg hrP] at H
    exact abs_le.mpr ⟨by linarith [H.1],by linarith [H.2]⟩
  have hneg : ∀ r ∈ s.filter (fun r => ¬ p r), |(r:ℂ).im-(-T)| ≤ 1 := by
    intro r hr
    obtain ⟨hrS,hrP⟩ := Finset.mem_filter.mp hr
    have H := hs r hrS
    have hn : (r:ℂ).im ≤ 0 := le_of_lt (lt_of_not_ge hrP)
    rw [abs_of_nonpos hn] at H
    exact abs_le.mpr ⟨by linarith [H.2],by linarith [H.1]⟩
  have H1 := near_multiplicity_le χ hq hp hz T (s.filter p) hpos
  have H2 := near_multiplicity_le χ hq hp hz (-T)
    (s.filter (fun r => ¬ p r)) hneg
  have hsplit :
      (∑ r ∈ s.filter p, (zeroMultL χ r:ℝ)) +
        (∑ r ∈ s.filter (fun r => ¬ p r), (zeroMultL χ r:ℝ)) =
      ∑ r ∈ s, (zeroMultL χ r:ℝ) :=
    Finset.sum_filter_add_sum_filter_not s p _
  linarith

theorem signed_band_uniform
    (hz : ∀ r, IsNontrivialZeroL χ r → r.re = 1/2)
    {T M : ℝ} (hT : 1 ≤ T)
    (s : Finset (Carrier χ hq hp))
    (hs : ∀ r ∈ s, T-1 ≤ |(r:ℂ).im| ∧ |(r:ℂ).im| ≤ T+1)
    (hplus : mass χ hq hp T ≤ M)
    (hminus : mass χ hq hp (-T) ≤ M) :
    (∑ r ∈ s, (zeroMultL χ r:ℝ)) ≤ (13/6)*M := by
  have H := signed_band_mass χ hq hp hz hT s hs
  linarith

-- Scalar kernel for the compact replay: no log-count source assumption.
def horizontalMassBudget (M h : ℝ) : ℝ :=
  (169/72)*M^2+(65/12)*M+1+6/h^2+3*Real.pi/(4*h)

theorem horizontalMassBudget_expand (M h : ℝ) :
    horizontalMassBudget M h =
      2*((13/12)*M)*((13/12)*M+1)+(13/4)*M+1+
        6/h^2+3*Real.pi/(4*h) := by
  unfold horizontalMassBudget
  ring

-- Q-shift makes the local interval certificate a polynomial on a ray.
theorem quadratic_ray {A B C Q : ℝ} (hQ : 1 ≤ Q)
    (hA : 0 < A) (hB : 0 < 2*A+B) (hC : 0 < A+B+C) :
    0 < A*Q^2+B*Q+C := by
  have h : 0 ≤ Q-1 := by linarith
  have h1 := mul_nonneg hA.le (sq_nonneg (Q-1))
  have h2 := mul_nonneg hB.le h
  have he : A*Q^2+B*Q+C =
      A*(Q-1)^2+(2*A+B)*(Q-1)+(A+B+C) := by ring
  rw [he]
  linarith

end Dashi.GRHEPContourBandMassExact
