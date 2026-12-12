import GRHEPParityExact
import Mathlib

/-! Original EP Theorem 3 odd-character average and Theorem 1 signed
scalar remainder. Ernvall-Hytönen–Palojärvi arXiv:2003.01925v4,
pp.40–46; classical partial summation and Mathlib contributors.
Johl Brown / DASHI direct composition. Source-written, not elaborated.
Analytic Laurent and pointwise contour estimates remain explicit. -/
noncomputable section
namespace Dashi.GRHEPProgressionReceiverExact
open Complex
open Dashi.GRHEPParityExact

-- Do not deduplicate primitive characters after mapping to conductors.
-- The source owner is the original level-q character population.
theorem odd_average_le {q : ℕ} [NeZero q] (hq : 3 ≤ q)
    (f : DirichletCharacter ℂ q → ℝ) (B : ℝ)
    (hB : ∀ χ, χ.primitiveCharacter.Odd → f χ ≤ B) :
    (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q =>
      χ.primitiveCharacter.Odd), f χ) / (q.totient : ℝ) ≤ B/2 := by
  classical
  let S := Finset.univ.filter (fun χ : DirichletCharacter ℂ q =>
    χ.primitiveCharacter.Odd)
  have hc : 2*S.card = q.totient := primitive_odd_census hq
  have hqpos : 0 < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (show 0 < q by omega)
  have hcr : (2:ℝ)*(S.card:ℝ) = (q.totient:ℝ) := by exact_mod_cast hc
  change (∑ χ ∈ S, f χ)/(q.totient:ℝ) ≤ B/2
  apply (div_le_iff₀ hqpos).2
  calc
    _ ≤ ∑ χ ∈ S, B := Finset.sum_le_sum (fun χ hχ =>
      hB χ (Finset.mem_filter.mp hχ).2)
    _ = (S.card:ℝ)*B := by simp
    _ = B/2*(q.totient:ℝ) := by rw [← hcr]; ring

-- The previous actual reflected mass/Laurent argument supplies this
-- per-character bound once the Hadamard and right-line caps elaborate.
-- Using |F(2)| <= 1 avoids the sharper .570 numerical input here.
theorem uniform_odd_laurent_receiver {q : ℕ} [NeZero q] (hq : 3 ≤ q)
    (f : DirichletCharacter ℂ q → ℝ)
    (h : ∀ χ, χ.primitiveCharacter.Odd →
      f χ ≤ 2*Real.log (χ.conductor:ℝ)+8) :
    (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q =>
      χ.primitiveCharacter.Odd), f χ)/(q.totient:ℝ) ≤ Real.log q+4 := by
  have H := odd_average_le hq f (2*Real.log (q:ℝ)+8) (fun χ hχ => by
    have hd : 0 < χ.conductor :=
      Nat.pos_of_ne_zero (χ.conductor_ne_zero (NeZero.ne q))
    have hl : χ.conductor ≤ q := Nat.le_of_dvd (by omega) χ.conductor_dvd_level
    have hlog := Real.log_le_log (show 0 < (χ.conductor:ℝ) by exact_mod_cast hd)
      (show (χ.conductor:ℝ) ≤ q by exact_mod_cast hl)
    linarith [h χ hχ])
  linarith

def uniformR (Q : ℝ) : ℝ := 4.179*Q+108.563

theorem uniform_R_receiver {Q O : ℝ} (hO : O ≤ Q+4) :
    3.179*Q+104.563+O ≤ uniformR Q := by
  unfold uniformR
  linarith

-- Direct signed partial-summation remainder, no piecewise q estimate.
-- W=e^(L/4)/L, Z=e^(L/4)/L^2 and v=log L in the actual consumer.
theorem signed_remainder {Q W Z v : ℝ}
    (hQ : 0 ≤ Q) (hW : (0.67:ℝ) ≤ W)
    (hZ : (0.113:ℝ) ≤ Z) (hv : v ≤ 3*W) :
    -(11.364*Q+284.488)*W
      -(10.096*Q^2+261.658*Q+2456.585)*Z
      +(2.015*Q+0.5)*v+3*Q+3+1.45*uniformR Q ≤ -237.934 := by
  have hE : 0 ≤ 2.015*Q+0.5 := by linarith
  have hP : 0 ≤ 5.319*Q+282.988 := by linarith
  have hD : 0 ≤ 10.096*Q^2+261.658*Q+2456.585 := by positivity
  have h1 := mul_le_mul_of_nonneg_left hv hE
  have h2 := mul_le_mul_of_nonneg_left hW hP
  have h3 := mul_le_mul_of_nonneg_left hZ hD
  unfold uniformR
  nlinarith [sq_nonneg Q]

-- Literal algebraic integration coefficients. The logarithm bounds
-- and positivity of Q are the only numerical assumptions.
theorem positive_coefficients {Q l : ℝ}
    (hQ : 0 ≤ Q) (hl : (0.693147:ℝ) ≤ l) :
    ((5.314*Q+125.7442)/l +
      (5.048*Q^2+109.573*Q+725.316)/(2*l^2)) ≤
        5.254*Q^2+121.765*Q+939.260 := by
  have hl0 : 0 < l := by linarith
  have hC : 0 ≤ 5.314*Q+125.7442 := by positivity
  have hD : 0 ≤ 5.048*Q^2+109.573*Q+725.316 := by positivity
  have hl2 : (0.693147:ℝ)^2 ≤ l^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ l+0.693147 by linarith)]
  have h1 := div_le_div_of_nonneg_left hC (show (0:ℝ) < 0.693147 by norm_num) hl
  have h2 := div_le_div_of_nonneg_left hD
    (show (0:ℝ) < 2*0.693147^2 by norm_num)
    (show (2:ℝ)*0.693147^2 ≤ 2*l^2 by linarith)
  nlinarith [sq_nonneg Q]

end Dashi.GRHEPProgressionReceiverExact
