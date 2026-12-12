import GRHDirichletWeightedPrimeExact
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! EP Lemma 18 and exact finite parity census. Retain original
character index (including induced primitive characters separately);
no analytic L'/L bound is asserted. -/
noncomputable section
namespace Dashi.GRHEPParityExact
open scoped BigOperators

def oddTail (x : ℝ) (j : ℕ) : ℝ :=
  (1/x)^(2*j+1)/(2*(j:ℝ)+1)

def evenTail (x : ℝ) (j : ℕ) : ℝ :=
  (1/x^2)^(j+1)/(2*((j:ℝ)+1))

theorem oddTail_hasSum {x : ℝ} (hx : 2 ≤ x) :
    HasSum (oddTail x) ((1/2:ℝ)*Real.log ((x+1)/(x-1))) := by
  have hx0 : 0 < x := by linarith
  have h : |1/x| < 1 := by
    rw [abs_of_pos (by positivity),div_lt_one hx0]
    linarith
  have H := (Real.hasSum_log_sub_log_of_abs_lt_one h).mul_left (1/2:ℝ)
  have he : (1+1/x)/(1-1/x) = (x+1)/(x-1) := by
    have h1 : x-1 ≠ 0 := by linarith
    field_simp [hx0.ne',h1] <;> ring
  have hlog : Real.log (1+1/x)-Real.log (1-1/x) =
      Real.log ((x+1)/(x-1)) := by
    rw [← Real.log_div (by positivity) (by
      have H : 1/x < 1 := (div_lt_one hx0).2 (by linarith)
      linarith),he]
  rw [hlog] at H
  convert H using 1
  funext j
  unfold oddTail
  ring

theorem evenTail_hasSum {x : ℝ} (hx : 2 ≤ x) :
    HasSum (evenTail x) (-(1/2:ℝ)*Real.log (1-1/x^2)) := by
  have hx2 : 1 < x^2 := by nlinarith
  have h : |1/x^2| < 1 := by
    rw [abs_of_nonneg (by positivity),div_lt_one (by positivity)]
    exact hx2
  have H := (Real.hasSum_pow_div_log_of_abs_lt_one h).mul_left (1/2:ℝ)
  convert H using 1
  · funext j
    unfold evenTail
    push_cast
    ring
  · ring

theorem oddTail_bound {x : ℝ} (hx : 2 ≤ x) :
    (∑' j, oddTail x j) ≤ 1 := by
  rw [(oddTail_hasSum hx).tsum_eq]
  have h0 : 0 < x-1 := by linarith
  have H := Real.log_le_sub_one_of_pos (show 0 < (x+1)/(x-1) by positivity)
  have he : (x+1)/(x-1)-1 = 2/(x-1) := by field_simp [h0.ne']; ring
  rw [he] at H
  have h1 : 2/(x-1) ≤ 2 := (div_le_iff₀ h0).2 (by linarith)
  linarith

theorem evenTail_bound {x : ℝ} (hx : 2 ≤ x) :
    (∑' j, evenTail x j) ≤ 1/6 := by
  rw [(evenTail_hasSum hx).tsum_eq]
  have hx2 : 1 < x^2 := by nlinarith
  have h0 : 0 < 1-1/x^2 := by
    have h : 1/x^2 < 1 := (div_lt_one (by positivity)).2 hx2
    linarith
  have H := Real.log_le_sub_one_of_pos (inv_pos.2 h0)
  rw [Real.log_inv] at H
  have he : (1-1/x^2)⁻¹-1 = 1/(x^2-1) := by
    have hn : x^2-1 ≠ 0 := by linarith
    field_simp [h0.ne',hn,show x^2 ≠ 0 by positivity] <;> ring
  rw [he] at H
  have h1 : 1/(x^2-1) ≤ 1/3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
  linarith

-- Direct orthogonality census. No enumeration and no assumption that
-- a primitive conductor projection is injective.
theorem odd_character_card {q : ℕ} [NeZero q] (hq : 3 ≤ q) :
    2*((Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.Odd)).card) = q.totient := by
  classical
  letI : Fact (2 < q) := ⟨by omega⟩
  let s := Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.Odd)
  have hp : (∑ χ : DirichletCharacter ℂ q, χ (-1)) = 0 :=
    DirichletCharacter.sum_characters_eq_zero ℂ ZMod.neg_one_ne_one
  have hcard : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  have hpoint : ∀ χ : DirichletCharacter ℂ q,
      (1:ℂ)-χ (-1) = if χ.Odd then 2 else 0 := by
    intro χ
    rcases χ.even_or_odd with he | ho
    · rw [if_neg he.not_odd,show χ (-1) = 1 from he,sub_self]
    · rw [if_pos ho,show χ (-1) = -1 from ho]
      norm_num
  have hsum : (∑ χ : DirichletCharacter ℂ q, ((1:ℂ)-χ (-1))) =
      (q.totient:ℂ) := by
    rw [Finset.sum_sub_distrib,hp,sub_zero]
    simp [hcard]
  have hsum' : (∑ χ : DirichletCharacter ℂ q, ((1:ℂ)-χ (-1))) =
      (s.card:ℂ)*2 := by
    simp_rw [hpoint,← Finset.sum_filter]
    simp [s,nsmul_eq_mul]
  rw [hsum'] at hsum
  have H : s.card*2 = q.totient := by exact_mod_cast hsum
  simpa [s,mul_comm] using H


-- Actual primitive induction preserves the evaluation at the unit -1.
-- Original level, character multiplicities and conductor remain distinct.
theorem primitive_neg_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    χ.primitiveCharacter (-1) = χ (-1) := by
  have H := DirichletCharacter.changeLevel_eq_cast_of_dvd
    χ.primitiveCharacter χ.conductor_dvd_level (-1 : Units (ZMod q))
  rw [χ.changeLevel_primitiveCharacter] at H
  simpa [ZMod.cast_neg χ.conductor_dvd_level, ZMod.cast_one χ.conductor_dvd_level] using H.symm

theorem primitive_odd_iff {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    χ.primitiveCharacter.Odd ↔ χ.Odd := by
  unfold DirichletCharacter.Odd
  rw [primitive_neg_one]

theorem primitive_even_iff {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    χ.primitiveCharacter.Even ↔ χ.Even := by
  unfold DirichletCharacter.Even
  rw [primitive_neg_one]

theorem primitive_odd_census {q : ℕ} [NeZero q] (hq : 3 ≤ q) :
    2*((Finset.univ.filter (fun χ : DirichletCharacter ℂ q =>
      χ.primitiveCharacter.Odd)).card) = q.totient := by
  simpa only [primitive_odd_iff] using (odd_character_card hq)

end Dashi.GRHEPParityExact
