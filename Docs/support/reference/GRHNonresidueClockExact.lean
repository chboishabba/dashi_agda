import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Conditional nonresidue acquisition on the actual finite field.
The external LLS witness is explicit. This module does not assume a
primality test, factor an unknown modulus or prove GRH.
The C reference is independently executed, not extracted from Lean. -/
namespace Dashi.GRHNonresidueClockExact

def bitWidth (p : ℕ) : ℕ := Nat.log 2 p+1

def nonresidueTest (p n : ℕ) [Fact p.Prime] : Prop :=
  (n:ZMod p)^(p/2) = -1

theorem nonresidue_test_iff (p n : ℕ) [Fact p.Prime]
    (hp : 2 < p) : nonresidueTest p n ↔ ¬IsSquare (n:ZMod p) := by
  haveI : Fact (2 < p) := ⟨hp⟩
  unfold nonresidueTest
  by_cases hz : (n:ZMod p) = 0
  · have he : p/2 ≠ 0 := by omega
    simp [hz,he]
  · rw [ZMod.euler_criterion p hz]
    constructor
    · intro h h'
      exact ZMod.neg_one_ne_one (h.symm.trans h')
    · intro h
      rcases ZMod.pow_div_two_eq_neg_one_or_one p hz with h' | h'
      · exact (h h').elim
      · exact h'

theorem log_le_bitWidth {p : ℕ} (hp : 0 < p) :
    Real.log p ≤ (bitWidth p:ℝ) := by
  have h : (p:ℝ) ≤ (2:ℝ)^bitWidth p := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num : 1 < (2:ℕ)) p).le
  have hl := Real.log_le_log (by exact_mod_cast hp : (0:ℝ)<p) h
  rw [Real.log_pow] at hl
  exact hl.trans (by
    have h2 : Real.log (2:ℝ) ≤ 1 := by
      simpa using Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    nlinarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (bitWidth p))])

-- The exact statement handed off from the separate LLS workspace:
-- positive natural witness, log-squared bound and literal nonsquare.
theorem bounded_nonresidue (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p)
    (source : ∃ n : ℕ, 0 < n ∧ (n:ℝ) ≤ (Real.log p)^2 ∧ ¬IsSquare (n:ZMod p)) :
    ∃ n : ℕ, 2 ≤ n ∧ n ≤ bitWidth p^2 ∧ n < p ∧ nonresidueTest p n := by
  obtain ⟨n,hn,hb,hnr⟩ := source
  have hlog := log_le_bitWidth (show 0 < p by omega)
  have hlog0 : 0 ≤ Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤p by omega))
  have hsq : (Real.log (p:ℝ))^2 ≤ (bitWidth p:ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hlog) (show 0≤(bitWidth p:ℝ)+Real.log p by positivity)]
  have hbn : n ≤ bitWidth p^2 := by exact_mod_cast hb.trans hsq
  let m := n % p
  have hm : m < p := Nat.mod_lt _ (by omega)
  have hmle : m ≤ n := Nat.mod_le _ _
  have he : (m:ZMod p) = (n:ZMod p) := by simp [m,ZMod.natCast_mod]
  have hmr : ¬IsSquare (m:ZMod p) := by rwa [he]
  have hm2 : 2 ≤ m := by
    by_contra! H
    interval_cases m <;> simp at hmr
  exact ⟨m,hm2,hmle.trans hbn,hm,(nonresidue_test_iff p m (by omega)).2 hmr⟩

-- Generic executable least-witness receiver, with no Classical.choose
-- and no hidden exhaustive search outside the supplied cap.
def firstHit (test : ℕ → Bool) : ℕ → Option ℕ
  | 0 => if test 0 then some 0 else none
  | n+1 => match firstHit test n with
    | some m => some m
    | none => if test (n+1) then some (n+1) else none

theorem firstHit_none_iff (test : ℕ → Bool) (n : ℕ) :
    firstHit test n = none ↔ ∀ i ≤ n, test i = false := by
  induction n with
  | zero => cases h : test 0 <;> simp [firstHit,h]
  | succ n ih =>
    cases h : firstHit test n with
    | none =>
      have H := ih.mp h
      cases h' : test (n+1) <;> simp only [firstHit,h,h',Bool.false_eq_true,if_false,if_true,
        Option.some_ne_none,not_false_eq_true,true_iff,false_iff]
      · intro i hi
        by_cases E : i=n+1
        · simpa [E] using h'
        · exact H i (by omega)
      · intro Hall
        simpa [h'] using Hall (n+1) le_rfl
    | some i =>
      have H : ¬∀ j ≤ n, test j = false := by
        intro H
        have hn := ih.mpr H
        rw [h] at hn
        contradiction
      simp only [firstHit,h,Option.some_ne_none,false_iff]
      intro Hall
      exact H (fun j hj => Hall j (by omega))

theorem firstHit_some (test : ℕ → Bool) {n m : ℕ}
    (h : firstHit test n = some m) :
    m ≤ n ∧ test m = true ∧ ∀ i < m, test i = false := by
  induction n with
  | zero =>
    cases H : test 0 <;> simp [firstHit,H] at h
    subst m
    simp [H]
  | succ n ih =>
    cases H : firstHit test n with
    | some j =>
      have hm : j=m := by simpa [firstHit,H] using h
      subst m
      obtain ⟨hle,ht,hmin⟩ := ih H
      exact ⟨by omega,ht,hmin⟩
    | none =>
      have hno := (firstHit_none_iff test n).mp H
      cases H' : test (n+1) <;> simp [firstHit,H,H'] at h
      subst m
      exact ⟨le_rfl,H',fun i hi => hno i (by omega)⟩

end Dashi.GRHNonresidueClockExact
