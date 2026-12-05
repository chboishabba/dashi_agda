import Mathlib

/-!
Finite Dirichlet projection and actual von Mangoldt prime-only consumer.
Orthogonality: Michael Stoll and Mathlib contributors.
Explicit analytic bound: Ernvall-Hytönen and Palojärvi, arXiv:2003.01925v4,
Theorem 3, Math. Comp. 91 (2022), DOI 10.1090/MCOM/3691.
DASHI only owns the finite transport and conditional composition.
This reference source is written against Mathlib 8f9d9cff; kernel acceptance
and the separate Alpöge toolchain are outstanding. No analytic axiom.
-/
namespace Dashi.GRHDirichletWeightedPrimeExact

open scoped BigOperators ArithmeticFunction

noncomputable def selectedWeight {q : ℕ} [NeZero q]
    (a : ZMod q) (x : ℕ) (w : ℕ → ℂ) : ℂ :=
  ∑ n ∈ Finset.range (x+1), if a = (n : ZMod q) then w n else 0

noncomputable def twistedWeight {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (x : ℕ) (w : ℕ → ℂ) : ℂ :=
  ∑ n ∈ Finset.range (x+1), w n * χ (n : ZMod q)

-- No cyclicity assumption on U(q). Inversion is on the literal unit residue.
theorem weighted_projection {q : ℕ} [NeZero q] (a : ZMod q)
    (ha : IsUnit a) (x : ℕ) (w : ℕ → ℂ) :
    (∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * twistedWeight χ x w) =
      (q.totient : ℂ) * selectedWeight a x w := by
  classical
  calc
    _ = ∑ χ : DirichletCharacter ℂ q, ∑ n ∈ Finset.range (x+1),
        w n * (χ a⁻¹ * χ (n : ZMod q)) := by
          apply Finset.sum_congr rfl
          intro χ _
          rw [twistedWeight, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro n _
          ring
    _ = ∑ n ∈ Finset.range (x+1), ∑ χ : DirichletCharacter ℂ q,
        w n * (χ a⁻¹ * χ (n : ZMod q)) := Finset.sum_comm
    _ = (q.totient : ℂ) * selectedWeight a x w := by
          unfold selectedWeight
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro n _
          rw [← Finset.mul_sum, DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha]
          by_cases h : a = (n : ZMod q) <;> simp [h, mul_comm]

noncomputable def psi {q : ℕ} [NeZero q] (a : ZMod q) (x : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (x+1), if a = (n : ZMod q) then Λ n else 0

theorem psi_projection {q : ℕ} [NeZero q] (a : ZMod q)
    (ha : IsUnit a) (x : ℕ) :
    (∑ χ : DirichletCharacter ℂ q,
      χ a⁻¹ * twistedWeight χ x (fun n => (Λ n : ℂ))) =
        (q.totient : ℂ) * (psi a x : ℂ) := by
  rw [weighted_projection a ha]
  congr 1
  unfold selectedWeight psi
  push_cast
  apply Finset.sum_congr rfl
  intro n _
  by_cases h : a = (n : ZMod q) <;> simp [h]

noncomputable def theta {q : ℕ} [NeZero q] (a : ZMod q) (x : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (x+1),
    if a = (n : ZMod q) ∧ n.Prime then Λ n else 0

noncomputable def properSupport {q : ℕ} [NeZero q]
    (a : ZMod q) (x : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (x+1)).filter
    (fun n => a = (n : ZMod q) ∧ ¬ n.Prime ∧ IsPrimePow n)

noncomputable def residual {q : ℕ} [NeZero q] (a : ZMod q) (x : ℕ) : ℝ :=
  ∑ n ∈ properSupport a x, Λ n

theorem theta_log {q : ℕ} [NeZero q] (a : ZMod q) (x : ℕ) :
    theta a x = ∑ n ∈ Finset.range (x+1),
      if a = (n : ZMod q) ∧ n.Prime then Real.log n else 0 := by
  classical
  unfold theta
  apply Finset.sum_congr rfl
  intro n _
  by_cases h : a = (n : ZMod q) ∧ n.Prime
  · simp [h, ArithmeticFunction.vonMangoldt_apply_prime h.2]
  · simp [h]

theorem prime_power_split {q : ℕ} [NeZero q] (a : ZMod q) (x : ℕ) :
    psi a x = theta a x + residual a x := by
  classical
  unfold psi theta residual properSupport
  rw [Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hr : a = (n : ZMod q)
  · by_cases hp : n.Prime
    · simp [hr, hp]
    · by_cases hw : IsPrimePow n
      · simp [hr, hp, hw]
      · simp [hr, hp, hw, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hw]
  · simp [hr]

-- Actual finite support, not a claimed sublinear enumeration algorithm.
theorem residual_le_support_log {q : ℕ} [NeZero q] (a : ZMod q) (x : ℕ) :
    residual a x ≤ (properSupport a x).card * Real.log x := by
  classical
  unfold residual
  calc
    _ ≤ ∑ _n ∈ properSupport a x, Real.log x := by
      apply Finset.sum_le_sum
      intro n hn
      have hm := Finset.mem_filter.mp (show n ∈ (Finset.range (x+1)).filter
        (fun n => a = (n : ZMod q) ∧ ¬ n.Prime ∧ IsPrimePow n) from hn)
      have hnle : n ≤ x := Nat.le_of_lt_succ (Finset.mem_range.mp hm.1)
      have hnpos : 0 < n := by
        by_contra h
        have hz : n = 0 := by omega
        subst n
        exact not_isPrimePow_zero hm.2.2.2
      exact le_trans ArithmeticFunction.vonMangoldt_le_log
        (Real.log_le_log (by exact_mod_cast hnpos) (by exact_mod_cast hnle))
    _ = _ := by simp [nsmul_eq_mul]

theorem prime_exists_of_theta_pos {q : ℕ} [NeZero q] (a : ZMod q) (x : ℕ)
    (hpos : 0 < theta a x) :
    ∃ p : ℕ, p ≤ x ∧ p.Prime ∧ a = (p : ZMod q) := by
  classical
  by_contra h
  have hz : theta a x = 0 := by
    unfold theta
    apply Finset.sum_eq_zero
    intro n hn
    have hnle : n ≤ x := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    have hn : ¬ (a = (n : ZMod q) ∧ n.Prime) :=
      fun hc => h ⟨n, hnle, hc.2, hc.1⟩
    simp [hn]
  linarith

theorem prime_exists_of_margin {q : ℕ} [NeZero q] (a : ZMod q) (x : ℕ)
    (E : ℝ)
    (herr : |psi a x - (x : ℝ) / (q.totient : ℝ)| ≤ E)
    (hmargin : E + (properSupport a x).card * Real.log x <
      (x : ℝ) / (q.totient : ℝ)) :
    ∃ p : ℕ, p ≤ x ∧ p.Prime ∧ a = (p : ZMod q) := by
  apply prime_exists_of_theta_pos
  have hlow := (abs_le.mp herr).1
  have hs := prime_power_split a x
  have ht := residual_le_support_log a x
  linarith

-- Literal decimal rationals and branch cutoffs from Theorem 3, pp. 2–3.
noncomputable def epR1 (q : ℕ) : ℝ :=
  let Q : ℝ := q
  let l := Real.log Q
  if q < 400000 then
    0.014 * Real.sqrt Q * l + 0.034 * Real.sqrt Q + 3.679*l + 263.886
  else if q < 10^29 then
    1.858*l^2 + 3.679*l + 104.626
  else
    (0.297 * Real.log l + 0.603)*l^2 + 3.679*l + 104.626

noncomputable def epError (q x : ℕ) : ℝ :=
  let X : ℝ := x
  let l := Real.log X
  let k := Real.log (q : ℝ)
  let s := Real.sqrt X
  (1/(8*Real.pi*(q.totient : ℝ)) + 1/(6*Real.pi))*s*l^2 +
    (0.184*k + 8.250)*s*l +
    (5.314*k + 124.318)*s +
    (5.048*k^2 + 109.573*k + 725.316)*s/l +
    (2.015*k + 0.5)*l + epR1 q

-- The published analytic theorem is a genuine remaining premise here.
-- No theorem asserts this inequality from the zero-location theorem yet.
theorem prime_exists_of_ep_estimate {q : ℕ} [NeZero q] (a : ZMod q) (x : ℕ)
    (hq : 3 ≤ q) (hx : 2 ≤ x) (ha : IsUnit a)
    (hEP : |psi a x - (x : ℝ) / (q.totient : ℝ)| < epError q x)
    (hmargin : epError q x + (properSupport a x).card * Real.log x <
      (x : ℝ) / (q.totient : ℝ)) :
    ∃ p : ℕ, p ≤ x ∧ p.Prime ∧ a = (p : ZMod q) :=
  prime_exists_of_margin a x (epError q x) hEP.le hmargin

end Dashi.GRHDirichletWeightedPrimeExact
