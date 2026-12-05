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


/-! Coarse unconditional residual and coefficient-one refinement. -/

theorem residual_le_global {q : ℕ} [NeZero q] (a : ZMod q) (x : ℕ) :
    residual a x ≤ Chebyshev.psi (x : ℝ) - Chebyshev.theta (x : ℝ) := by
  classical
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
  unfold residual
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    have h := Finset.mem_filter.mp (show n ∈ (Finset.range (x+1)).filter
      (fun n => a = (n : ZMod q) ∧ ¬ n.Prime ∧ IsPrimePow n) from hn)
    have hnpos : 0 < n := by
      by_contra hh
      have hz : n = 0 := by omega
      subst n
      exact not_isPrimePow_zero h.2.2.2
    simp only [Finset.mem_filter, Finset.mem_Ioc, Nat.floor_natCast]
    exact ⟨⟨hnpos, Nat.le_of_lt_succ (Finset.mem_range.mp h.1)⟩, h.2.2.1⟩
  · intro n _ _
    exact ArithmeticFunction.vonMangoldt_nonneg

theorem residual_le_sqrt_log_two {q : ℕ} [NeZero q] (a : ZMod q)
    (x : ℕ) (hx : 1 ≤ x) :
    residual a x ≤ 2 * Real.sqrt (x : ℝ) * Real.log (x : ℝ) := by
  exact (residual_le_global a x).trans
    ((le_abs_self _).trans (Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log
      (by exact_mod_cast hx)))

-- Actual owner extraction; unique base is the original minFac.
theorem proper_owner {q : ℕ} [NeZero q] {a : ZMod q} {x n : ℕ}
    (hn : n ∈ properSupport a x) :
    ∃ k : ℕ, 2 ≤ k ∧ n.minFac.Prime ∧ n = n.minFac ^ k ∧ n ≤ x := by
  classical
  have hm := Finset.mem_filter.mp (show n ∈ (Finset.range (x+1)).filter
    (fun n => a = (n : ZMod q) ∧ ¬ n.Prime ∧ IsPrimePow n) from hn)
  have hnle := Nat.le_of_lt_succ (Finset.mem_range.mp hm.1)
  rcases hm.2.2.2 with ⟨p, k, hp, hk, rfl⟩
  have hp' : p.Prime := hp.nat_prime
  have hk2 : 2 ≤ k := by
    by_contra h
    have hk1 : k = 1 := by omega
    exact hm.2.2.1 (by simpa [hk1] using hp')
  rw [hp'.pow_minFac (by omega)]
  exact ⟨k, hk2, hp', rfl, hnle⟩

noncomputable def ownerFibre {q : ℕ} [NeZero q]
    (a : ZMod q) (x p : ℕ) : Finset ℕ :=
  (properSupport a x).filter (fun n => n.minFac = p)

theorem owner_mem_sqrt {q : ℕ} [NeZero q] {a : ZMod q} {x n : ℕ}
    (hn : n ∈ properSupport a x) :
    n.minFac ∈ Finset.Icc 1 x.sqrt := by
  obtain ⟨k,hk,hp,heq,hle⟩ := proper_owner hn
  apply Finset.mem_Icc.mpr
  exact ⟨hp.one_le, Nat.le_sqrt'.mpr
    ((Nat.pow_le_pow_right hp.pos hk).trans (heq ▸ hle))⟩

theorem owner_fibre_le_log {q : ℕ} [NeZero q] {a : ZMod q} {x p : ℕ}
    (hx : 1 ≤ x) (hp : p.Prime) :
    (ownerFibre a x p).card ≤ Nat.log p x := by
  classical
  have hspec : ∀ n ∈ ownerFibre a x p,
      ∃ k : ℕ, 2 ≤ k ∧ n = p^k ∧ p^k ≤ x := by
    intro n hn
    have h := Finset.mem_filter.mp (show n ∈ (properSupport a x).filter
      (fun n => n.minFac = p) from hn)
    obtain ⟨k,hk,_,heq,hle⟩ := proper_owner h.1
    rw [h.2] at heq
    exact ⟨k,hk,heq,heq ▸ hle⟩
  have hc : (ownerFibre a x p).card ≤ (Finset.Icc 1 (Nat.log p x)).card := by
    apply Finset.card_le_card_of_injOn (Nat.log p)
    · intro n hn
      obtain ⟨k,hk,heq,hle⟩ := hspec n hn
      change Nat.log p n ∈ Finset.Icc 1 (Nat.log p x)
      rw [heq, Nat.log_pow hp.one_lt]
      exact Finset.mem_Icc.mpr ⟨by omega, Nat.le_log_of_pow_le hp.one_lt hle⟩
    · intro n hn m hm heq
      obtain ⟨j,_,hj,_⟩ := hspec n hn
      obtain ⟨k,_,hk,_⟩ := hspec m hm
      rw [hj, hk, Nat.log_pow hp.one_lt, Nat.log_pow hp.one_lt] at heq
      rw [hj, hk, heq]
  simpa using hc

theorem owner_fibre_mass_le_log {q : ℕ} [NeZero q] (a : ZMod q)
    (x p : ℕ) (hx : 1 ≤ x) :
    (∑ n ∈ ownerFibre a x p, Λ n) ≤ Real.log (x : ℝ) := by
  classical
  by_cases hp : p.Prime
  · have hconst : (∑ n ∈ ownerFibre a x p, Λ n) =
        ((ownerFibre a x p).card : ℝ) * Real.log (p : ℝ) := by
      calc
        _ = ∑ _n ∈ ownerFibre a x p, Real.log (p : ℝ) := by
          apply Finset.sum_congr rfl
          intro n hn
          have h := Finset.mem_filter.mp (show n ∈ (properSupport a x).filter
            (fun n => n.minFac = p) from hn)
          obtain ⟨k,hk,_,heq,_⟩ := proper_owner h.1
          rw [h.2] at heq
          rw [heq, ArithmeticFunction.vonMangoldt_apply_pow (by omega),
            ArithmeticFunction.vonMangoldt_apply_prime hp]
        _ = _ := by simp [nsmul_eq_mul]
    rw [hconst]
    have hlogp : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hp.one_le)
    have hcard : ((ownerFibre a x p).card : ℝ) ≤ (Nat.log p x : ℝ) := by
      exact_mod_cast owner_fibre_le_log hx hp
    calc
      _ ≤ (Nat.log p x : ℝ) * Real.log (p : ℝ) :=
        mul_le_mul_of_nonneg_right hcard hlogp
      _ = Real.log ((p : ℝ) ^ Nat.log p x) := (Real.log_pow _ _).symm
      _ ≤ Real.log (x : ℝ) := by
        apply Real.log_le_log (by positivity)
        exact_mod_cast Nat.pow_log_le_self p (by omega : x ≠ 0)
  · have hempty : ownerFibre a x p = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro n hn
      have h := Finset.mem_filter.mp (show n ∈ (properSupport a x).filter
        (fun n => n.minFac = p) from hn)
      obtain ⟨_,_,hp',_,_⟩ := proper_owner h.1
      exact hp (h.2 ▸ hp')
    rw [hempty, Finset.sum_empty]
    exact Real.log_nonneg (by exact_mod_cast hx)

-- Group by base prime (not by exponent); each base contributes at most log x.
theorem residual_le_nat_sqrt_log {q : ℕ} [NeZero q] (a : ZMod q)
    (x : ℕ) (hx : 1 ≤ x) :
    residual a x ≤ (x.sqrt : ℝ) * Real.log (x : ℝ) := by
  classical
  unfold residual
  rw [← Finset.sum_fiberwise_of_maps_to
      (t := Finset.Icc 1 x.sqrt) (g := Nat.minFac)
      (fun n hn => owner_mem_sqrt hn) (fun n => Λ n)]
  calc
    _ ≤ ∑ _p ∈ Finset.Icc 1 x.sqrt, Real.log (x : ℝ) := by
      apply Finset.sum_le_sum
      intro p _
      exact owner_fibre_mass_le_log a x p hx
    _ = _ := by simp [nsmul_eq_mul]

theorem residual_le_sqrt_log_one {q : ℕ} [NeZero q] (a : ZMod q)
    (x : ℕ) (hx : 1 ≤ x) :
    residual a x ≤ Real.sqrt (x : ℝ) * Real.log (x : ℝ) := by
  have hsq : (x.sqrt : ℝ) ^ 2 ≤ (x : ℝ) := by
    exact_mod_cast Nat.sqrt_le' x
  have hreal : (x.sqrt : ℝ) ≤ Real.sqrt (x : ℝ) := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ x by positivity),
      Real.sqrt_nonneg (x : ℝ), show (0 : ℝ) ≤ (x.sqrt : ℝ) by positivity]
  exact (residual_le_nat_sqrt_log a x hx).trans
    (mul_le_mul_of_nonneg_right hreal (Real.log_nonneg (by exact_mod_cast hx)))

-- Exact same residue predicate, including nonunit residues and modulus 1.
theorem nat_residue_iff (q a n : ℕ) :
    (a : ZMod q) = (n : ZMod q) ↔ n % q = a % q := by
  rw [ZMod.natCast_eq_natCast_iff']
  exact eq_comm

def publicCount (q a : ℕ) : ℕ → ℕ
  | 0 => 0
  | x+1 => (if (x+1).Prime ∧ (x+1) % q = a % q then 1 else 0) +
      publicCount q a x

theorem publicCount_eq_sum (q a x : ℕ) :
    publicCount q a x =
      ∑ n ∈ Finset.range (x+1), if n.Prime ∧ n % q = a % q then 1 else 0 := by
  induction x with
  | zero => simp [publicCount]
  | succ x ih =>
    rw [publicCount, Finset.sum_range_succ, ih]
    exact Nat.add_comm _ _

theorem publicCount_eq_selected (q a x : ℕ) :
    publicCount q a x =
      ((Finset.range (x+1)).filter (fun n => n.Prime ∧
        (a : ZMod q) = (n : ZMod q))).card := by
  rw [publicCount_eq_sum, Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _
  rw [nat_residue_iff]

theorem publicCount_pos_of_margin (q a x : ℕ) [NeZero q] (hx : 1 ≤ x)
    (E : ℝ)
    (herr : |psi (a : ZMod q) x - (x : ℝ) / (q.totient : ℝ)| ≤ E)
    (hmargin : E + Real.sqrt (x : ℝ) * Real.log (x : ℝ) <
      (x : ℝ) / (q.totient : ℝ)) :
    0 < publicCount q a x := by
  have hpos : 0 < theta (a : ZMod q) x := by
    have hlow := (abs_le.mp herr).1
    have hs := prime_power_split (a : ZMod q) x
    have ht := residual_le_sqrt_log_one (a : ZMod q) x hx
    linarith
  obtain ⟨p,hp,hprime,hres⟩ := prime_exists_of_theta_pos _ _ hpos
  rw [publicCount_eq_selected]
  exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hp), hprime, hres⟩⟩

-- No universal search-cost or private-key claims: only the literal finite
-- count and analytic error premise enter the consumer.
theorem publicCount_pos_of_ep_estimate (q a x : ℕ) [NeZero q]
    (hq : 3 ≤ q) (hx : 2 ≤ x) (ha : IsUnit (a : ZMod q))
    (hEP : |psi (a : ZMod q) x - (x : ℝ) / (q.totient : ℝ)| < epError q x)
    (hmargin : epError q x + Real.sqrt (x : ℝ) * Real.log (x : ℝ) <
      (x : ℝ) / (q.totient : ℝ)) :
    0 < publicCount q a x :=
  publicCount_pos_of_margin q a x (by omega) (epError q x) hEP.le hmargin


end Dashi.GRHDirichletWeightedPrimeExact
