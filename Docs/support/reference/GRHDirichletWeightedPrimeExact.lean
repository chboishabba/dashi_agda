import Mathlib
import GRHNativePublicCountExact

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



/-! Same-character finite corrections: consume the actual conductor and
nonunit behavior, not a hypothesized imprimitive character chart. -/

noncomputable def charPsi {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (x : ℕ) : ℂ :=
  twistedWeight χ x (fun n => (Λ n : ℂ))

noncomputable def primitivePsi {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (x : ℕ) : ℂ :=
  ∑ n ∈ Finset.range (x+1), (Λ n : ℂ) *
    χ.primitiveCharacter (n : ZMod χ.conductor)

-- This is the same Mathlib analytic L-function, including the exceptional
-- principal pole. The conductor is positive because the level is positive.
theorem primitive_euler_factors {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : χ.primitiveCharacter ≠ 1 ∨ s ≠ 1) :
    χ.LFunction s = χ.primitiveCharacter.LFunction s *
      ∏ p ∈ q.primeFactors, (1 - χ.primitiveCharacter p * (p : ℂ)^(-s)) := by
  letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero (NeZero.ne q)⟩
  have h := DirichletCharacter.LFunction_changeLevel
    χ.conductor_dvd_level χ.primitiveCharacter hs
  rw [DirichletCharacter.changeLevel_primitiveCharacter] at h
  exact h

theorem primitive_coeff {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (n : ℕ) :
    χ (n : ZMod q) =
      if IsUnit (n : ZMod q) then χ.primitiveCharacter (n : ZMod χ.conductor)
      else 0 := by
  classical
  by_cases h : IsUnit (n : ZMod q)
  · rw [if_pos h]
    obtain ⟨u,hu⟩ := h
    have hc : (ZMod.cast (u : ZMod q) : ZMod χ.conductor) = (n : ZMod χ.conductor) := by
      rw [hu, ZMod.cast_natCast χ.conductor_dvd_level]
    calc
      χ (n : ZMod q) =
          (DirichletCharacter.changeLevel χ.conductor_dvd_level χ.primitiveCharacter)
            (n : ZMod q) := by
              rw [DirichletCharacter.changeLevel_primitiveCharacter]
      _ = χ.primitiveCharacter (ZMod.cast (u : ZMod q)) := by
            rw [← hu]
            exact DirichletCharacter.changeLevel_eq_cast_of_dvd
              χ.primitiveCharacter χ.conductor_dvd_level u
      _ = _ := by rw [hc]
  · rw [if_neg h, χ.map_nonunit h]

theorem primitive_difference {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (x : ℕ) :
    primitivePsi χ x - charPsi χ x =
      ∑ n ∈ Finset.range (x+1),
        if IsUnit (n : ZMod q) then 0
        else (Λ n : ℂ) * χ.primitiveCharacter (n : ZMod χ.conductor) := by
  classical
  unfold primitivePsi charPsi twistedWeight
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n _
  rw [primitive_coeff χ n]
  split_ifs <;> ring

-- Actual mass of missing Euler factors. The finite sum below is not
-- the desired explicit scalar log(q)*log(x) bound yet.
theorem primitive_difference_norm {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (x : ℕ) :
    ‖primitivePsi χ x - charPsi χ x‖ ≤
      ∑ n ∈ Finset.range (x+1), if IsUnit (n : ZMod q) then 0 else Λ n := by
  classical
  rw [primitive_difference]
  apply le_trans (norm_sum_le _ _)
  apply Finset.sum_le_sum
  intro n _
  by_cases hn : IsUnit (n : ZMod q)
  · simp [hn]
  · simp only [if_neg hn, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left
        (χ.primitiveCharacter.norm_le_one (n : ZMod χ.conductor))
        (ArithmeticFunction.vonMangoldt_nonneg (n := n))

-- Endpoint weight for an integer cutoff: the usual half-jump convention.
noncomputable def charPsiHalf {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (x : ℕ) : ℂ :=
  charPsi χ x - (Λ x : ℂ) * χ (x : ZMod q) / 2

theorem charPsi_half_jump {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (x : ℕ) :
    ‖charPsi χ x - charPsiHalf χ x‖ ≤ Real.log x / 2 := by
  have hterm : ‖(Λ x : ℂ) * χ (x : ZMod q)‖ ≤ Real.log x := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    have hmul : Λ x * ‖χ (x : ZMod q)‖ ≤ Λ x := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (χ.norm_le_one (x : ZMod q))
          (ArithmeticFunction.vonMangoldt_nonneg (n := x))
    exact hmul.trans ArithmeticFunction.vonMangoldt_le_log
  unfold charPsiHalf
  rw [sub_sub_cancel, norm_div]
  norm_num
  linarith

noncomputable def principalTerm {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (x : ℕ) : ℂ :=
  if χ = 1 then (x : ℂ) else 0

-- All-character error assembly on the actual unit-group dual. The
-- per-character analytic estimates remain explicit hypotheses.
theorem character_error_assembly {q : ℕ} [NeZero q]
    (a : ZMod q) (ha : IsUnit a) (x : ℕ)
    (E : DirichletCharacter ℂ q → ℝ)
    (hE : ∀ χ, ‖charPsi χ x - principalTerm χ x‖ ≤ E χ) :
    |psi a x - (x : ℝ) / (q.totient : ℝ)| ≤
      (∑ χ : DirichletCharacter ℂ q, E χ) / (q.totient : ℝ) := by
  classical
  have hai : IsUnit a⁻¹ := by
    obtain ⟨u,rfl⟩ := ha
    rw [ZMod.inv_coe_unit]
    exact (u⁻¹).isUnit
  have hp : (∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * principalTerm χ x) =
      (x : ℂ) := by
    simp [principalTerm, mul_ite, MulChar.one_apply hai]
  have heq : (∑ χ : DirichletCharacter ℂ q,
      χ a⁻¹ * (charPsi χ x - principalTerm χ x)) =
      (q.totient : ℂ) * (psi a x : ℂ) - (x : ℂ) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [show (∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * charPsi χ x) =
      (q.totient : ℂ) * (psi a x : ℂ) from psi_projection a ha x, hp]
  have hn : ‖(q.totient : ℂ) * (psi a x : ℂ) - (x : ℂ)‖ ≤
      ∑ χ : DirichletCharacter ℂ q, E χ := by
    rw [← heq]
    apply le_trans (norm_sum_le _ _)
    apply Finset.sum_le_sum
    intro χ _
    rw [norm_mul]
    have hmul : ‖χ a⁻¹‖ * ‖charPsi χ x - principalTerm χ x‖ ≤
        ‖charPsi χ x - principalTerm χ x‖ := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (χ.norm_le_one a⁻¹)
          (norm_nonneg (charPsi χ x - principalTerm χ x))
    exact hmul.trans (hE χ)
  have hq : 0 < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hc : (q.totient : ℂ) * (psi a x : ℂ) - (x : ℂ) =
      (((q.totient : ℝ) * psi a x - (x : ℝ) : ℝ) : ℂ) := by
    push_cast <;> rfl
  rw [hc, Complex.norm_real, Real.norm_eq_abs] at hn
  have hf : (q.totient : ℝ) * psi a x - (x : ℝ) =
      (q.totient : ℝ) * (psi a x - (x : ℝ) / (q.totient : ℝ)) := by
    field_simp <;> ring
  rw [hf, abs_mul, abs_of_pos hq] at hn
  exact (le_div_iff₀ hq).mpr (by simpa [mul_comm] using hn)



/-! Exact missing Euler mass. Unlike properSupport, this includes exponent one.
The arithmetic owner is Nat.minFac, and the exponent chart is Nat.log.
No analytic or zero-location hypothesis is required. -/

noncomputable def missingSupport (q x : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (x+1)).filter
    (fun n => ¬ IsUnit (n : ZMod q) ∧ IsPrimePow n)

noncomputable def missingFibre (q x p : ℕ) : Finset ℕ :=
  (missingSupport q x).filter (fun n => n.minFac = p)

theorem missing_mass_support (q x : ℕ) :
    (∑ n ∈ Finset.range (x+1), if IsUnit (n : ZMod q) then 0 else Λ n) =
      ∑ n ∈ missingSupport q x, Λ n := by
  classical
  unfold missingSupport
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hu : IsUnit (n : ZMod q)
  · simp [hu]
  · by_cases hp : IsPrimePow n
    · simp [hu, hp]
    · simp [hu, hp, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hp]

theorem missing_owner {q x n : ℕ} [NeZero q]
    (hn : n ∈ missingSupport q x) :
    ∃ k : ℕ, 0 < k ∧ n.minFac ∈ q.primeFactors ∧
      n = n.minFac ^ k ∧ n ≤ x := by
  classical
  have hm := Finset.mem_filter.mp (show n ∈
    (Finset.range (x+1)).filter (fun n => ¬ IsUnit (n : ZMod q) ∧ IsPrimePow n)
    from hn)
  have hle := Nat.le_of_lt_succ (Finset.mem_range.mp hm.1)
  obtain ⟨p,k,hp,hk,rfl⟩ := isPrimePow_nat_iff.mp hm.2.2
  have hd : p ∣ q := by
    by_contra hd
    have hu : IsUnit (p : ZMod q) := (ZMod.isUnit_prime_iff_not_dvd hp).2 hd
    exact hm.2.1 (by simpa only [Nat.cast_pow] using hu.pow k)
  rw [hp.pow_minFac hk.ne']
  exact ⟨k,hk,hp.mem_primeFactors hd (NeZero.ne q),rfl,hle⟩

theorem missing_fibre_spec {q x p n : ℕ} [NeZero q]
    (hn : n ∈ missingFibre q x p) :
    ∃ k : ℕ, 0 < k ∧ n = p^k ∧ p^k ≤ x := by
  classical
  have h := Finset.mem_filter.mp (show n ∈ (missingSupport q x).filter
    (fun n => n.minFac = p) from hn)
  obtain ⟨k,hk,_,heq,hle⟩ := missing_owner h.1
  rw [h.2] at heq
  exact ⟨k,hk,heq,heq ▸ hle⟩

theorem missing_pow_mem {q x p k : ℕ} [NeZero q]
    (hp : p ∈ q.primeFactors) (hk : 0 < k) (hle : p^k ≤ x) :
    p^k ∈ missingFibre q x p := by
  classical
  have hprime := (Nat.mem_primeFactors.mp hp).1
  have hd := (Nat.mem_primeFactors.mp hp).2.1
  have hnu : ¬ IsUnit ((p^k : ℕ) : ZMod q) := by
    intro hu
    have hc := (ZMod.isUnit_iff_coprime (p^k) q).1 hu
    have hg : p ∣ Nat.gcd (p^k) q := Nat.dvd_gcd (dvd_pow_self p hk.ne') hd
    rw [Nat.coprime_iff_gcd_eq_one.mp hc] at hg
    exact hprime.not_dvd_one hg
  apply Finset.mem_filter.mpr
  refine ⟨?_, hprime.pow_minFac hk.ne'⟩
  unfold missingSupport
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle),
    hnu, isPrimePow_nat_iff.mpr ⟨p,k,hprime,hk,rfl⟩⟩

theorem missing_fibre_card {q x p : ℕ} [NeZero q]
    (hx : 1 ≤ x) (hp : p ∈ q.primeFactors) :
    (missingFibre q x p).card = Nat.log p x := by
  classical
  have hprime := (Nat.mem_primeFactors.mp hp).1
  have hcard : (Finset.Icc 1 (Nat.log p x)).card = Nat.log p x := by simp
  rw [← hcard]
  apply le_antisymm
  · apply Finset.card_le_card_of_injOn (Nat.log p)
    · intro n hn
      obtain ⟨k,hk,heq,hle⟩ := missing_fibre_spec hn
      change Nat.log p n ∈ Finset.Icc 1 (Nat.log p x)
      rw [heq, Nat.log_pow hprime.one_lt]
      exact Finset.mem_Icc.mpr ⟨hk, Nat.le_log_of_pow_le hprime.one_lt hle⟩
    · intro n hn m hm heq
      obtain ⟨j,_,hj,_⟩ := missing_fibre_spec hn
      obtain ⟨k,_,hk,_⟩ := missing_fibre_spec hm
      rw [hj,hk,Nat.log_pow hprime.one_lt,Nat.log_pow hprime.one_lt] at heq
      rw [hj,hk,heq]
  · apply Finset.card_le_card_of_injOn (fun k : ℕ => p^k)
    · intro k hk
      have hi := Finset.mem_Icc.mp hk
      exact missing_pow_mem hp hi.1 (Nat.pow_le_of_le_log (by omega : x ≠ 0) hi.2)
    · intro j _ k _ heq
      have hlog := congrArg (Nat.log p) heq
      simpa only [Nat.log_pow hprime.one_lt] using hlog

theorem missing_fibre_mass {q x p : ℕ} [NeZero q]
    (hx : 1 ≤ x) (hp : p ∈ q.primeFactors) :
    (∑ n ∈ missingFibre q x p, Λ n) =
      (Nat.log p x : ℝ) * Real.log p := by
  classical
  have hprime := (Nat.mem_primeFactors.mp hp).1
  calc
    _ = ∑ _n ∈ missingFibre q x p, Real.log (p : ℝ) := by
      apply Finset.sum_congr rfl
      intro n hn
      obtain ⟨k,hk,heq,_⟩ := missing_fibre_spec hn
      rw [heq, ArithmeticFunction.vonMangoldt_apply_pow hk.ne',
        ArithmeticFunction.vonMangoldt_apply_prime hprime]
    _ = _ := by simp [nsmul_eq_mul, missing_fibre_card hx hp]

theorem missing_mass_exact {q x : ℕ} [NeZero q] (hx : 1 ≤ x) :
    (∑ n ∈ Finset.range (x+1), if IsUnit (n : ZMod q) then 0 else Λ n) =
      ∑ p ∈ q.primeFactors, (Nat.log p x : ℝ) * Real.log p := by
  classical
  rw [missing_mass_support]
  have hm : ∀ n ∈ missingSupport q x, n.minFac ∈ q.primeFactors := by
    intro n hn
    obtain ⟨_,_,hp,_,_⟩ := missing_owner hn
    exact hp
  rw [← Finset.sum_fiberwise_of_maps_to (t := q.primeFactors)
    (g := Nat.minFac) hm (fun n => Λ n)]
  apply Finset.sum_congr rfl
  intro p hp
  exact missing_fibre_mass hx hp

theorem missing_mass_le_card_log {q x : ℕ} [NeZero q] (hx : 1 ≤ x) :
    (∑ n ∈ Finset.range (x+1), if IsUnit (n : ZMod q) then 0 else Λ n) ≤
      (q.primeFactors.card : ℝ) * Real.log x := by
  classical
  rw [missing_mass_exact hx]
  calc
    _ ≤ ∑ _p ∈ q.primeFactors, Real.log (x : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      rw [← Real.log_pow]
      apply Real.log_le_log
      · have hprime := (Nat.mem_primeFactors.mp hp).1
        have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
        positivity
      · exact_mod_cast Nat.pow_log_le_self p (by omega : x ≠ 0)
    _ = _ := by simp [nsmul_eq_mul]

theorem primeFactors_card_log_two (q : ℕ) [NeZero q] :
    (q.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log q := by
  classical
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hp : ∀ p ∈ q.primeFactors, 0 < (p : ℝ) := by
    intro p hm
    exact_mod_cast (Nat.mem_primeFactors.mp hm).1.pos
  have hprod : (∏ p ∈ q.primeFactors, p) ≤ q :=
    Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
  have hprodR : (∏ p ∈ q.primeFactors, (p : ℝ)) ≤ (q : ℝ) := by
    exact_mod_cast hprod
  calc
    _ = ∑ _p ∈ q.primeFactors, Real.log 2 := by simp [nsmul_eq_mul]
    _ ≤ ∑ p ∈ q.primeFactors, Real.log (p : ℝ) := by
      apply Finset.sum_le_sum
      intro p hm
      apply Real.log_le_log (by norm_num)
      exact_mod_cast (Nat.mem_primeFactors.mp hm).1.two_le
    _ = Real.log (∏ p ∈ q.primeFactors, (p : ℝ)) :=
      (Real.log_prod (fun p hm => (hp p hm).ne')).symm
    _ ≤ Real.log q := Real.log_le_log (Finset.prod_pos hp) hprodR

theorem primitive_difference_le_scalar {q x : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hx : 1 ≤ x) :
    ‖primitivePsi χ x - charPsi χ x‖ ≤
      Real.log q * Real.log x / Real.log 2 := by
  have h2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hl : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by exact_mod_cast hx)
  apply (primitive_difference_norm χ x).trans
  apply (missing_mass_le_card_log (q := q) hx).trans
  apply (le_div_iff₀ h2).2
  calc
    _ = ((q.primeFactors.card : ℝ) * Real.log 2) * Real.log x := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (primeFactors_card_log_two q) hl

end Dashi.GRHDirichletWeightedPrimeExact
