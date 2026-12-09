import GRHEPWeightedIntervalExact

/-! Johl Brown / DASHI. Actual interval residual, with the original
minFac owner and exponent Nat.log. Integer root brackets are the exact
arithmetic certificates produced by iroot; no analytic residual premise.
EP and Mathlib attribution retained. Source-written, unelaborated. -/
noncomputable section
namespace Dashi.GRHEPLocalPowerBudgetExact
open Dashi.GRHDirichletWeightedPrimeExact
open Dashi.GRHEPWeightedIntervalExact
open scoped BigOperators ArithmeticFunction

def RootBracket (x k r : ℕ) : Prop := r^k ≤ x ∧ x < (r+1)^k

theorem bracket_base_iff {l h k p r s : ℕ}
    (hk : k ≠ 0) (hl : RootBracket l k r) (hh : RootBracket h k s) :
    l < p^k ∧ p^k ≤ h ↔ r < p ∧ p ≤ s := by
  constructor
  · rintro ⟨h1,h2⟩
    constructor
    · by_contra! hn
      exact (not_lt_of_ge ((Nat.pow_le_pow_left hn k).trans hl.1)) h1
    · by_contra! hn
      have H := Nat.pow_le_pow_left (show s+1 ≤ p by omega) k
      exact (not_lt_of_ge (H.trans h2)) hh.2
  · rintro ⟨h1,h2⟩
    exact ⟨hl.2.trans_le (Nat.pow_le_pow_left (show r+1 ≤ p by omega) k),
      (Nat.pow_le_pow_left h2 k).trans hh.1⟩

theorem proper_subset {q l h : ℕ} [NeZero q] (a : ZMod q)
    (hl : l ≤ h) : properSupport a l ⊆ properSupport a h := by
  classical
  intro n hn
  unfold properSupport at *
  have H := Finset.mem_filter.mp hn
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
    (by have := Finset.mem_range.mp H.1; omega),H.2⟩

def localSupport {q : ℕ} [NeZero q] (a : ZMod q) (l h : ℕ) : Finset ℕ :=
  properSupport a h \ properSupport a l

theorem local_mem {q l h n : ℕ} [NeZero q] {a : ZMod q}
    (hn : n ∈ localSupport a l h) :
    n ∈ properSupport a h ∧ l < n := by
  classical
  have H := Finset.mem_sdiff.mp hn
  refine ⟨H.1,?_⟩
  by_contra! hl
  apply H.2
  have hp := H.1
  unfold properSupport at *
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
    (Finset.mem_filter.mp hp).2⟩

theorem residual_interval_eq {q l h : ℕ} [NeZero q] (a : ZMod q)
    (hl : l ≤ h) :
    residual a h-residual a l = ∑ n ∈ localSupport a l h, Λ n := by
  classical
  unfold residual localSupport
  have H := Finset.sum_sdiff (f := fun n : ℕ => Λ n) (proper_subset a hl)
  linarith

def exponent (n : ℕ) : ℕ := Nat.log n.minFac n

-- No selected proper power gets lost, and no integer can occupy two
-- distinct exponent/base addresses. The prime base is the actual minFac.
theorem local_owner {q l h n : ℕ} [NeZero q] {a : ZMod q}
    (hn : n ∈ localSupport a l h) :
    2 ≤ exponent n ∧ exponent n ≤ Nat.log 2 h ∧ n.minFac.Prime ∧
      n = n.minFac ^ exponent n ∧ l < n ∧ n ≤ h := by
  have H := local_mem hn
  obtain ⟨k,hk,hp,he,hhi⟩ := proper_owner H.1
  have hk' : exponent n=k := by
    unfold exponent
    calc
      Nat.log n.minFac n = Nat.log n.minFac (n.minFac^k) :=
        congrArg (Nat.log n.minFac) he
      _ = k := Nat.log_pow hp.one_lt
  have h2 : 2^k ≤ h :=
    (Nat.pow_le_pow_left hp.two_le k).trans (he ▸ hhi)
  rw [hk']
  exact ⟨hk,Nat.le_log_of_pow_le (by decide : 1<2) h2,hp,he,H.2,hhi⟩

def exponentFibre {q : ℕ} [NeZero q] (a : ZMod q) (l h k : ℕ) : Finset ℕ :=
  (localSupport a l h).filter (fun n => exponent n=k)

def powerBudget (h : ℕ) (rl rh : ℕ → ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 2 (Nat.log 2 h), ((rh k-rl k : ℕ):ℝ)/(k:ℝ)

theorem fibre_card_le {q l h k : ℕ} [NeZero q] (a : ZMod q)
    {r s : ℕ} (hk : 2 ≤ k) (hl : RootBracket l k r) (hh : RootBracket h k s) :
    (exponentFibre a l h k).card ≤ s-r := by
  classical
  have H : (exponentFibre a l h k).card ≤ (Finset.Ioc r s).card := by
    apply Finset.card_le_card_of_injOn Nat.minFac
    · intro n hn
      have hm := Finset.mem_filter.mp hn
      obtain ⟨_,_,hp,he,hlo,hhi⟩ := local_owner hm.1
      rw [hm.2] at he
      exact Finset.mem_Ioc.mpr ((bracket_base_iff (by omega) hl hh).mp
        ⟨by simpa only [← he] using hlo,by simpa only [← he] using hhi⟩)
    · intro n hn m hm hnm
      have hn' := Finset.mem_filter.mp hn
      have hm' := Finset.mem_filter.mp hm
      obtain ⟨_,_,_,he,_,_⟩ := local_owner hn'.1
      obtain ⟨_,_,_,hf,_,_⟩ := local_owner hm'.1
      rw [hn'.2] at he
      rw [hm'.2] at hf
      exact he.trans ((congrArg (fun p : ℕ => p^k) hnm).trans hf.symm)
  simpa only [Nat.card_Ioc] using H

theorem fibre_mass_le {q l h k : ℕ} [NeZero q] (a : ZMod q)
    {r s : ℕ} (hk : 2 ≤ k) (hhi : 2 ≤ h)
    (hl : RootBracket l k r) (hh : RootBracket h k s) :
    (∑ n ∈ exponentFibre a l h k, Λ n) ≤
      Real.log h * (((s-r : ℕ):ℝ)/(k:ℝ)) := by
  classical
  have hkR : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have hlog : 0 ≤ Real.log (h:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤h by omega))
  have hc : ((exponentFibre a l h k).card:ℝ) ≤ ((s-r:ℕ):ℝ) := by
    exact_mod_cast fibre_card_le a hk hl hh
  calc
    _ ≤ ∑ _n ∈ exponentFibre a l h k, Real.log h/(k:ℝ) := by
      apply Finset.sum_le_sum
      intro n hn
      have hm := Finset.mem_filter.mp hn
      obtain ⟨_,_,hp,he,_,hnhi⟩ := local_owner hm.1
      rw [hm.2] at he
      have hweight : Λ n = Real.log (n.minFac:ℝ) := by
        calc
          Λ n = Λ (n.minFac^k) := congrArg (fun t : ℕ => Λ t) he
          _ = Real.log (n.minFac:ℝ) := by
            rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
              ArithmeticFunction.vonMangoldt_apply_prime hp]
      rw [hweight]
      apply (le_div_iff₀ hkR).2
      rw [mul_comm,← Real.log_pow]
      apply Real.log_le_log (by positivity)
      exact_mod_cast (show n.minFac^k ≤ h by rw [← he]; exact hnhi)
    _ = ((exponentFibre a l h k).card:ℝ)*(Real.log h/(k:ℝ)) := by simp [nsmul_eq_mul]
    _ ≤ ((s-r:ℕ):ℝ)*(Real.log h/(k:ℝ)) :=
      mul_le_mul_of_nonneg_right hc (div_nonneg hlog hkR.le)
    _ = _ := by ring

-- Root brackets are supplied only on the finite exponent interval.
-- The conclusion is the actual weighted local residual, not a new
-- estimate on a substitute prime-power carrier.
theorem residual_interval_le_powerBudget {q l h : ℕ} [NeZero q]
    (a : ZMod q) (hl : l ≤ h) (hhi : 2 ≤ h) (rl rh : ℕ → ℕ)
    (hroots : ∀ k ∈ Finset.Icc 2 (Nat.log 2 h),
      RootBracket l k (rl k) ∧ RootBracket h k (rh k)) :
    residual a h-residual a l ≤ Real.log h*powerBudget h rl rh := by
  classical
  rw [residual_interval_eq a hl]
  have hm : ∀ n ∈ localSupport a l h, exponent n ∈ Finset.Icc 2 (Nat.log 2 h) := by
    intro n hn
    have H := local_owner hn
    exact Finset.mem_Icc.mpr ⟨H.1,H.2.1⟩
  rw [← Finset.sum_fiberwise_of_maps_to
    (t := Finset.Icc 2 (Nat.log 2 h)) (g := exponent) hm (fun n => Λ n)]
  unfold powerBudget
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  exact fibre_mass_le a (Finset.mem_Icc.mp hk).1 hhi (hroots k hk).1 (hroots k hk).2

theorem weighted_count_of_root_brackets {q a l h k : ℕ} [NeZero q]
    (hl : l ≤ h) (hhi : 2 ≤ h) (rl rh : ℕ → ℕ)
    (hroots : ∀ j ∈ Finset.Icc 2 (Nat.log 2 h),
      RootBracket l j (rl j) ∧ RootBracket h j (rh j))
    {w : ℝ}
    (hel : |psi (a : ZMod q) l-(l:ℝ)/(q.totient:ℝ)| < epError q l)
    (heh : |psi (a : ZMod q) h-(h:ℝ)/(q.totient:ℝ)| < epError q h)
    (hw : w ≤ (h:ℝ)/(q.totient:ℝ)-(l:ℝ)/(q.totient:ℝ)-epError q l-epError q h)
    (hk : (k:ℝ)-1 ≤ w/Real.log h-powerBudget h rl rh) :
    k ≤ publicCount q a h-publicCount q a l :=
  weighted_interval_count hl hhi hel heh hw
    (residual_interval_le_powerBudget (a:ZMod q) hl hhi rl rh hroots) hk

end Dashi.GRHEPLocalPowerBudgetExact
