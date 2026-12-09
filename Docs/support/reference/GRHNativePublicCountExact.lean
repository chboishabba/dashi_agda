import Mathlib

/-! The existing public prime-count carrier, extracted unchanged in namespace
to allow direct least-prime and short-interval proofs without importing the
unrelated analytic explicit-estimate module. -/
namespace Dashi.GRHDirichletWeightedPrimeExact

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


theorem publicCount_pos_iff (q a x : ℕ) :
    0 < publicCount q a x ↔
      ∃ p : ℕ, p ≤ x ∧ p.Prime ∧ p % q = a % q := by
  classical
  rw [publicCount_eq_selected, Finset.card_pos]
  constructor
  · rintro ⟨p,hp⟩
    have h := Finset.mem_filter.mp hp
    exact ⟨p, Nat.le_of_lt_succ (Finset.mem_range.mp h.1),
      h.2.1, (nat_residue_iff q a p).mp h.2.2⟩
  · rintro ⟨p,hp,hprime,hres⟩
    exact ⟨p, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hp), hprime,
        (nat_residue_iff q a p).mpr hres⟩⟩

theorem publicCount_mono (q a : ℕ) : Monotone (publicCount q a) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [publicCount]
  omega

theorem publicCount_interval_iff (q a lo hi : ℕ) :
    publicCount q a lo < publicCount q a hi ↔
      ∃ p : ℕ, lo < p ∧ p ≤ hi ∧ p.Prime ∧ p % q = a % q := by
  constructor
  · induction hi with
    | zero => simp [publicCount]
    | succ n ih =>
      intro h
      by_cases hs : (n+1).Prime ∧ (n+1) % q = a % q
      · have hlo : lo < n+1 := by
          by_contra hn
          have hm := publicCount_mono q a (show n+1 ≤ lo by omega)
          omega
        exact ⟨n+1,hlo,le_rfl,hs.1,hs.2⟩
      · have h' : publicCount q a lo < publicCount q a n := by
          simpa [publicCount, hs] using h
        obtain ⟨p,hlo,hhi,hprime,hres⟩ := ih h'
        exact ⟨p,hlo,Nat.le_succ_of_le hhi,hprime,hres⟩
  · rintro ⟨p,hlo,hhi,hprime,hres⟩
    cases p with
    | zero => omega
    | succ n =>
      have h₁ := publicCount_mono q a (show lo ≤ n by omega)
      have h₂ := publicCount_mono q a hhi
      have h₃ : publicCount q a (n+1) = 1 + publicCount q a n := by
        simp [publicCount,hprime,hres]
      omega

-- A strict real bound transports to an exact closed natural cutoff,
-- without requiring computability of the real-valued analytic expression.
theorem publicCount_of_real_bound (q a x p : ℕ) (B : ℝ)
    (hp : p.Prime) (hr : p ≡ a [MOD q])
    (hB : (p : ℝ) < B) (hx : B ≤ (x : ℝ) + 1) :
    0 < publicCount q a x := by
  have hlt : p < x+1 := by
    exact_mod_cast (show (p : ℝ) < ((x+1 : ℕ) : ℝ) by
      push_cast; linarith)
  exact (publicCount_pos_iff q a x).mpr
    ⟨p,Nat.le_of_lt_succ hlt,hp,hr⟩

end Dashi.GRHDirichletWeightedPrimeExact
