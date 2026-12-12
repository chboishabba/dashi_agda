import GRHProgressionReceiptExact
import GRHEPIntervalAcquisitionExact

/-! Johl Brown / DASHI. Exact prefix count for the DPJ1 journal.
Uses the original publicCount, append_prime/rejected and interval
existence owners. Native byte/refinement and kernel acceptance remain
separate. Source-written proof bodies. -/
namespace Dashi.GRHJournalReceiptExact
open Dashi.GRHDirichletWeightedPrimeExact
open Dashi.GRHProgressionReceiptExact
open Dashi.GRHEPIntervalAcquisitionExact

def NoHit (q a l h : ℕ) : Prop :=
  ¬ ∃ p : ℕ, l < p ∧ p ≤ h ∧ p.Prime ∧ p % q = a % q

theorem noHit_count_eq {q a l h : ℕ} (hl : l ≤ h)
    (hn : NoHit q a l h) :
    publicCount q a l = publicCount q a h := by
  have hm := publicCount_mono q a hl
  by_contra ne
  have hlt : publicCount q a l < publicCount q a h := by omega
  exact hn ((publicCount_interval_iff q a l h).mp hlt)

-- A sparse step includes the gap before its one-candidate receipt.
-- Euclidean stepping supplies NoHit; a valid prime or composite
-- receipt supplies the literal decision on the next candidate.
inductive Prefix (q a lo : ℕ) : ℕ → ℕ → Prop
  | empty : Prefix q a lo lo 0
  | hit {cur c n : ℕ} :
      Prefix q a lo cur c → cur ≤ n → NoHit q a cur n →
      (n+1).Prime → (n+1) % q = a % q →
      Prefix q a lo (n+1) (c+1)
  | miss {cur c n : ℕ} :
      Prefix q a lo cur c → cur ≤ n → NoHit q a cur n →
      ¬ ((n+1).Prime ∧ (n+1) % q = a % q) →
      Prefix q a lo (n+1) c

theorem prefix_exact {q a lo cur c : ℕ} (h : Prefix q a lo cur c) :
    lo ≤ cur ∧ publicCount q a cur-publicCount q a lo = c := by
  induction h with
  | empty => simp
  | @hit cur c n hp hcn hgap hprime hres ih =>
    have hn : lo ≤ n := ih.1.trans hcn
    have he := noHit_count_eq hcn hgap
    have hstep := append_prime hn hprime hres
    rw [← he, ih.2] at hstep
    exact ⟨by omega, hstep⟩
  | @miss cur c n hp hcn hgap hreject ih =>
    have he := noHit_count_eq hcn hgap
    have hstep := append_rejected (q := q) (a := a) (lo := lo) (hi := n) hreject
    rw [← he, ih.2] at hstep
    exact ⟨by omega, hstep⟩

theorem exhausted_exact {q a lo cur hi c : ℕ}
    (h : Prefix q a lo cur c) (hcur : cur ≤ hi)
    (htail : NoHit q a cur hi) :
    publicCount q a hi-publicCount q a lo = c := by
  rw [← noHit_count_eq hcur htail]
  exact (prefix_exact h).2

-- A complete independently verified journal cannot have fewer primes
-- than a valid conditional analytical lower bound under its premises.
-- An incomplete prefix supplies no such contradiction.
theorem exhausted_ep_consistency {q a lo cur hi c k : ℕ}
    {li : ℝ → ℝ} {main elo ehi : ℝ}
    (hq : 3 ≤ q) (hlo : q ≤ lo) (hhi : lo ≤ hi)
    (ha : a.Coprime q) (hs : EPSource li)
    (hm : main ≤ li hi/(q.totient:ℝ)-li lo/(q.totient:ℝ))
    (hel : Dashi.GRHEPIntervalAcquisitionExact.epError q lo ≤ elo) (heh : Dashi.GRHEPIntervalAcquisitionExact.epError q hi ≤ ehi)
    (hk : (k:ℝ)-1 ≤ main-elo-ehi)
    (hprefix : Prefix q a lo cur c) (hcur : cur ≤ hi)
    (htail : NoHit q a cur hi) : k ≤ c := by
  have H := integer_lower (k := k) (endpoint_lower hq hlo hhi ha hs hm hel heh) hk
  rw [exhausted_exact hprefix hcur htail] at H
  exact H

end Dashi.GRHJournalReceiptExact
