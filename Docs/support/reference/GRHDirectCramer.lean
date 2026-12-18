import Main
import Cramer.Main6
import GRHNativePublicCountExact

/-! The strict next-prime endpoint, not the closed CMS interval.
Carneiro–Milinovich–Soundararajan (2019), senamakel Cramer formalization.
Isolated 4.36 source only. -/
namespace Dashi.GRHDirectCramer

open Dashi.GRHDirichletWeightedPrimeExact

theorem prime_gap : Cramer.CMSPrimeGap :=
  Cramer.cmsPrimeGap_of_RH _root_.riemannHypothesis

theorem strict_prime_interval (lo : ℕ) (hlo : 5 ≤ lo) :
    ∃ p : ℕ, p.Prime ∧ (lo : ℝ) < p ∧
      (p : ℝ) ≤ (lo : ℝ) + 22/25 * Real.sqrt lo * Real.log lo :=
  Cramer.primeInShortInterval_cms_of_RH _root_.riemannHypothesis
    (by exact_mod_cast hlo)

theorem strict_public_count (lo hi : ℕ) (hlo : 5 ≤ lo)
    (hhi : (lo : ℝ) + 22/25 * Real.sqrt lo * Real.log lo ≤ (hi : ℝ)) :
    publicCount 1 0 lo < publicCount 1 0 hi := by
  obtain ⟨p,hp,hl,hu⟩ := strict_prime_interval lo hlo
  apply (publicCount_interval_iff 1 0 lo hi).mpr
  exact ⟨p,by exact_mod_cast hl,by exact_mod_cast hu.trans hhi,hp,by simp⟩

#print axioms prime_gap
#print axioms strict_prime_interval
#print axioms strict_public_count

end Dashi.GRHDirectCramer
