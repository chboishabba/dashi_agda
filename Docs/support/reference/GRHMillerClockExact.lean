import GRHNonresidueClockExact

/-! Conditional strong-Miller acquisition, on an explicit mathematical
predicate. The pinned LLS Miller.Reduction dependency is not accessible;
do not identify this predicate with that source by name alone.
The C implementation and mathematical proof are separate from kernel
acceptance and from a compiled-language correspondence theorem. -/
namespace Dashi.GRHMillerClockExact
open Dashi.GRHNonresidueClockExact

def cap (n : ℕ) : ℕ := min (n-1) (2*bitWidth n^2)

-- Literal strong-test condition for a supplied decomposition n-1=2^s*d.
-- This is a specification, not the binary modular-power implementation.
def StrongPass (n a d s : ℕ) : Prop :=
  a^d % n = 1 ∨ ∃ j ∈ Finset.range s, a^(2^j*d) % n = n-1

def BachWitnessSource : Prop :=
  ∀ n d s : ℕ, 3 ≤ n → n % 2 = 1 → ¬n.Prime →
    n-1 = 2^s*d → d % 2 = 1 →
    ∃ a : ℕ, 2 ≤ a ∧ a < n ∧
      (a:ℝ) ≤ 2*(Real.log n)^2 ∧ ¬StrongPass n a d s

theorem witness_within_cap (source : BachWitnessSource)
    {n d s : ℕ} (hn : 3 ≤ n) (ho : n % 2 = 1) (hp : ¬n.Prime)
    (hd : n-1 = 2^s*d) (hodd : d % 2 = 1) :
    ∃ a : ℕ, 2 ≤ a ∧ a ≤ cap n ∧ ¬StrongPass n a d s := by
  obtain ⟨a,ha,han,hab,hfail⟩ := source n d s hn ho hp hd hodd
  have hl := log_le_bitWidth (show 0<n by omega)
  have h0 : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤n by omega))
  have hs : (Real.log (n:ℝ))^2 ≤ (bitWidth n:ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hl)
      (show 0 ≤ (bitWidth n:ℝ)+Real.log n by positivity)]
  have hb : (a:ℝ) ≤ 2*(bitWidth n:ℝ)^2 := hab.trans (by linarith)
  have hb' : a ≤ 2*bitWidth n^2 := by exact_mod_cast hb
  exact ⟨a,ha,le_min (by omega) hb',hfail⟩

theorem complete_pass_implies_prime (source : BachWitnessSource)
    {n d s : ℕ} (hn : 3 ≤ n) (ho : n % 2 = 1)
    (hd : n-1 = 2^s*d) (hodd : d % 2 = 1)
    (pass : ∀ a : ℕ, 2 ≤ a → a ≤ cap n → StrongPass n a d s) :
    n.Prime := by
  by_contra h
  obtain ⟨a,ha,hb,hfail⟩ := witness_within_cap source hn ho h hd hodd
  exact hfail (pass a ha hb)

theorem cap_le (n : ℕ) : cap n ≤ 2*bitWidth n^2 := min_le_right _ _

-- Charge every tested base for at most 2b binary-power products and b
-- repeated squarings. No amortization assumption or ignored verification.
theorem modular_product_bound (n probes products : ℕ)
    (hp : probes ≤ cap n) (hc : products ≤ probes*(3*bitWidth n)) :
    products ≤ 6*bitWidth n^3 := by
  calc
    products ≤ probes*(3*bitWidth n) := hc
    _ ≤ (2*bitWidth n^2)*(3*bitWidth n) :=
      Nat.mul_le_mul_right _ (hp.trans (cap_le n))
    _ = _ := by ring

end Dashi.GRHMillerClockExact
