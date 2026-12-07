import GRHNativePublicCountExact
import Mathlib

/-! Johl Brown / DASHI. Conditional EP Theorem 1 -> literal public
interval count and existence. Ernvall-Hytönen–Palojärvi,
arXiv:2003.01925v4 p.2, Math. Comp. 91 (2022), DOI 10.1090/MCOM/3691.
The estimate and the logarithmic integral increment are explicit source
premises, not new axioms or a proof of GRH. Source-written, unelaborated. -/
noncomputable section
namespace Dashi.GRHEPIntervalAcquisitionExact
open Dashi.GRHDirichletWeightedPrimeExact

def epError (q : ℕ) (x : ℝ) : ℝ :=
  let Q := Real.log q
  let L := Real.log x
  let X := Real.sqrt x
  let Y := Real.sqrt X
  (1/(8*Real.pi*(q.totient:ℝ))+1/(6*Real.pi))*X*L
    +(0.184*Q+8.396)*X
    +(6.05*Q+158.745)*X/L
    +(5.048*Q^2+152.085*Q+1731.270)*X/L^2
    +(0.184*Q+8.250)*Y*Real.log L
    +(5.254*Q^2+121.765*Q+939.260)*Y
    +(80.768*Q^2+1753.168*Q+11605.056)*X/L^3-237.934

-- The integer-endpoint specialization of the published conditional
-- theorem. The supplied li must use its normalization, not Li from 2.
def EPSource (li : ℝ → ℝ) : Prop :=
  ∀ (q a x : ℕ), 3 ≤ q → q ≤ x → a.Coprime q →
    |(publicCount q a x : ℝ)-li x/(q.totient:ℝ)| < epError q x

-- Only the increment is used by the scheduler. Retain this explicit
-- input until the canonical logarithmic-integral source is admitted.
def LiIncrement (li : ℝ → ℝ) : Prop :=
  ∀ (lo hi : ℝ), 3 ≤ lo → lo ≤ hi →
    li hi-li lo = ∫ t in lo..hi, (1:ℝ)/Real.log t

-- Reverse solve the actual endpoint count. No use of primality testing,
-- existence heuristics or rounding a real main term into an exact count.
theorem endpoint_lower {q a lo hi : ℕ} {li : ℝ → ℝ}
    (hq : 3 ≤ q) (hlo : q ≤ lo) (hhi : lo ≤ hi)
    (ha : a.Coprime q) (hs : EPSource li)
    {main elo ehi : ℝ}
    (hm : main ≤ li hi/(q.totient:ℝ)-li lo/(q.totient:ℝ))
    (hel : epError q lo ≤ elo) (heh : epError q hi ≤ ehi) :
    main-elo-ehi < (publicCount q a hi-publicCount q a lo : ℕ) := by
  have hl := abs_lt.mp (hs q a lo hq hlo ha)
  have hh := abs_lt.mp (hs q a hi hq (hlo.trans hhi) ha)
  have hcount := publicCount_mono q a hhi
  rw [Nat.cast_sub hcount]
  linarith [hl.2,hh.1]

-- A strict real lower bound upgrades to an inclusive natural count.
-- The Python scheduler computes max(0,floor(lower)+1).
theorem integer_lower {q a lo hi k : ℕ} {lower : ℝ}
    (h : lower < (publicCount q a hi-publicCount q a lo : ℕ))
    (hk : (k:ℝ)-1 ≤ lower) :
    k ≤ publicCount q a hi-publicCount q a lo := by
  by_contra! hn
  have hn' : publicCount q a hi-publicCount q a lo+1 ≤ k := by omega
  have hR : ((publicCount q a hi-publicCount q a lo : ℕ):ℝ)+1 ≤ k := by
    exact_mod_cast hn'
  linarith

theorem interval_witness {q a lo hi : ℕ}
    (h : 1 ≤ publicCount q a hi-publicCount q a lo) :
    ∃ p : ℕ, lo < p ∧ p ≤ hi ∧ p.Prime ∧ p % q = a % q := by
  apply (publicCount_interval_iff q a lo hi).mp
  omega

theorem ep_scheduled_witness {q a lo hi : ℕ} {li : ℝ → ℝ}
    (hq : 3 ≤ q) (hlo : q ≤ lo) (hhi : lo ≤ hi)
    (ha : a.Coprime q) (hs : EPSource li)
    {main elo ehi : ℝ}
    (hm : main ≤ li hi/(q.totient:ℝ)-li lo/(q.totient:ℝ))
    (hel : epError q lo ≤ elo) (heh : epError q hi ≤ ehi)
    (hmargin : 0 ≤ main-elo-ehi) :
    ∃ p : ℕ, lo < p ∧ p ≤ hi ∧ p.Prime ∧ p % q = a % q := by
  apply interval_witness
  apply integer_lower (endpoint_lower hq hlo hhi ha hs hm hel heh)
  simpa using hmargin

end Dashi.GRHEPIntervalAcquisitionExact
