import GRHDirichletWeightedPrimeExact
import GRHProgressionReceiptExact
import GRHEPIntervalAcquisitionExact

/-! Direct interval receiver from the actual EP Theorem 3 weighted sum.
Ernvall-Hytönen–Palojärvi, arXiv:2003.01925v4, pp. 2–3.
Reuse the original psi, theta, residual, publicCount and epError.
Source-written proof bodies, not kernel receipts. The local proper-power
budget and the actual analytic EP estimate remain explicit premises. -/
noncomputable section
namespace Dashi.GRHEPWeightedIntervalExact
open Dashi.GRHDirichletWeightedPrimeExact
open Dashi.GRHProgressionReceiptExact

theorem theta_interval_le_log (q a lo H : ℕ) [NeZero q]
    (hH : 1 ≤ H) :
    ∀ hi : ℕ, lo ≤ hi → hi ≤ H →
      theta (a : ZMod q) hi - theta (a : ZMod q) lo ≤
        ((publicCount q a hi-publicCount q a lo : ℕ) : ℝ) * Real.log H := by
  intro hi
  induction hi with
  | zero =>
    intro hlo _
    have he : lo = 0 := by omega
    subst lo
    simp
  | succ n ih =>
    intro hlo hhi
    by_cases hn : lo ≤ n
    · have hprev := ih hn (by omega)
      have ht : theta (a : ZMod q) (n+1) =
          theta (a : ZMod q) n +
            (if (a : ZMod q) = ((n+1 : ℕ) : ZMod q) ∧ (n+1).Prime
             then Real.log (n+1 : ℕ) else 0) := by
        rw [theta_log _ (n+1), theta_log _ n, Finset.sum_range_succ]
      by_cases hp : (n+1).Prime ∧ (n+1) % q = a % q
      · have hr := (nat_residue_iff q a (n+1)).mpr hp.2
        have hc := append_prime (q := q) (a := a) (lo := lo) (hi := n)
          hn hp.1 hp.2
        have hl : Real.log (n+1 : ℕ) ≤ Real.log H :=
          Real.log_le_log (by positivity) (by exact_mod_cast hhi)
        rw [ht, if_pos ⟨hr,hp.1⟩, hc, Nat.cast_add, Nat.cast_one]
        nlinarith only [hprev,hl]
      · have hr : ¬ ((a : ZMod q) = ((n+1 : ℕ) : ZMod q) ∧ (n+1).Prime) := by
          rintro ⟨he,hp'⟩
          exact hp ⟨hp',(nat_residue_iff q a (n+1)).mp he⟩
        rw [ht, if_neg hr, append_rejected (q := q) (a := a) (lo := lo)
          (hi := n) hp]
        linarith
    · have he : lo = n+1 := by omega
      subst lo
      simp

-- Only literal endpoint weighted estimates are needed. No li/Ei
-- normalization and no global unweighted prime-count estimate.
theorem weighted_interval_lower {q a lo hi : ℕ} [NeZero q]
    (hlo : lo ≤ hi) (hhi : 2 ≤ hi) {w R : ℝ}
    (hel : |psi (a : ZMod q) lo - (lo : ℝ)/(q.totient : ℝ)| < Dashi.GRHDirichletWeightedPrimeExact.epError q lo)
    (heh : |psi (a : ZMod q) hi - (hi : ℝ)/(q.totient : ℝ)| < Dashi.GRHDirichletWeightedPrimeExact.epError q hi)
    (hw : w ≤ (hi : ℝ)/(q.totient : ℝ)-(lo : ℝ)/(q.totient : ℝ)-
      Dashi.GRHDirichletWeightedPrimeExact.epError q lo-Dashi.GRHDirichletWeightedPrimeExact.epError q hi)
    (hR : residual (a : ZMod q) hi-residual (a : ZMod q) lo ≤ Real.log hi*R) :
    w / Real.log hi - R < ((publicCount q a hi-publicCount q a lo : ℕ) : ℝ) := by
  have hl := abs_lt.mp hel
  have hh := abs_lt.mp heh
  have hW : w < psi (a : ZMod q) hi-psi (a : ZMod q) lo := by
    linarith [hl.2,hh.1]
  have ht := theta_interval_le_log q a lo hi (by omega) hi hlo le_rfl
  have hp := prime_power_split (a : ZMod q) hi
  have hp' := prime_power_split (a : ZMod q) lo
  have hlog : 0 < Real.log hi := Real.log_pos (by exact_mod_cast (show 1 < hi by omega))
  have H : w < (((publicCount q a hi-publicCount q a lo : ℕ) : ℝ)+R)*Real.log hi := by
    nlinarith only [hW,ht,hp,hp',hR]
  have hd := (div_lt_iff₀ hlog).2 H
  linarith

theorem weighted_interval_count {q a lo hi k : ℕ} [NeZero q]
    {w R : ℝ} (hlo : lo ≤ hi) (hhi : 2 ≤ hi)
    (hel : |psi (a : ZMod q) lo - (lo : ℝ)/(q.totient : ℝ)| < Dashi.GRHDirichletWeightedPrimeExact.epError q lo)
    (heh : |psi (a : ZMod q) hi - (hi : ℝ)/(q.totient : ℝ)| < Dashi.GRHDirichletWeightedPrimeExact.epError q hi)
    (hw : w ≤ (hi : ℝ)/(q.totient : ℝ)-(lo : ℝ)/(q.totient : ℝ)-
      Dashi.GRHDirichletWeightedPrimeExact.epError q lo-Dashi.GRHDirichletWeightedPrimeExact.epError q hi)
    (hR : residual (a : ZMod q) hi-residual (a : ZMod q) lo ≤ Real.log hi*R)
    (hk : (k : ℝ)-1 ≤ w/Real.log hi-R) :
    k ≤ publicCount q a hi-publicCount q a lo :=
  Dashi.GRHEPIntervalAcquisitionExact.integer_lower
    (weighted_interval_lower hlo hhi hel heh hw hR) hk

end Dashi.GRHEPWeightedIntervalExact
