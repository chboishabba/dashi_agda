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

-- Exact arithmetic enclosure for the ORIGINAL three R1 branches.
def weightedR1Upper (q : ℕ) (Q V Xq : ℝ) : ℝ :=
  if q<400000 then 0.014*Xq*Q+0.034*Xq+3.679*Q+263.886
  else if q<10^29 then 1.858*Q^2+3.679*Q+104.626
  else (0.297*V+0.603)*Q^2+3.679*Q+104.626

theorem epR1_le_weightedR1Upper {q : ℕ} (hq : 3≤q) {Q V Xq : ℝ}
    (hqlog : 1≤Real.log (q:ℝ)) (hQ : Real.log (q:ℝ)≤Q)
    (hV : Real.log Q≤V) (hX : 0≤Xq) (hXsq : (q:ℝ)≤Xq^2) :
    epR1 q≤weightedR1Upper q Q V Xq := by
  have hQ0 : 0≤Real.log (q:ℝ) := by linarith
  have hQ1 : 0<Q := by linarith
  have hV0 : 0≤Real.log (Real.log (q:ℝ)) := Real.log_nonneg hqlog
  have hV1 : Real.log (Real.log (q:ℝ))≤V :=
    (Real.log_le_log (by linarith : 0<Real.log (q:ℝ)) hQ).trans hV
  have hV2 : 0≤V := hV0.trans hV1
  have hX0 : Real.sqrt (q:ℝ)≤Xq := by
    have H := Real.sqrt_le_sqrt hXsq
    rwa [Real.sqrt_sq hX] at H
  have hX1 : 0≤Real.sqrt (q:ℝ) := Real.sqrt_nonneg _
  have hQsq := pow_le_pow_left₀ hQ0 hQ 2
  unfold epR1 weightedR1Upper
  dsimp
  split_ifs <;> gcongr

-- Literal five terms (not EP1), same pi lower cap, correct positive
-- denominator for x>=2. R is paid by the actual branch theorem above.
def weightedErrorUpper (phiL Q l L X R : ℝ) : ℝ :=
  let piL : ℝ := 3141592653589793/10^15
  ((1/(8*phiL)+1/6)/piL)*X*L^2+
  (0.184*Q+8.250)*X*L+
  (5.314*Q+124.318)*X+
  (5.048*Q^2+109.573*Q+725.316)*X/l+
  (2.015*Q+0.5)*L+R

theorem epError_le_weightedErrorUpper {q x : ℕ} (hq : 3≤q) (hx : 2≤x)
    {phiL Q l L X R : ℝ}
    (hphi0 : 0<phiL) (hphi : phiL≤(q.totient:ℝ))
    (hQ : Real.log (q:ℝ)≤Q) (hl : 0<l) (hlx : l≤Real.log (x:ℝ))
    (hL : Real.log (x:ℝ)≤L) (hX : 0≤X) (hXsq : (x:ℝ)≤X^2)
    (hR : epR1 q≤R) :
    epError q x≤weightedErrorUpper phiL Q l L X R := by
  let piL : ℝ := 3141592653589793/10^15
  let phi : ℝ := q.totient
  let Q0 := Real.log (q:ℝ)
  let L0 := Real.log (x:ℝ)
  let X0 := Real.sqrt (x:ℝ)
  have hp0 : 0<piL := by norm_num [piL]
  have hp : piL≤Real.pi := by dsimp [piL]; linarith [Real.pi_gt_d20]
  have hphi' : 0<phi := hphi0.trans_le hphi
  have hQ0 : 0≤Q0 := Real.log_nonneg (by exact_mod_cast (show 1≤q by omega))
  have hQ' : 0≤Q := hQ0.trans hQ
  have hL0 : 0<L0 := hl.trans_le hlx
  have hL' : 0<L := hL0.trans_le hL
  have hX0 : X0≤X := by
    have H := Real.sqrt_le_sqrt hXsq
    rwa [Real.sqrt_sq hX] at H
  have hX0nonneg : 0≤X0 := Real.sqrt_nonneg _
  have hA : (1/(8*Real.pi*phi)+1/(6*Real.pi))≤
      (1/(8*phiL)+1/6)/piL := by
    have h1 : 1/(8*phi)≤1/(8*phiL) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left hphi (by norm_num))
    have h2 : (1/(8*phi)+1/6)/Real.pi≤(1/(8*phiL)+1/6)/Real.pi :=
      div_le_div_of_nonneg_right (by linarith) Real.pi_pos.le
    have h3 : (1/(8*phiL)+1/6)/Real.pi≤(1/(8*phiL)+1/6)/piL :=
      div_le_div_of_nonneg_left (by positivity) hp0 hp
    have he : 1/(8*Real.pi*phi)+1/(6*Real.pi)=(1/(8*phi)+1/6)/Real.pi := by
      field_simp [Real.pi_ne_zero,hphi'.ne'] <;> ring
    rw [he]
    exact h2.trans h3
  have hQsq : Q0^2≤Q^2 := pow_le_pow_left₀ hQ0 hQ 2
  have hLsq : L0^2≤L^2 := pow_le_pow_left₀ hL0.le hL 2
  have h1 : (1/(8*Real.pi*phi)+1/(6*Real.pi))*X0*L0^2≤
      ((1/(8*phiL)+1/6)/piL)*X*L^2 := by gcongr
  have h2 : (0.184*Q0+8.250)*X0*L0≤(0.184*Q+8.250)*X*L := by gcongr
  have h3 : (5.314*Q0+124.318)*X0≤(5.314*Q+124.318)*X := by gcongr
  have h4 : (5.048*Q0^2+109.573*Q0+725.316)*X0/L0≤
      (5.048*Q^2+109.573*Q+725.316)*X/l := by gcongr
  have h5 : (2.015*Q0+0.5)*L0≤(2.015*Q+0.5)*L := by gcongr
  unfold epError weightedErrorUpper
  dsimp [phi,Q0,L0,X0,piL] at *
  linarith only [h1,h2,h3,h4,h5,hR]

-- The actual native main term divides the width by an upper totient
-- enclosure, before any signed log division.
theorem weighted_main_lower {q lo hi : ℕ} (hq : 3≤q) (hlh : lo≤hi)
    {phiU : ℝ} (hphi : (q.totient:ℝ)≤phiU) :
    ((hi:ℝ)-(lo:ℝ))/phiU≤(hi:ℝ)/(q.totient:ℝ)-(lo:ℝ)/(q.totient:ℝ) := by
  have hphi0 : 0<(q.totient:ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (show 0<q by omega)
  rw [← sub_div]
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr (by exact_mod_cast hlh)) hphi0 hphi

end Dashi.GRHEPWeightedIntervalExact
