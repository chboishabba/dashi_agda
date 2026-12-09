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


-- Exact endpoint enclosure used by scripts/reference/grh_ep_interval.py.
-- Every field is an arithmetic witness, not an authority for EP or GRH.
-- Keep the signed constant outside the positive-factor envelope.
def endpointUpper (phiL Q l L V X Y : ℝ) : ℝ :=
  let piL : ℝ := 3141592653589793/10^15
  ((1/(8*phiL)+1/6)/piL)*X*L+
  (0.184*Q+8.396)*X+
  (6.05*Q+158.745)*X/l+
  (5.048*Q^2+152.085*Q+1731.270)*X/l^2+
  (0.184*Q+8.250)*Y*V+
  (5.254*Q^2+121.765*Q+939.260)*Y+
  (80.768*Q^2+1753.168*Q+11605.056)*X/l^3-237.934

-- Integer root certificates need only nonnegativity and a power check.
theorem root_caps {x X Y : ℝ} (hx : 0≤x)
    (hX : 0≤X) (hY : 0≤Y) (hXsq : x≤X^2) (hYfour : x≤Y^4) :
    Real.sqrt x≤X ∧ Real.sqrt (Real.sqrt x)≤Y := by
  have H := Real.sqrt_le_sqrt hXsq
  rw [Real.sqrt_sq hX] at H
  have H' := Real.sqrt_le_sqrt hYfour
  rw [show Y^4=(Y^2)^2 by ring,Real.sqrt_sq (sq_nonneg Y)] at H'
  have K := Real.sqrt_le_sqrt H'
  rw [Real.sqrt_sq hY] at K
  exact ⟨H,K⟩

-- Monotone positive factors, exact negative constant. This receiver
-- matches the native scheduler's seven terms and fixed pi lower cap.
theorem epError_le_endpointUpper {q x : ℕ}
    (hq : 3≤q) (hx : q≤x)
    {phiL Q l L V X Y : ℝ}
    (hphi0 : 0<phiL) (hphi : phiL≤(q.totient:ℝ))
    (hQ : Real.log (q:ℝ)≤Q)
    (hl : 1≤l) (hlx : l≤Real.log (x:ℝ))
    (hL : Real.log (x:ℝ)≤L) (hV : Real.log L≤V)
    (hX : 0≤X) (hY : 0≤Y)
    (hXsq : (x:ℝ)≤X^2) (hYfour : (x:ℝ)≤Y^4) :
    epError q (x:ℝ)≤endpointUpper phiL Q l L V X Y := by
  let piL : ℝ := 3141592653589793/10^15
  let phi : ℝ := q.totient
  let Q0 := Real.log (q:ℝ)
  let L0 := Real.log (x:ℝ)
  let X0 := Real.sqrt (x:ℝ)
  let Y0 := Real.sqrt X0
  have hp0 : 0<piL := by norm_num [piL]
  have hp : piL≤Real.pi := by
    dsimp [piL]; linarith [Real.pi_gt_d20]
  have hphi' : 0<phi := hphi0.trans_le hphi
  have hQ0 : 0≤Q0 := Real.log_nonneg (by exact_mod_cast (show 1≤q by omega))
  have hQ' : 0≤Q := hQ0.trans hQ
  have hl0 : 0<l := by linarith
  have hL0 : 0<L0 := hl0.trans_le hlx
  have hL' : 0<L := hL0.trans_le hL
  have hV0 : 0≤Real.log L0 := Real.log_nonneg (hl.trans hlx)
  have hV' : Real.log L0≤V := (Real.log_le_log hL0 hL).trans hV
  have hV'' : 0≤V := hV0.trans hV'
  have ⟨hX0,hY0⟩ := root_caps (by positivity : 0≤(x:ℝ)) hX hY hXsq hYfour
  -- Explicitly compare the two equivalent representations of A.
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
  -- All seven terms use monotone factors on the stated positive domain.
  have hQsq : Q0^2≤Q^2 := pow_le_pow_left₀ hQ0 hQ 2
  have hlsq : l^2≤L0^2 := pow_le_pow_left₀ hl0.le hlx 2
  have hlcube : l^3≤L0^3 := pow_le_pow_left₀ hl0.le hlx 3
  have hX0nonneg : 0≤X0 := Real.sqrt_nonneg _
  have hY0nonneg : 0≤Y0 := Real.sqrt_nonneg _
  have h1 : (1/(8*Real.pi*phi)+1/(6*Real.pi))*X0*L0≤
      ((1/(8*phiL)+1/6)/piL)*X*L := by
    gcongr
  have h2 : (0.184*Q0+8.396)*X0≤(0.184*Q+8.396)*X := by gcongr
  have h3 : (6.05*Q0+158.745)*X0/L0≤(6.05*Q+158.745)*X/l := by gcongr
  have h4 : (5.048*Q0^2+152.085*Q0+1731.270)*X0/L0^2≤
      (5.048*Q^2+152.085*Q+1731.270)*X/l^2 := by gcongr
  have h5 : (0.184*Q0+8.250)*Y0*Real.log L0≤(0.184*Q+8.250)*Y*V := by gcongr
  have h6 : (5.254*Q0^2+121.765*Q0+939.260)*Y0≤
      (5.254*Q^2+121.765*Q+939.260)*Y := by gcongr
  have h7 : (80.768*Q0^2+1753.168*Q0+11605.056)*X0/L0^3≤
      (80.768*Q^2+1753.168*Q+11605.056)*X/l^3 := by gcongr
  unfold epError endpointUpper
  dsimp [phi,Q0,L0,X0,Y0,piL] at *
  linarith only [h1,h2,h3,h4,h5,h6,h7]

open MeasureTheory intervalIntegral
open scoped Interval

-- One right-endpoint rectangle. Duplicated partition points are
-- permitted; no division by width and no strict monotone requirement.
theorem right_rectangle_lower {a b L : ℝ}
    (ha : 3≤a) (hab : a≤b) (hL : Real.log b≤L) :
    (b-a)/L≤∫ t in a..b, 1/Real.log t := by
  have hb : 1<b := by linarith
  have hL0 : 0<L := (Real.log_pos hb).trans_le hL
  have hi : IntervalIntegrable (fun t : ℝ => 1/Real.log t) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    apply continuousOn_const.div
    · exact Real.continuousOn_log.mono (fun t ht => by
        have ht0 : 0<t := by linarith [ht.1]
        simp [ht0.ne'])
    · intro t ht
      exact (Real.log_pos (by linarith [ht.1])).ne'
  have H := intervalIntegral.integral_mono_on hab
    (intervalIntegrable_const (c:=(1:ℝ)/L)) hi (fun t ht => by
      have ht1 : 1<t := by linarith [ht.1]
      have ht0 : 0<t := by linarith
      exact one_div_le_one_div_of_le (Real.log_pos ht1)
        ((Real.log_le_log ht0 ht.2).trans hL))
  rw [intervalIntegral.integral_const] at H
  simpa [smul_eq_mul,div_eq_mul_inv,mul_comm] using H

def rectangleSum (p logs : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n,(p (j+1)-p j)/logs (j+1)

theorem rectangleSum_nonneg (p logs : ℕ → ℝ) (n : ℕ)
    (hp : Monotone p) (h0 : 3≤p 0)
    (hl : ∀ j, Real.log (p j)≤logs j) :
    0≤rectangleSum p logs n := by
  unfold rectangleSum
  apply Finset.sum_nonneg
  intro j hj
  have H : 3≤p (j+1) := h0.trans (hp (Nat.zero_le _))
  have hlog : 0<logs (j+1) := (Real.log_pos (by linarith)).trans_le (hl _)
  exact div_nonneg (sub_nonneg.mpr (hp (Nat.le_succ j))) hlog.le

theorem rectangleSum_lower (p logs : ℕ → ℝ) (n : ℕ)
    (hp : Monotone p) (h0 : 3≤p 0)
    (hl : ∀ j, Real.log (p j)≤logs j) :
    rectangleSum p logs n≤∫ t in p 0..p n, 1/Real.log t := by
  have hi (a b : ℕ) (hab : a≤b) :
      IntervalIntegrable (fun t : ℝ => 1/Real.log t) volume (p a) (p b) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (hp hab)]
    apply continuousOn_const.div
    · exact Real.continuousOn_log.mono (fun t ht => by
        have H := h0.trans ((hp (Nat.zero_le a)).trans ht.1)
        have ht0 : 0<t := by linarith
        simp [ht0.ne'])
    · intro t ht
      have H := h0.trans ((hp (Nat.zero_le a)).trans ht.1)
      exact (Real.log_pos (by linarith)).ne'
  induction n with
  | zero => simp [rectangleSum]
  | succ n ih =>
    have H := right_rectangle_lower (h0.trans (hp (Nat.zero_le n)))
      (hp (Nat.le_succ n)) (hl (n+1))
    have H' := intervalIntegral.integral_add_adjacent_intervals
      (hi 0 n (Nat.zero_le n)) (hi n (n+1) (Nat.le_succ n))
    unfold rectangleSum at *
    rw [Finset.sum_range_succ]
    linarith only [ih,H,H']

-- The actual scheduler divides its rectangle sum by an upper
-- totient enclosure. No integral approximation sign is reversed.
theorem rectangle_projected_lower {q : ℕ} (hq : 3≤q)
    (p logs : ℕ → ℝ) (n : ℕ) {phiU : ℝ}
    (hp : Monotone p) (h0 : 3≤p 0)
    (hl : ∀ j, Real.log (p j)≤logs j)
    (hphi : (q.totient:ℝ)≤phiU) :
    rectangleSum p logs n/phiU≤
      (∫ t in p 0..p n, 1/Real.log t)/(q.totient:ℝ) := by
  have hphi0 : 0<(q.totient:ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (show 0<q by omega)
  have H := rectangleSum_nonneg p logs n hp h0 hl
  exact (div_le_div_of_nonneg_left H hphi0 hphi).trans
    (div_le_div_of_nonneg_right (rectangleSum_lower p logs n hp h0 hl) hphi0.le)

#print axioms root_caps
#print axioms epError_le_endpointUpper
#print axioms rectangle_projected_lower

end Dashi.GRHEPIntervalAcquisitionExact
