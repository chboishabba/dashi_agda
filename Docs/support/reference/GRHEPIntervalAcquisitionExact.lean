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

-- Contiguous sections of the same partition glue before integer projection.
theorem rectangleSum_split (p logs : ℕ → ℝ) (m n : ℕ) :
    rectangleSum p logs (m+n) =
      rectangleSum p logs m +
      rectangleSum (fun j => p (m+j)) (fun j => logs (m+j)) n := by
  unfold rectangleSum
  rw [Finset.sum_range_add]
  <;> simp only [Nat.add_assoc]

theorem rectangle_margin_glue (p logs : ℕ → ℝ) (m n : ℕ)
    (phiU E0 E1 E2 : ℝ) :
    rectangleSum p logs (m+n)/phiU-E0-E2 =
      (rectangleSum p logs m/phiU-E0-E1) +
      (rectangleSum (fun j => p (m+j)) (fun j => logs (m+j)) n/phiU-E1-E2) +
      2*E1 := by
  rw [rectangleSum_split, add_div]
  ring

-- Finite-chain actual rectangle identity, not only an arbitrary list of
-- supplied main terms. The offsets address the same original partition.
def rectangleChain (p logs : ℕ → ℝ) (start : ℕ) : List ℕ → ℝ
  | [] => 0
  | k :: ks =>
      rectangleSum (fun j => p (start+j)) (fun j => logs (start+j)) k +
        rectangleChain p logs (start+k) ks

theorem rectangleChain_eq (p logs : ℕ → ℝ) (start : ℕ) (widths : List ℕ) :
    rectangleChain p logs start widths =
      rectangleSum (fun j => p (start+j)) (fun j => logs (start+j)) widths.sum := by
  induction widths generalizing start with
  | nil => simp [rectangleChain, rectangleSum]
  | cons k ks ih =>
    rw [rectangleChain, ih, List.sum_cons]
    rw [rectangleSum_split (fun j => p (start+j)) (fun j => logs (start+j)) k ks.sum]
    simp only [Nat.add_assoc]

-- Literal public count is additive on the same strict interval base.
theorem publicCount_interval_compose (q a lo mid hi : ℕ)
    (hl : lo≤mid) (hr : mid≤hi) :
    publicCount q a hi-publicCount q a lo =
      (publicCount q a mid-publicCount q a lo) +
      (publicCount q a hi-publicCount q a mid) := by
  have h₁ := publicCount_mono q a hl
  have h₂ := publicCount_mono q a hr
  omega

-- The oriented boundary readout is distinct from the unsigned EP loss.
-- Each internal endpoint cancels once with its oppositely oriented copy.
theorem oriented_endpoint_chain (E : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, (E (j+1)-E j)) = E n-E 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    linarith only [ih]

-- Universal nonempty chain of compatible sections. M is their already
-- enclosed main term; E is one shared cap at each indexed boundary.
theorem endpoint_margin_chain (M E : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range (n+1), M j)-E 0-E (n+1) =
      (∑ j ∈ Finset.range (n+1), (M j-E j-E (j+1))) +
      2*(∑ j ∈ Finset.range n, E (j+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Nat.succ_eq_add_one, Finset.sum_range_succ] at ih ⊢
    linarith only [ih]

-- The opposite phase labels are not scalars identified with zero.
-- This is the arithmetic seam comparison used by the EP specialization.
theorem endpoint_seam_zero (rightCap leftCap : ℝ) (h : rightCap=leftCap) :
    rightCap-leftCap=0 := sub_eq_zero.mpr h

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


-- The native log enclosure uses the positive odd-power series with
-- the first omitted denominator retained. Mathlib owns the exact
-- derivative of its finite residual (Log/Deriv.lean).
def logOddSum (n : ℕ) (z : ℝ) : ℝ :=
  2*(∑ j ∈ Finset.range n,z^(2*j+1)/(2*j+1:ℕ))

def logOddTail (n : ℕ) (z : ℝ) : ℝ :=
  2*z^(2*n+1)/((2*n+1:ℕ)*(1-z^2))

theorem logOdd_enclosure (n : ℕ) {z : ℝ} (hz : 0≤z) (hz1 : z<1) :
    logOddSum n z≤Real.log ((1+z)/(1-z)) ∧
    Real.log ((1+z)/(1-z))≤logOddSum n z+logOddTail n z := by
  have hz2 : 0<1-z^2 := by nlinarith [mul_nonneg hz (sub_nonneg.mpr hz1.le)]
  let F := fun t : ℝ => 1/2*Real.log ((1+t)/(1-t))-
    ∑ j ∈ Finset.range n,t^(2*j+1)/(2*j+1:ℕ)
  let G := fun t : ℝ => (t^2)^n/(1-t^2)
  let H := fun t : ℝ => t^(2*n)/(1-z^2)
  have hF (t : ℝ) (ht : t∈Set.Icc 0 z) :
      HasDerivAt F (G t) t := by
    simpa [F,G,Nat.cast_add,Nat.cast_mul,Nat.cast_one] using
      (Real.hasDerivAt_half_log_one_add_div_one_sub_sub_sum_range n
        (show -1<t by linarith [ht.1]) (ht.2.trans_lt hz1))
  have hG : ContinuousOn G (Set.Icc 0 z) := by
    dsimp [G]
    apply ContinuousOn.div ((continuousOn_id.pow 2).pow n)
      (continuousOn_const.sub (continuousOn_id.pow 2))
    intro t ht
    have ht0 : 0≤t := ht.1
    have ht1 : t<1 := ht.2.trans_lt hz1
    have hp : 0<1-t^2 := by nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ht1.le)]
    exact hp.ne'
  have hH : Continuous H := by
    dsimp [H]; fun_prop
  have hiG := hG.intervalIntegrable_of_Icc hz
  have hiH := hH.intervalIntegrable 0 z
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hF t (by simpa [Set.uIcc_of_le hz] using ht)) hiG
  have hF0 : F 0=0 := by
    simp [F,Finset.sum_eq_zero]
  rw [hF0,sub_zero] at hFTC
  have hmono := intervalIntegral.integral_mono_on hz hiG hiH (fun t ht => by
    have ht0 : 0≤t := ht.1
    have hsq := pow_le_pow_left₀ ht0 ht.2 2
    dsimp [G,H]
    rw [← pow_mul]
    exact div_le_div_of_nonneg_left (by positivity) hz2 (by linarith))
  have hder (t : ℝ) : HasDerivAt
      (fun u : ℝ => u^(2*n+1)/((2*n+1:ℕ)*(1-z^2))) (H t) t := by
    have hden : (0:ℝ)<((2*n+1:ℕ):ℝ)*(1-z^2) := by positivity
    convert (hasDerivAt_pow (2*n+1) t).div_const
      (((2*n+1:ℕ):ℝ)*(1-z^2)) using 1
    dsimp [H]
    simp only [Nat.add_sub_cancel]
    field_simp [hden.ne',hz2.ne'] <;> ring
  have hFTC' := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hder t) hiH
  rw [hFTC,hFTC'] at hmono
  have hzero : (0:ℝ)^(2*n+1)=0 := zero_pow (by omega)
  simp only [hzero,zero_div,sub_zero] at hmono
  have hlow := Real.sum_range_le_log_div hz hz1 n
  unfold logOddSum logOddTail
  dsimp [F] at hmono
  push_cast at hlow ⊢
  constructor
  · linarith
  · push_cast at hmono
    linarith

-- Dyadic range reduction is exactly x=2^k*y, 1<=y<2.
-- The native binary length computation only proposes k; replay needs
-- these algebraic premises and the finite rational enclosure.
theorem dyadic_log_enclosure (n k : ℕ) {x y : ℝ}
    (hy : 1≤y) (hy2 : y≤2) (hx : x=2^k*y) :
    (k:ℝ)*logOddSum n (1/3)+logOddSum n ((y-1)/(y+1))≤Real.log x ∧
    Real.log x≤(k:ℝ)*(logOddSum n (1/3)+logOddTail n (1/3))+
      logOddSum n ((y-1)/(y+1))+logOddTail n ((y-1)/(y+1)) := by
  have hy0 : 0<y := by linarith
  have hy1 : 0<y+1 := by linarith
  let z := (y-1)/(y+1)
  have hz : 0≤z := by dsimp [z]; positivity
  have hz1 : z<1 := by dsimp [z]; apply (div_lt_iff₀ hy1).2; linarith
  have he : (1+z)/(1-z)=y := by
    have hden : 1-z≠0 := by linarith
    apply (div_eq_iff hden).2
    dsimp [z]
    field_simp [hy1.ne'] <;> ring
  have H := logOdd_enclosure n hz hz1
  rw [he] at H
  have H2 := logOdd_enclosure n (show (0:ℝ)≤1/3 by norm_num) (by norm_num)
  norm_num at H2
  have hxlog : Real.log x=(k:ℝ)*Real.log 2+Real.log y := by
    rw [hx,Real.log_mul (by positivity : (2:ℝ)^k≠0) hy0.ne',Real.log_pow]
  rw [hxlog]
  have Hlo := mul_le_mul_of_nonneg_left H2.1 (Nat.cast_nonneg k)
  have Hhi := mul_le_mul_of_nonneg_left H2.2 (Nat.cast_nonneg k)
  change (k:ℝ)*logOddSum n (1/3)+logOddSum n z≤_ ∧
    _≤(k:ℝ)*(logOddSum n (1/3)+logOddTail n (1/3))+logOddSum n z+logOddTail n z
  constructor <;> linarith [H.1,H.2]

-- Both branches of the native totient estimator have exact support.
theorem totient_coarse_caps {q : ℕ} (hq : 3≤q) :
    (2:ℝ)≤q.totient ∧ (q.totient:ℝ)≤q := by
  have hp := Nat.totient_pos.mpr (show 0<q by omega)
  have h2 : 2≤q.totient := by
    by_contra! h
    have hd := Nat.dvd_two_of_totient_le_one (show 0<q by omega) (by omega : q.totient≤1)
    have H := Nat.le_of_dvd (by decide : 0<2) hd
    omega
  exact ⟨by exact_mod_cast h2,by exact_mod_cast Nat.totient_le q⟩

theorem totient_exact_census (q : ℕ) :
    q.totient = ((Finset.range q).filter (fun a => a.Coprime q)).card := by
  rw [Nat.totient_eq_card_coprime]
  simp only [Nat.coprime_comm]

#print axioms logOdd_enclosure
#print axioms dyadic_log_enclosure
#print axioms totient_coarse_caps
#print axioms totient_exact_census

end Dashi.GRHEPIntervalAcquisitionExact
