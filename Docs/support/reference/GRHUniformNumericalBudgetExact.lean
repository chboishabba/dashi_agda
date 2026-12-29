import GRHAllCharacterSharpBudgetExact
import Mathlib.Analysis.Real.Pi.Bounds

/-! Conservative explicit public progression bound, not the sharp EP theorem.
The radix-two specialization is one admissible chart of the arbitrary-radix
proof. The more precise conductor-indexed budget remains available.
Original zero-count, Schoenfeld, and Mathlib attribution retained.
All analytic hypotheses and cross-workspace admission remain explicit. -/
noncomputable section
namespace Dashi.GRHUniformNumericalBudgetExact
open Dashi.GRHSharpCutoffExact Dashi.GRHAllCharacterSharpBudgetExact
open Dashi.GRHDirichletWeightedPrimeExact Zeta23 Zeta23.ThmE
open scoped BigOperators ArithmeticFunction

def logScale (q x : ℕ) : ℝ := 1+Real.log q+Real.log x
def uniformError (q x : ℕ) : ℝ := 100000*Real.sqrt x*(logScale q x)^2

theorem log_two_bounds : (1/2:ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ 1 := by
  have H := Real.log_le_sub_one_of_pos (show (0:ℝ)<(2:ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at H
  norm_num at H
  exact ⟨by linarith, by simpa using Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)⟩

theorem logScale_ge_one {q x : ℕ} (hq : 1 ≤ q) (hx : 1 ≤ x) :
    1 ≤ logScale q x := by
  unfold logScale
  linarith [Real.log_nonneg (by exact_mod_cast hq : (1:ℝ) ≤ q),
    Real.log_nonneg (by exact_mod_cast hx : (1:ℝ) ≤ x)]

theorem chosenPrimitiveBudget_uniform {A₀ : ℝ} (hA : 0 ≤ A₀) (hcap : A₀ ≤ 100)
    {d q x : ℕ} (hd : 1 ≤ d) (hdq : d ≤ q) (hx : 2 ≤ x) :
    chosenPrimitiveBudget A₀ 2 d x ≤ 87000*Real.sqrt x*(logScale q x)^2 := by
  let s := Real.sqrt (x:ℝ)
  let L := logScale q x
  let J := spectralDepth 2 x
  let h := smoothingWidth x
  let P := (2:ℝ)^J
  let D := gammaLogConstant d
  let U := Real.log (5*(d:ℝ))+(J:ℝ)*Real.log 2
  let V := Real.log s
  have hq : 1 ≤ q := hd.trans hdq
  have hxR : (2:ℝ) ≤ x := by exact_mod_cast hx
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s^2 = (x:ℝ) := Real.sq_sqrt (by positivity)
  have hs : 1 ≤ s := by
    by_contra! H
    nlinarith [mul_nonneg hs0 (show 0 ≤ 1-s by linarith)]
  have hspos : 0 < s := by linarith
  have hL : 1 ≤ L := logScale_ge_one hq (by omega)
  have hL0 : 0 ≤ L := by linarith
  have hL2 : L ≤ L^2 := by nlinarith [mul_nonneg hL0 (sub_nonneg.mpr hL)]
  have hdR : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
  have hqR : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have hlogd : 0 ≤ Real.log (d:ℝ) := Real.log_nonneg (by exact_mod_cast hd)
  have hlogq : 0 ≤ Real.log (q:ℝ) := Real.log_nonneg (by exact_mod_cast hq)
  have hlogx : 0 ≤ Real.log (x:ℝ) := Real.log_nonneg (by linarith)
  have hdlog : Real.log (d:ℝ) ≤ Real.log (q:ℝ) :=
    Real.log_le_log hdR (by exact_mod_cast hdq)
  obtain ⟨hc0,hc1⟩ := log_two_bounds
  have hV0 : 0 ≤ V := Real.log_nonneg hs
  have hV : V ≤ L := by
    dsimp [V,s,L,logScale]
    rw [Real.log_sqrt (by positivity : (0:ℝ) ≤ x)]
    linarith
  obtain ⟨hh0,hh1,hh2⟩ := smoothingWidth_spec hx
  obtain ⟨hp0,hp1⟩ := spectralDepth_spec (x := x) (by norm_num : 2 ≤ (2:ℕ))
  have hhR : (h:ℝ) ≤ x := by exact_mod_cast hh1
  have hhs : (h:ℝ) ≤ 2*s := by
    change (smoothingWidth x:ℝ) ≤ 2*s
    exact hh2.trans (by linarith)
  have hPlo : s ≤ P := by
    have H : (h:ℝ) ≤ P := by dsimp [h,P,J]; exact_mod_cast hp0.le
    exact hh0.trans H
  have hPhi : P ≤ 2*(x:ℝ) := by
    have H : P ≤ 2*(h:ℝ) := by dsimp [P,J,h]; exact_mod_cast hp1
    linarith
  have hPpos : 0 < P := by linarith
  have hJlog : (J:ℝ)*Real.log 2 ≤ L := by
    have H := Real.log_le_log hPpos hPhi
    dsimp [P] at H
    rw [Real.log_pow,Real.log_mul (by norm_num : (2:ℝ) ≠ 0)
      (by positivity : (x:ℝ) ≠ 0)] at H
    dsimp [L,logScale]
    linarith
  have hJ : (J:ℝ) ≤ 2*L := by
    nlinarith [mul_le_mul_of_nonneg_left hc0 (Nat.cast_nonneg J)]
  have h4 : Real.log (4*(d:ℝ)) ≤ 3*L := by
    rw [Real.log_mul (by norm_num) hdR.ne']
    have H := Real.log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num)
    dsimp [L,logScale]
    linarith
  have hU0 : 0 ≤ U := by
    dsimp [U]
    exact add_nonneg (Real.log_nonneg (by nlinarith [show (1:ℝ)≤d by exact_mod_cast hd]))
      (mul_nonneg (Nat.cast_nonneg _) (by linarith))
  have hU : U ≤ 5*L := by
    dsimp [U]
    rw [Real.log_mul (by norm_num) hdR.ne']
    have H := Real.log_le_sub_one_of_pos (show (0:ℝ)<5 by norm_num)
    -- J log 2 <= log 2 + log x, not an extra copy of log d.
    have HJ := Real.log_le_log hPpos hPhi
    dsimp [P] at HJ
    rw [Real.log_pow,Real.log_mul (by norm_num : (2:ℝ)≠0)
      (by positivity : (x:ℝ)≠0)] at HJ
    dsimp [L,logScale]
    linarith
  have htail : radixRemainder 2 (Real.log (5*(d:ℝ))) (Real.log 2) J ≤ 12*L/s := by
    unfold radixRemainder
    norm_num
    change (2*(Real.log (5*(d:ℝ))+(J:ℝ)*Real.log 2)+2*Real.log 2)/P ≤ _
    calc
      _ ≤ (12*L)/P := (div_le_div_iff_of_pos_right hPpos).2 (by dsimp [U] at hU; linarith)
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hspos hPlo
  have hz0 : 0 ≤ radixTotalBudget 2 d J (3*s) (5*s) (30*(x:ℝ)) := by
    have hr : 0 ≤ radixRemainder 2 (Real.log (5*(d:ℝ))) (Real.log 2) J := by
      unfold radixRemainder
      have H : 0 ≤ Real.log (5*(d:ℝ)) := Real.log_nonneg (by nlinarith [show (1:ℝ)≤d by exact_mod_cast hd])
      positivity
    have h4' : 0 ≤ Real.log (4*(d:ℝ)) := Real.log_nonneg (by nlinarith [show (1:ℝ)≤d by exact_mod_cast hd])
    unfold radixTotalBudget
    norm_num
    change 0 ≤ 3*(3*s)*Real.log (4*(d:ℝ))+2*(5*s)*(J:ℝ)*U+
      2*(30*(x:ℝ))*radixRemainder 2 (Real.log (5*(d:ℝ))) (Real.log 2) J
    positivity
  have hz : radixTotalBudget 2 d J (3*s) (5*s) (30*(x:ℝ)) ≤ 850*s*L^2 := by
    unfold radixTotalBudget
    norm_num
    change 3*(3*s)*Real.log (4*(d:ℝ))+2*(5*s)*(J:ℝ)*U+
      2*(30*(x:ℝ))*radixRemainder 2 (Real.log (5*(d:ℝ))) (Real.log 2) J ≤ _
    have hcentral := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 3*(3*s) by positivity)
    have hmid : (J:ℝ)*U ≤ (2*L)*(5*L) :=
      mul_le_mul hJ hU hU0 (by positivity)
    have hm := mul_le_mul_of_nonneg_left hmid (show 0 ≤ 2*(5*s) by positivity)
    have ht := mul_le_mul_of_nonneg_left htail (show 0 ≤ 2*(30*(x:ℝ)) by positivity)
    have ht' : 2*(30*(x:ℝ))*(12*L/s) = 720*s*L := by
      rw [← hs2]; field_simp [hspos.ne']; ring
    rw [ht'] at ht
    nlinarith [mul_le_mul_of_nonneg_left hL2 hs0]
  have hD0 : 0 ≤ D := gammaLogConstant_nonneg hd
  have hD : D ≤ 35*L := by
    have hp1 := Real.pi_gt_three
    have hp2 := Real.pi_lt_four
    have hl0 : 0 ≤ Real.log (2*Real.pi) := Real.log_nonneg (by linarith)
    have hl1 := Real.log_le_sub_one_of_pos (show 0 < 2*Real.pi by positivity)
    dsimp [D,gammaLogConstant,L,logScale]
    rw [abs_of_nonneg hl0]
    linarith
  have hg : 2*gammaHalfBudget D (3*s) (5*s) (30*(x:ℝ)) s ≤ 1500*s*L^2 := by
    have hp : 0 < Real.pi := Real.pi_pos
    have hp1 : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
    have hDV : D*V ≤ (35*L)*L := mul_le_mul hD hV hV0 (by positivity)
    have hVV : V^2 ≤ L^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hV) (add_nonneg hV0 hL0)]
    have hn : 3*D+5*(D*V+V^2/2)+30*(D+V+1) ≤ 1500*L^2 := by
      nlinarith
    have he : 2*gammaHalfBudget D (3*s) (5*s) (30*(x:ℝ)) s =
        s*(3*D+5*(D*V+V^2/2)+30*(D+V+1))/Real.pi := by
      unfold gammaHalfBudget
      change _ = _
      dsimp [V]
      rw [← hs2]
      field_simp [hspos.ne',hp.ne'] <;> ring
    rw [he]
    calc
      _ ≤ (1500*s*L^2)/Real.pi := (div_le_div_iff_of_pos_right hp).2 (by
        nlinarith [mul_le_mul_of_nonneg_left hn hs0])
      _ ≤ _ := div_le_self (by positivity) hp1
  have hb : (h:ℝ)*Real.log (x+h:ℕ) ≤ 2*s*L := by
    have hsum : ((x+h:ℕ):ℝ) ≤ 2*(x:ℝ) := by push_cast; linarith
    have hslog := Real.log_le_log (show 0 < ((x+h:ℕ):ℝ) by positivity) hsum
    rw [Real.log_mul (by norm_num : (2:ℝ)≠0) (by positivity : (x:ℝ)≠0)] at hslog
    have H : Real.log ((x+h:ℕ):ℝ) ≤ L := by dsimp [L,logScale]; linarith
    exact mul_le_mul hhs H (Real.log_nonneg (by exact_mod_cast (show 1 ≤ x+h by omega))) (by positivity)
  have hZ := mul_le_mul hcap hz hz0 (by norm_num : (0:ℝ) ≤ 100)
  unfold chosenPrimitiveBudget primitiveSharpBudget
  change (h:ℝ)*Real.log (x+h:ℕ)+A₀*radixTotalBudget 2 d J (3*s) (5*s) (30*(x:ℝ))+
    2*gammaHalfBudget D (3*s) (5*s) (30*(x:ℝ)) s ≤ _
  nlinarith [mul_le_mul_of_nonneg_left hL2 hs0]

theorem principalBudget_uniform {q x : ℕ} (hq : 1 ≤ q) (hx : 2 ≤ x) :
    principalBudget x ≤ 87000*Real.sqrt x*(logScale q x)^2 := by
  let s := Real.sqrt (x:ℝ)
  let L := logScale q x
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s^2 = (x:ℝ) := Real.sq_sqrt (by positivity)
  have hL : 1 ≤ L := logScale_ge_one hq (by omega)
  have hL2 : 1 ≤ L^2 := by nlinarith
  have hl : 0 ≤ Real.log (x:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ x by omega))
  have hlq : 0 ≤ Real.log (q:ℝ) := Real.log_nonneg (by exact_mod_cast hq)
  have hlog : Real.log (x:ℝ) ≤ L := by dsimp [L,logScale]; linarith
  unfold principalBudget
  split_ifs with H
  · have hsq : (Real.log (x:ℝ))^2 ≤ L^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hlog) (show 0 ≤ L+Real.log (x:ℝ) by linarith)]
    have hpi : 1 ≤ 8*Real.pi := by linarith [Real.pi_gt_three]
    have h := mul_le_mul_of_nonneg_left hsq hs0
    change (1/(8*Real.pi))*(s*(Real.log (x:ℝ))^2) ≤ 87000*s*L^2
    calc
      _ = (s*(Real.log (x:ℝ))^2)/(8*Real.pi) := by ring
      _ ≤ s*(Real.log (x:ℝ))^2 := div_le_self (by positivity) hpi
      _ ≤ _ := by nlinarith
  · have hxR : (x:ℝ) ≤ 73 := by exact_mod_cast (show x ≤ 73 by omega)
    have hs9 : s ≤ 9 := by nlinarith
    have h4 := Real.log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num)
    change (Real.log 4+5)*(x:ℝ) ≤ 87000*s*L^2
    have H1 : (Real.log 4+5)*(x:ℝ) ≤ 8*(x:ℝ) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have H2 : (x:ℝ) ≤ 9*s := by nlinarith [mul_le_mul_of_nonneg_right hs9 hs0]
    nlinarith [mul_le_mul_of_nonneg_left hL2 hs0]

theorem exactMissingBudget_uniform {q x : ℕ} [NeZero q] (hx : 2 ≤ x) :
    exactMissingBudget q x ≤ 2*(logScale q x)^2 := by
  have hq : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hL := logScale_ge_one hq (show 1 ≤ x by omega)
  have hqlog := Real.log_nonneg (by exact_mod_cast hq : (1:ℝ) ≤ q)
  have hxlog := Real.log_nonneg (by exact_mod_cast (show 1 ≤ x by omega) : (1:ℝ) ≤ x)
  have hLq : Real.log (q:ℝ) ≤ logScale q x := by unfold logScale; linarith
  have hLx : Real.log (x:ℝ) ≤ logScale q x := by unfold logScale; linarith
  obtain ⟨hc,_⟩ := log_two_bounds
  have hcard := primeFactors_card_log_two q
  have hcard2 : (q.primeFactors.card:ℝ) ≤ 2*Real.log q := by
    nlinarith [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg q.primeFactors.card)]
  unfold exactMissingBudget
  rw [← missing_mass_exact (q := q) (x := x) (show 1 ≤ x by omega)]
  calc
    _ ≤ (q.primeFactors.card:ℝ)*Real.log x := missing_mass_le_card_log (by omega)
    _ ≤ (2*Real.log q)*Real.log x := mul_le_mul_of_nonneg_right hcard2 hxlog
    _ ≤ _ := by nlinarith [mul_le_mul hLq hLx hxlog (by linarith : 0 ≤ logScale q x)]

theorem allCharacterBudget_uniform {q x : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {A₀ : ℝ} (hA : 1 ≤ A₀) (hcap : A₀ ≤ 100)
    (hx : 2 ≤ x) : allCharacterBudget A₀ 2 x χ ≤ uniformError q x := by
  have hq : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hd : 1 ≤ χ.conductor := Nat.pos_of_ne_zero (χ.conductor_ne_zero (NeZero.ne q))
  have hdq : χ.conductor ≤ q := Nat.le_of_dvd hq χ.conductor_dvd_level
  have he : (if χ.conductor = 1 then principalBudget x
      else chosenPrimitiveBudget A₀ 2 χ.conductor x) ≤
      87000*Real.sqrt x*(logScale q x)^2 := by
    split_ifs
    · exact principalBudget_uniform hq hx
    · exact chosenPrimitiveBudget_uniform (by linarith) hcap hd hdq hx
  have hm := exactMissingBudget_uniform (q := q) hx
  have hs : 1 ≤ Real.sqrt (x:ℝ) := by
    have h := Real.sq_sqrt (show (0:ℝ) ≤ x by positivity)
    have h0 := Real.sqrt_nonneg (x:ℝ)
    have hxR : (2:ℝ) ≤ x := by exact_mod_cast hx
    by_contra! H
    nlinarith [mul_nonneg h0 (show 0 ≤ 1-Real.sqrt (x:ℝ) by linarith)]
  unfold allCharacterBudget uniformError
  nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg (logScale q x))]

theorem uniform_progression_estimate (hs : PrincipalSource)
    (q : ℕ) [NeZero q] (a : ZMod q) (ha : IsUnit a)
    (hGRH : ∀ (d : ℕ) [NeZero d] (η : DirichletCharacter ℂ d),
      η.IsPrimitive → ∀ ρ, IsNontrivialZeroL η ρ → ρ.re = 1/2)
    (x : ℕ) (hx : 2 ≤ x) :
    |psi a x-(x:ℝ)/(q.totient:ℝ)| ≤ uniformError q x := by
  classical
  obtain ⟨A₀,hA,hcap,hchar⟩ := all_character_sharp_estimate_bounded hs
  have h := character_error_assembly a ha x (fun _ => uniformError q x)
    (fun χ => (hchar q χ hGRH 2 x (by norm_num) hx).trans
      (allCharacterBudget_uniform χ hA hcap hx))
  have hc : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  have hp : (q.totient:ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))).ne'
  simpa [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hc,hp] using h

theorem uniform_public_count (hs : PrincipalSource)
    (q a x : ℕ) [NeZero q] (ha : IsUnit (a:ZMod q))
    (hGRH : ∀ (d : ℕ) [NeZero d] (η : DirichletCharacter ℂ d),
      η.IsPrimitive → ∀ ρ, IsNontrivialZeroL η ρ → ρ.re = 1/2)
    (hx : 2 ≤ x)
    (hm : uniformError q x + Real.sqrt (x:ℝ)*Real.log x < (x:ℝ)/(q.totient:ℝ)) :
    0 < publicCount q a x :=
  publicCount_pos_of_margin q a x (by omega) _
    (uniform_progression_estimate hs q (a:ZMod q) ha hGRH x hx) hm


-- Integer-only sufficient certificate. No evaluation of a transcendental
-- function, enumeration of characters or factorization of q is needed
-- to check the stronger certificate using q in place of totient(q).
def integerMargin (r k : ℕ) : ℕ :=
  100000*(1+r+2*k)^2+2*k

theorem integer_margin_suffices (hs : PrincipalSource)
    (q a r k : ℕ) [NeZero q] (ha : IsUnit (a:ZMod q))
    (hGRH : ∀ (d : ℕ) [NeZero d] (η : DirichletCharacter ℂ d),
      η.IsPrimitive → ∀ ρ, IsNontrivialZeroL η ρ → ρ.re = 1/2)
    (hk : 1 ≤ k) (hq : q ≤ 2^r)
    (hm : q*integerMargin r k < 2^k) :
    0 < publicCount q a ((2^k)^2) := by
  let S : ℕ := 2^k
  let x := S^2
  have hS : 2 ≤ S := by
    dsimp [S]
    simpa using Nat.pow_le_pow_right (by norm_num : 0 < (2:ℕ)) hk
  have hx : 2 ≤ x := by dsimp [x]; nlinarith
  have hSR : (0:ℝ) < S := by exact_mod_cast (show 0<S by omega)
  have hxR : (x:ℝ) = (S:ℝ)^2 := by simp [x]
  have hsqrt : Real.sqrt (x:ℝ) = (S:ℝ) := by rw [hxR,Real.sqrt_sq (by positivity)]
  have hq0 : (0:ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  obtain ⟨_,hc⟩ := log_two_bounds
  have hlogq : Real.log (q:ℝ) ≤ (r:ℝ) := by
    have h : (q:ℝ) ≤ (2:ℝ)^r := by exact_mod_cast hq
    have H := Real.log_le_log hq0 h
    rw [Real.log_pow] at H
    exact H.trans (by nlinarith [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg r)])
  have hlogx : Real.log (x:ℝ) ≤ 2*(k:ℝ) := by
    rw [hxR,Real.log_pow]
    have he : Real.log (S:ℝ) = (k:ℝ)*Real.log 2 := by
      simp [S,Real.log_pow]
    rw [he]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg k)]
  have hL : logScale q x ≤ (1:ℝ)+r+2*k := by
    unfold logScale
    linarith
  have hL0 : 0 ≤ logScale q x := by
    have h := logScale_ge_one (Nat.pos_of_ne_zero (NeZero.ne q)) (show 1 ≤ x by omega)
    linarith
  have hLsq : (logScale q x)^2 ≤ ((1:ℝ)+r+2*k)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hL)
      (show 0 ≤ logScale q x+((1:ℝ)+r+2*k) by positivity)]
  have hbound : uniformError q x+Real.sqrt (x:ℝ)*Real.log x ≤
      (S:ℝ)*(integerMargin r k:ℝ) := by
    unfold uniformError integerMargin
    rw [hsqrt]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hLsq hSR.le,
      mul_le_mul_of_nonneg_left hlogx hSR.le]
  have hφ : 0 < (q.totient:ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hprod : q.totient*integerMargin r k < S :=
    (Nat.mul_le_mul_right _ (Nat.totient_le q)).trans_lt hm
  have hprodR : (q.totient:ℝ)*(integerMargin r k:ℝ) < (S:ℝ) := by exact_mod_cast hprod
  have hstrict : (S:ℝ)*(integerMargin r k:ℝ) < (x:ℝ)/(q.totient:ℝ) := by
    apply (lt_div_iff₀ hφ).2
    rw [hxR]
    nlinarith [mul_lt_mul_of_pos_left hprodR hSR]
  exact uniform_public_count hs q a x ha hGRH hx (hbound.trans_lt hstrict)

-- Explicit cutoff schedule with polynomial-in-q size, not bit-polynomial
-- prime search. The integer test uses q itself rather than a totient oracle.
def uniformCutoffDepth (r : ℕ) : ℕ :=
  r+40+2*(Nat.log 2 (r+1)+1)

theorem uniformCutoffDepth_certificate (q r : ℕ) (hq : q ≤ 2^r) :
    q*integerMargin r (uniformCutoffDepth r) < 2^(uniformCutoffDepth r) := by
  let m := r+1
  let ell := Nat.log 2 m+1
  let k := uniformCutoffDepth r
  have hm : 0 < m := by dsimp [m]; omega
  have hell : ell ≤ r+1 := by
    have h := Nat.log_lt_self 2 hm.ne'
    dsimp [ell,m] at *
    omega
  have hk : k ≤ 3*r+42 := by dsimp [k,uniformCutoffDepth,ell,m] at *; omega
  have hL : 1+r+2*k ≤ 85*m := by dsimp [m] at *; omega
  have hlin : 2*k ≤ 84*m^2 := by dsimp [m] at *; nlinarith
  have hbudget : integerMargin r k ≤ 722500084*m^2 := by
    unfold integerMargin
    have hsq : (1+r+2*k)^2 ≤ (85*m)^2 := Nat.pow_le_pow_left hL 2
    nlinarith
  have hp : m < 2^ell := Nat.lt_pow_succ_log_self (by norm_num) _
  have hsq : m^2 ≤ (2^ell)^2 := Nat.pow_le_pow_left hp.le 2
  have H : 722500084*m^2 < (2^40:ℕ)*(2^ell)^2 := by
    calc
      _ < (2^40:ℕ)*m^2 := Nat.mul_lt_mul_of_pos_right (by norm_num) (pow_pos hm _)
      _ ≤ _ := Nat.mul_le_mul_left _ hsq
  have he : (2:ℕ)^k = (2:ℕ)^r*((2:ℕ)^40*((2:ℕ)^ell)^2) := by
    change (2:ℕ)^(r+40+2*ell) = _
    rw [pow_add,pow_add,mul_comm 2 ell,pow_mul]
    ring
  change q*integerMargin r k < 2^k
  rw [he]
  exact (Nat.mul_le_mul hq hbudget).trans_lt
    (Nat.mul_lt_mul_of_pos_left H (pow_pos (by norm_num) _))

theorem explicit_uniform_public_count (hs : PrincipalSource)
    (q a : ℕ) [NeZero q] (ha : IsUnit (a:ZMod q))
    (hGRH : ∀ (d : ℕ) [NeZero d] (η : DirichletCharacter ℂ d),
      η.IsPrimitive → ∀ ρ, IsNontrivialZeroL η ρ → ρ.re = 1/2) :
    let r := Nat.log 2 q+1
    let k := uniformCutoffDepth r
    0 < publicCount q a ((2^k)^2) := by
  dsimp
  let r := Nat.log 2 q+1
  have hq : q ≤ 2^r := (Nat.lt_pow_succ_log_self (by norm_num) q).le
  exact integer_margin_suffices hs q a r (uniformCutoffDepth r) ha hGRH
    (by unfold uniformCutoffDepth; omega) hq (uniformCutoffDepth_certificate q r hq)

end Dashi.GRHUniformNumericalBudgetExact
