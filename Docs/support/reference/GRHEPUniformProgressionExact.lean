import GRHEPPerronMangoldtExact
import GRHAllCharacterSharpBudgetExact
import GRHEPProgressionReceiverExact
import Mathlib.NumberTheory.AbelSummation

/-! Original EP Theorem 3 integer progression, stronger raw contour route.
Original Ernvall-Hytönen–Palojärvi, Mathlib, PNT+, zeta23, Schoenfeld
attribution retained. No independent primitive estimate assumption.
PrincipalSource is the existing conditional RH donor statement; the
mixed-version Schoenfeld module remains isolated. Source-written,
not kernel accepted. -/
noncomputable section
namespace Dashi.GRHEPUniformProgressionExact
open Complex Zeta23 Zeta23.ThmE
open Dashi.GRHEPPerronMangoldtExact Dashi.GRHDirichletWeightedPrimeExact
open Dashi.GRHAllCharacterSharpBudgetExact
open Dashi.GRHEPProgressionReceiverExact
open scoped BigOperators ArithmeticFunction
set_option maxHeartbeats 4000000

private theorem exp_nat_one (n : ℕ) :
    Real.exp (n:ℝ)=(Real.exp 1)^n := by
  rw [← Real.exp_nat_mul]
  simp

-- Mathlib already identifies the actual Chebyshev function with
-- log lcmUpto. Closed natural LCM equality is checked by decide,
-- not by a floating point logarithm or native_decide.
private theorem checkpoint {n k : ℕ} (hk : Nat.lcmUpto n=k)
    (hkpos : 0<k) (hU : (k:ℝ)≤(2.7:ℝ)^(n+10))
    (hD : 10≤n → (2.72:ℝ)^(n-10)≤(k:ℝ)) :
    (n:ℝ)-10≤Chebyshev.psi n ∧ Chebyshev.psi n≤(n:ℝ)+10 := by
  rw [Chebyshev.psi_eq_log_lcmUpto,hk]
  have hkR : 0<(k:ℝ) := by exact_mod_cast hkpos
  constructor
  · by_cases hn : 10≤n
    · have H := (pow_le_pow_left₀ (Real.exp_pos 1).le ep3_exp_one_bounds.2 (n-10)).trans (hD hn)
      rw [← exp_nat_one] at H
      have he : ((n-10:ℕ):ℝ)=(n:ℝ)-10 := by exact_mod_cast Nat.cast_sub hn
      rw [he] at H
      exact (Real.le_log_iff_exp_le hkR).2 H
    · have hnr : (n:ℝ)≤10 := by exact_mod_cast (show n≤10 by omega)
      have hlog := Real.log_nonneg (show 1≤(k:ℝ) by exact_mod_cast (show 1≤k by omega))
      linarith
  · have H := hU.trans (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2.7) ep3_exp_one_bounds.1 (n+10))
    rw [← exp_nat_one,Nat.cast_add] at H
    exact (Real.log_le_iff_le_exp hkR).2 H

private theorem checkpoint0 : (0:ℝ)-10≤Chebyshev.psi 0 ∧ Chebyshev.psi 0≤(0:ℝ)+10 := by
  exact checkpoint (n:=0) (k:=1) (by decide) (by decide) (by norm_num) (by intro h; norm_num at h ⊢)

private theorem checkpoint8 : (8:ℝ)-10≤Chebyshev.psi 8 ∧ Chebyshev.psi 8≤(8:ℝ)+10 := by
  exact checkpoint (n:=8) (k:=840) (by decide) (by decide) (by norm_num) (by intro h; norm_num at h ⊢)

private theorem checkpoint16 : (16:ℝ)-10≤Chebyshev.psi 16 ∧ Chebyshev.psi 16≤(16:ℝ)+10 := by
  exact checkpoint (n:=16) (k:=720720) (by decide) (by decide) (by norm_num) (by intro h; norm_num at h ⊢)

private theorem checkpoint24 : (24:ℝ)-10≤Chebyshev.psi 24 ∧ Chebyshev.psi 24≤(24:ℝ)+10 := by
  exact checkpoint (n:=24) (k:=5354228880) (by decide) (by decide) (by norm_num) (by intro h; norm_num at h ⊢)

private theorem checkpoint32 : (32:ℝ)-10≤Chebyshev.psi 32 ∧ Chebyshev.psi 32≤(32:ℝ)+10 := by
  exact checkpoint (n:=32) (k:=144403552893600) (by decide) (by decide) (by norm_num) (by intro h; norm_num at h ⊢)

private theorem checkpoint40 : (40:ℝ)-10≤Chebyshev.psi 40 ∧ Chebyshev.psi 40≤(40:ℝ)+10 := by
  exact checkpoint (n:=40) (k:=5342931457063200) (by decide) (by decide) (by norm_num) (by intro h; norm_num at h ⊢)

private theorem checkpoint48 : (48:ℝ)-10≤Chebyshev.psi 48 ∧ Chebyshev.psi 48≤(48:ℝ)+10 := by
  exact checkpoint (n:=48) (k:=442720643463713815200) (by decide) (by decide) (by norm_num) (by intro h; norm_num at h ⊢)

private theorem checkpoint56 : (56:ℝ)-10≤Chebyshev.psi 56 ∧ Chebyshev.psi 56≤(56:ℝ)+10 := by
  exact checkpoint (n:=56) (k:=164249358725037825439200) (by decide) (by decide) (by norm_num) (by intro h; norm_num at h ⊢)

private theorem checkpoint64 : (64:ℝ)-10≤Chebyshev.psi 64 ∧ Chebyshev.psi 64≤(64:ℝ)+10 := by
  exact checkpoint (n:=64) (k:=1182266884102822267511361600) (by decide) (by decide) (by norm_num) (by intro h; norm_num at h ⊢)

private theorem checkpoint72 : (72:ℝ)-10≤Chebyshev.psi 72 ∧ Chebyshev.psi 72≤(72:ℝ)+10 := by
  exact checkpoint (n:=72) (k:=5624043567677125526551547131200) (by decide) (by decide) (by norm_num) (by intro h; norm_num at h ⊢)

private theorem checkpoint73 : (73:ℝ)-10≤Chebyshev.psi 73 ∧ Chebyshev.psi 73≤(73:ℝ)+10 := by
  exact checkpoint (n:=73) (k:=410555180440430163438262940577600) (by decide) (by decide) (by norm_num) (by intro h; norm_num at h ⊢)

theorem principal_small_integer {x : ℕ} (hx : x<74) :
    |Chebyshev.psi (x:ℝ)-(x:ℝ)|≤20 := by
  rw [abs_le]
  have hcases : (0≤x ∧ x≤8) ∨ (8≤x ∧ x≤16) ∨ (16≤x ∧ x≤24) ∨ (24≤x ∧ x≤32) ∨ (32≤x ∧ x≤40) ∨ (40≤x ∧ x≤48) ∨ (48≤x ∧ x≤56) ∨ (56≤x ∧ x≤64) ∨ (64≤x ∧ x≤72) ∨ (72≤x ∧ x≤73) := by omega
  rcases hcases with ⟨hlo,hhi⟩ | ⟨hlo,hhi⟩ | ⟨hlo,hhi⟩ | ⟨hlo,hhi⟩ | ⟨hlo,hhi⟩ | ⟨hlo,hhi⟩ | ⟨hlo,hhi⟩ | ⟨hlo,hhi⟩ | ⟨hlo,hhi⟩ | ⟨hlo,hhi⟩
  · have hl : (0:ℝ)≤x := by exact_mod_cast hlo
    have hh : (x:ℝ)≤8 := by exact_mod_cast hhi
    have A := Chebyshev.psi_mono hl
    have B := Chebyshev.psi_mono hh
    constructor <;> linarith [checkpoint0.1,checkpoint8.2]
  · have hl : (8:ℝ)≤x := by exact_mod_cast hlo
    have hh : (x:ℝ)≤16 := by exact_mod_cast hhi
    have A := Chebyshev.psi_mono hl
    have B := Chebyshev.psi_mono hh
    constructor <;> linarith [checkpoint8.1,checkpoint16.2]
  · have hl : (16:ℝ)≤x := by exact_mod_cast hlo
    have hh : (x:ℝ)≤24 := by exact_mod_cast hhi
    have A := Chebyshev.psi_mono hl
    have B := Chebyshev.psi_mono hh
    constructor <;> linarith [checkpoint16.1,checkpoint24.2]
  · have hl : (24:ℝ)≤x := by exact_mod_cast hlo
    have hh : (x:ℝ)≤32 := by exact_mod_cast hhi
    have A := Chebyshev.psi_mono hl
    have B := Chebyshev.psi_mono hh
    constructor <;> linarith [checkpoint24.1,checkpoint32.2]
  · have hl : (32:ℝ)≤x := by exact_mod_cast hlo
    have hh : (x:ℝ)≤40 := by exact_mod_cast hhi
    have A := Chebyshev.psi_mono hl
    have B := Chebyshev.psi_mono hh
    constructor <;> linarith [checkpoint32.1,checkpoint40.2]
  · have hl : (40:ℝ)≤x := by exact_mod_cast hlo
    have hh : (x:ℝ)≤48 := by exact_mod_cast hhi
    have A := Chebyshev.psi_mono hl
    have B := Chebyshev.psi_mono hh
    constructor <;> linarith [checkpoint40.1,checkpoint48.2]
  · have hl : (48:ℝ)≤x := by exact_mod_cast hlo
    have hh : (x:ℝ)≤56 := by exact_mod_cast hhi
    have A := Chebyshev.psi_mono hl
    have B := Chebyshev.psi_mono hh
    constructor <;> linarith [checkpoint48.1,checkpoint56.2]
  · have hl : (56:ℝ)≤x := by exact_mod_cast hlo
    have hh : (x:ℝ)≤64 := by exact_mod_cast hhi
    have A := Chebyshev.psi_mono hl
    have B := Chebyshev.psi_mono hh
    constructor <;> linarith [checkpoint56.1,checkpoint64.2]
  · have hl : (64:ℝ)≤x := by exact_mod_cast hlo
    have hh : (x:ℝ)≤72 := by exact_mod_cast hhi
    have A := Chebyshev.psi_mono hl
    have B := Chebyshev.psi_mono hh
    constructor <;> linarith [checkpoint64.1,checkpoint72.2]
  · have hl : (72:ℝ)≤x := by exact_mod_cast hlo
    have hh : (x:ℝ)≤73 := by exact_mod_cast hhi
    have A := Chebyshev.psi_mono hl
    have B := Chebyshev.psi_mono hh
    constructor <;> linarith [checkpoint72.1,checkpoint73.2]

theorem actual_principal_with_additive (hs : PrincipalSource) (x : ℕ) :
    |Chebyshev.psi (x:ℝ)-(x:ℝ)|≤
      Real.sqrt x*(Real.log x)^2/(8*Real.pi)+20 := by
  by_cases hx : 74≤x
  · have hr : (74:ℝ)≤x := by exact_mod_cast hx
    have h := (hs x (by linarith)).le
    linarith only [h,show (1/(8*Real.pi))*(Real.sqrt x*(Real.log x)^2)=
      Real.sqrt x*(Real.log x)^2/(8*Real.pi) by ring]
  · have H := principal_small_integer (show x<74 by omega)
    have h : 0≤Real.sqrt x*(Real.log x)^2/(8*Real.pi) := by positivity
    linarith

-- Modulus two has only the identity character. Consequently a
-- nonprincipal primitive image has conductor at least three.
private theorem no_primitive_two (η : DirichletCharacter ℂ 2) : ¬ η.IsPrimitive := by
  intro hp
  have hη1 : η=1 := by
    apply MulChar.ext
    intro a
    have ha : a=0 ∨ a=1 := by fin_cases a <;> simp
    rcases ha with rfl | rfl <;> simp
  rw [hη1,DirichletCharacter.isPrimitive_def,DirichletCharacter.conductor_one] at hp
  omega

private theorem primitive_conductor_ge_three {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hn : χ≠1) : 3≤χ.conductor := by
  have h0 := χ.conductor_ne_zero (NeZero.ne q)
  have h1 : χ.conductor≠1 := fun he => hn
    ((DirichletCharacter.eq_one_iff_conductor_eq_one (χ:=χ) (NeZero.ne q)).2 he)
  by_contra! h
  have he : χ.conductor=2 := by omega
  have H : ∀ (d : ℕ), d=2 → ∀ η : DirichletCharacter ℂ d, ¬ η.IsPrimitive := by
    intro d hd
    subst d
    exact no_primitive_two
  exact H _ he χ.primitiveCharacter χ.primitiveCharacter_isPrimitive

def ep3Common (L Q X : ℝ) : ℝ :=
    X*(L^2/(6*Real.pi)+(0.184*Q+7.778)*L+
      4.039*Q+92.648+(2.033*Q^2+13.447*Q+24.352)/L)+
      (2.015*Q+0.5)*L+(25/6)*Q+86

theorem ep3Common_nonneg {L Q X : ℝ} (hL : 0<L) (hQ : 0≤Q) (hX : 0≤X) :
    0≤ep3Common L Q X := by unfold ep3Common; positivity

-- Positive coefficient monotonicity in log conductor, after the
-- decay reduction. Uniformly pay missing factors using log2.
theorem ep3_raw_level_bound {L D Q X : ℝ}
    (hL : 0<L) (hD : 1≤D) (hDQ : D≤Q) (hX : 1≤X) :
    X*ep3PrimitiveMain L D+1.5*L+(25/6)*D+86+1.443*Q*L≤
      ep3Common L Q X := by
  have hQ : 0≤Q := by linarith
  have hD0 : 0≤D := by linarith
  have hX0 : 0≤X := by linarith
  have hsq : D^2≤Q^2 := pow_le_pow_left₀ hD0 hDQ 2
  have hmain : ep3PrimitiveMain L D≤
      L^2/(6*Real.pi)+(0.184*Q+7.278)*L+4.039*Q+92.648+
        (2.033*Q^2+13.447*Q+24.352)/L := by
    unfold ep3PrimitiveMain
    have h1 := mul_le_mul_of_nonneg_right hDQ hL.le
    have h2 := div_le_div_of_nonneg_right
      (show 2.033*D^2+13.447*D+24.352≤2.033*Q^2+13.447*Q+24.352 by linarith)
      hL.le
    nlinarith only [h1,h2,hDQ]
  have hS : 0≤(2.033*Q^2+13.447*Q+24.352)-
      (2.033*Q^2+13.447*Q+24.352) := by nlinarith [sq_nonneg Q]
  have hdiv := div_le_div_of_nonneg_right (sub_nonneg.mp hS) hL.le
  have hB : ep3PrimitiveMain L D+0.5*L≤
      L^2/(6*Real.pi)+(0.184*Q+7.778)*L+4.039*Q+92.648+
      (2.033*Q^2+13.447*Q+24.352)/L := by linarith
  have hBX := mul_le_mul_of_nonneg_left hB hX0
  have hJ : 1.5*L+1.443*Q*L≤(2.015*Q+0.5)*L+X*(0.5*L) := by
    have hq1 : 1≤Q := hD.trans hDQ
    nlinarith [mul_nonneg (sub_nonneg.mpr hq1) hL.le,
      mul_nonneg (sub_nonneg.mpr hX) hL.le]
  unfold ep3Common
  linarith only [hBX,hJ,hDQ]

theorem missing_round {q x : ℕ} [NeZero q] (hq : 3≤q) (hx : 2≤x)
    (χ : DirichletCharacter ℂ q) :
    ‖primitivePsi χ x-charPsi χ x‖≤1.443*Real.log q*Real.log x := by
  have hQ : 0≤Real.log (q:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤q by omega))
  have hL : 0≤Real.log (x:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤x by omega))
  have hlog : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hrec : 1/Real.log 2≤1.443 := by
    apply (div_le_iff₀ hlog).2
    linarith [ep_round_log_two.1]
  have H := mul_le_mul_of_nonneg_right hrec (mul_nonneg hQ hL)
  apply (primitive_difference_le_scalar χ (show 1≤x by omega)).trans
  convert H using 1 <;> ring

theorem actual_all_character_raw (hs : PrincipalSource)
    {q : ℕ} [NeZero q] (hq : 3≤q) (χ : DirichletCharacter ℂ q)
    (hGRH : ∀ (d : ℕ) [NeZero d] (η : DirichletCharacter ℂ d),
      d ∣ q → η.IsPrimitive → ∀ ρ, IsNontrivialZeroL η ρ → ρ.re=1/2)
    {x : ℕ} (hx : 2≤x) :
    let L := Real.log (x:ℝ)
    let Q := Real.log (q:ℝ)
    let X := Real.sqrt (x:ℝ)
    ‖charPsi χ x-principalTerm χ x‖≤ep3Common L Q X+
      if χ=1 then X*L^2/(8*Real.pi)+20 else 0 := by
  classical
  dsimp
  let L := Real.log (x:ℝ)
  let Q := Real.log (q:ℝ)
  let X := Real.sqrt (x:ℝ)
  have hxR : (2:ℝ)≤x := by exact_mod_cast hx
  have hqR : (3:ℝ)≤q := by exact_mod_cast hq
  have hL : 0<L := Real.log_pos (by linarith)
  have hQ : 1≤Q := by
    have H := Real.log_le_log (by norm_num : (0:ℝ)<3) hqR
    dsimp [Q]; linarith [Real.log_three_gt_d9]
  have hX : 1≤X := by
    have H := Real.sqrt_le_sqrt (show (1:ℝ)≤x by linarith)
    simpa [X] using H
  have hmissing := missing_round hq hx χ
  letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero (NeZero.ne q)⟩
  have he : charPsi χ x-principalTerm χ x =
      (charPsi χ x-primitivePsi χ x)+(primitivePsi χ x-principalTerm χ x) := by ring
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_sub_rev (charPsi χ x) (primitivePsi χ x)]
  by_cases hχ : χ=1
  · have hd := (DirichletCharacter.eq_one_iff_conductor_eq_one (χ:=χ) (NeZero.ne q)).1 hχ
    rw [if_pos hχ,primitivePsi_conductor_one χ x hd,principalTerm,if_pos hχ,
      ← Complex.ofReal_natCast,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    have H := actual_principal_with_additive hs x
    have hC : 1.443*Q*L≤ep3Common L Q X := by
      have hA : 0≤L^2/(6*Real.pi)+(0.184*Q+7.778)*L+
          4.039*Q+92.648+(2.033*Q^2+13.447*Q+24.352)/L := by positivity
      have hB := mul_nonneg (show 0≤X by linarith) hA
      have hD := mul_nonneg (show 0≤Q by linarith) hL.le
      unfold ep3Common
      nlinarith
    linarith
  · rw [if_neg hχ,add_zero,principalTerm,if_neg hχ,sub_zero]
    have hd := primitive_conductor_ge_three χ hχ
    have H := actual_primitive_ep3_raw χ.primitiveCharacter hd χ.primitiveCharacter_isPrimitive
      (hGRH _ _ χ.conductor_dvd_level χ.primitiveCharacter_isPrimitive) hx
    have hD3 : (3:ℝ)≤χ.conductor := by exact_mod_cast hd
    have hD : 1≤Real.log (χ.conductor:ℝ) := by
      have H := Real.log_le_log (by norm_num : (0:ℝ)<3) hD3
      linarith [Real.log_three_gt_d9]
    have hdq : χ.conductor≤q := Nat.le_of_dvd (by omega) χ.conductor_dvd_level
    have hDQ : Real.log (χ.conductor:ℝ)≤Q :=
      Real.log_le_log (by positivity) (by exact_mod_cast hdq)
    have hPrim : primitivePsi χ x=charPsi χ.primitiveCharacter x := rfl
    rw [hPrim]
    have hB := ep3_raw_level_bound hL hD hDQ hX
    linarith

-- Actual finite dual projection. A common nonnegative bound is
-- charged to every character; principal contribution only once.
theorem actual_integer_ep3_uniform (hs : PrincipalSource)
    {q : ℕ} [NeZero q] (hq : 3≤q) (a : ZMod q) (ha : IsUnit a)
    (hGRH : ∀ (d : ℕ) [NeZero d] (η : DirichletCharacter ℂ d),
      d ∣ q → η.IsPrimitive → ∀ ρ, IsNontrivialZeroL η ρ → ρ.re=1/2)
    {x : ℕ} (hx : 2≤x) :
    let L := Real.log (x:ℝ)
    let Q := Real.log (q:ℝ)
    let X := Real.sqrt (x:ℝ)
    |psi a x-(x:ℝ)/(q.totient:ℝ)|≤
      X*((1/(8*Real.pi*(q.totient:ℝ))+1/(6*Real.pi))*L^2+
        (0.184*Q+7.778)*L+4.039*Q+92.648+
        (2.033*Q^2+13.447*Q+24.352)/L)+
      (2.015*Q+0.5)*L+(25/6)*Q+96 := by
  classical
  dsimp
  let L := Real.log (x:ℝ)
  let Q := Real.log (q:ℝ)
  let X := Real.sqrt (x:ℝ)
  let K := ep3Common L Q X
  let P := X*L^2/(8*Real.pi)+20
  have H := character_error_assembly a ha x
    (fun χ => K+if χ=1 then P else 0)
    (fun χ => actual_all_character_raw hs hq χ hGRH hx)
  have hc : Fintype.card (DirichletCharacter ℂ q)=q.totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  have hphi : 2≤q.totient := by
    have hcard := Dashi.GRHEPParityExact.primitive_odd_census hq
    have hpos := Nat.totient_pos.mpr (show 0<q by omega)
    omega
  have hphiR : (2:ℝ)≤q.totient := by exact_mod_cast hphi
  have hp0 : 0<(q.totient:ℝ) := by linarith
  have hsum : (∑ χ : DirichletCharacter ℂ q, K+if χ=1 then P else 0)=
      (q.totient:ℝ)*K+P := by
    simp [Finset.sum_add_distrib,hc,nsmul_eq_mul]
  rw [hsum] at H
  have h20 : 20/(q.totient:ℝ)≤10 := by
    apply (div_le_iff₀ hp0).2
    linarith
  have he : ((q.totient:ℝ)*K+P)/(q.totient:ℝ)=K+X*L^2/(8*Real.pi*(q.totient:ℝ))+20/(q.totient:ℝ) := by
    dsimp [P]; field_simp [hp0.ne',Real.pi_ne_zero] <;> ring
  rw [he] at H
  unfold K ep3Common at H
  nlinarith only [H,h20]


-- Literal real cutoff on the original progression sum. This agrees
-- term-for-term with n<=t, not a real interpolation of psi.
def psiReal {q : ℕ} [NeZero q] (a : ZMod q) (t : ℝ) : ℝ :=
  psi a ⌊t⌋₊

theorem psi_le_total {q : ℕ} [NeZero q] (a : ZMod q) (n : ℕ) :
    0≤psi a n ∧ psi a n≤Chebyshev.psi (n:ℝ) := by
  classical
  constructor
  · unfold psi
    apply Finset.sum_nonneg
    intro k hk
    split_ifs <;> simp [ArithmeticFunction.vonMangoldt_nonneg]
  · unfold psi
    rw [Chebyshev.psi_eq_sum_Icc,Nat.floor_natCast]
    have he : Finset.Icc 0 n=Finset.range (n+1) := by
      ext j
      simp only [Finset.mem_Icc,Finset.mem_range,Nat.zero_le,true_and]
      omega
    rw [he]
    apply Finset.sum_le_sum
    intro k hk
    split_ifs <;> simp [ArithmeticFunction.vonMangoldt_nonneg]

-- The only non-obvious monotone factor in EP3 is sqrt(t)/log(t).
-- Use the logarithmic tangent at the ratio sqrt(v)/sqrt(u).
theorem sqrt_div_log_mono {u v : ℝ} (hu : 8≤u) (huv : u≤v) :
    Real.sqrt u/Real.log u≤Real.sqrt v/Real.log v := by
  have hu0 : 0<u := by linarith
  have hv0 : 0<v := by linarith
  have hU : 0<Real.sqrt u := Real.sqrt_pos.2 hu0
  have hV : 0<Real.sqrt v := Real.sqrt_pos.2 hv0
  have hLu : 2≤Real.log u := by
    have h := Real.log_le_log (by norm_num : (0:ℝ)<8) hu
    have he : Real.log 8=3*Real.log 2 := by
      rw [show (8:ℝ)=2^3 by norm_num,Real.log_pow]
      norm_num
    linarith [ep_round_log_two.1]
  have hLv : 0<Real.log v := Real.log_pos (by linarith)
  let t := Real.sqrt v/Real.sqrt u
  have ht : 1≤t := (le_div_iff₀ hU).2 (by
    simpa using Real.sqrt_le_sqrt huv)
  have ht0 : 0<t := by linarith
  have hlog := Real.log_le_sub_one_of_pos ht0
  have he : Real.log v=Real.log u+2*Real.log t := by
    dsimp [t]
    rw [Real.log_div hV.ne' hU.ne',Real.log_sqrt hv0.le,Real.log_sqrt hu0.le]
    ring
  have hT : Real.log v≤t*Real.log u := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hLu)]
  apply (div_le_div_iff₀ (by linarith : 0<Real.log u) hLv).2
  have H := mul_le_mul_of_nonneg_left hT hU.le
  dsimp [t] at H
  have he' : Real.sqrt u*(Real.sqrt v/Real.sqrt u*Real.log u)=
      Real.sqrt v*Real.log u := by field_simp [hU.ne']
  rw [he'] at H
  exact H

def ep3RealMain (q : ℕ) (t : ℝ) : ℝ :=
  let L := Real.log t
  let Q := Real.log (q:ℝ)
  let X := Real.sqrt t
  X*((1/(8*Real.pi*(q.totient:ℝ))+1/(6*Real.pi))*L^2+
    (0.184*Q+7.778)*L+4.039*Q+92.648+
    (2.033*Q^2+13.447*Q+24.352)/L)+(2.015*Q+0.5)*L

theorem ep3RealMain_mono {q : ℕ} (hq : 3≤q) {u v : ℝ} (hu : 8≤u) (huv : u≤v) :
    ep3RealMain q u≤ep3RealMain q v := by
  let Q := Real.log (q:ℝ)
  let A := 1/(8*Real.pi*(q.totient:ℝ))+1/(6*Real.pi)
  let B := 0.184*Q+7.778
  let C := 4.039*Q+92.648
  let D := 2.033*Q^2+13.447*Q+24.352
  let E := 2.015*Q+0.5
  have hQ : 0≤Q := Real.log_nonneg (by exact_mod_cast (show 1≤q by omega))
  have hA : 0≤A := by dsimp [A]; positivity
  have hB : 0≤B := by dsimp [B]; positivity
  have hC : 0≤C := by dsimp [C]; positivity
  have hD : 0≤D := by dsimp [D]; positivity
  have hE : 0≤E := by dsimp [E]; positivity
  have hLu : 0≤Real.log u := Real.log_nonneg (by linarith)
  have hLv : 0≤Real.log v := Real.log_nonneg (by linarith)
  have hlog := Real.log_le_log (show 0<u by linarith) huv
  have hs := Real.sqrt_le_sqrt huv
  have h1 := mul_le_mul hs (pow_le_pow_left₀ hLu hlog 2) (sq_nonneg _) (Real.sqrt_nonneg _)
  have h2 := mul_le_mul hs hlog hLu (Real.sqrt_nonneg _)
  have h3 := sqrt_div_log_mono hu huv
  have h4 := mul_le_mul_of_nonneg_left h1 hA
  have h5 := mul_le_mul_of_nonneg_left h2 hB
  have h6 := mul_le_mul_of_nonneg_left hs hC
  have h7 := mul_le_mul_of_nonneg_left h3 hD
  have h8 := mul_le_mul_of_nonneg_left hlog hE
  change Real.sqrt u*(A*(Real.log u)^2+B*Real.log u+C+D/Real.log u)+E*Real.log u≤
    Real.sqrt v*(A*(Real.log v)^2+B*Real.log v+C+D/Real.log v)+E*Real.log v
  nlinarith only [h4,h5,h6,h7,h8]

-- Real x need not be integral; the integer main term is displaced
-- by strictly less than 1/phi. Small x uses the same LCM endpoint.
theorem actual_real_ep3_uniform (hs : PrincipalSource)
    {q : ℕ} [NeZero q] (hq : 3≤q) (a : ZMod q) (ha : IsUnit a)
    (hGRH : ∀ (d : ℕ) [NeZero d] (η : DirichletCharacter ℂ d),
      d ∣ q → η.IsPrimitive → ∀ ρ, IsNontrivialZeroL η ρ → ρ.re=1/2)
    {t : ℝ} (ht : 2≤t) :
    |psiReal a t-t/(q.totient:ℝ)|≤ep3RealMain q t+uniformR (Real.log q) := by
  let n := ⌊t⌋₊
  have ht0 : 0≤t := by linarith
  have hn : (n:ℝ)≤t := Nat.floor_le ht0
  have hn1 : t<(n:ℝ)+1 := Nat.lt_floor_add_one t
  have hn2 : 2≤n := by
    by_contra! h
    have hr : (n:ℝ)≤1 := by exact_mod_cast (show n≤1 by omega)
    linarith
  have hphi : 0<(q.totient:ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (show 0<q by omega)
  have hphi1 : 1≤(q.totient:ℝ) := by
    exact_mod_cast (show 1≤q.totient by have H := Nat.totient_pos.mpr (show 0<q by omega); omega)
  have hQ : 0≤Real.log (q:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤q by omega))
  have hR : (25/6:ℝ)*Real.log (q:ℝ)+97≤uniformR (Real.log q) := by
    unfold uniformR
    linarith
  by_cases h8 : 8≤n
  · have h8R : (8:ℝ)≤n := by exact_mod_cast h8
    have H := actual_integer_ep3_uniform hs hq a ha hGRH hn2
    change |psi a n-(n:ℝ)/(q.totient:ℝ)|≤ep3RealMain q n+(25/6)*Real.log (q:ℝ)+96 at H
    have HM := ep3RealMain_mono hq h8R hn
    have hshift : |(n:ℝ)/(q.totient:ℝ)-t/(q.totient:ℝ)|≤1 := by
      rw [← sub_div,abs_div,abs_of_pos hphi,abs_of_nonpos (sub_nonpos.mpr hn)]
      apply (div_le_iff₀ hphi).2
      linarith
    have he : psiReal a t-t/(q.totient:ℝ)=
      (psi a n-(n:ℝ)/(q.totient:ℝ))+((n:ℝ)/(q.totient:ℝ)-t/(q.totient:ℝ)) := by
      unfold psiReal
      change psi a n-t/(q.totient:ℝ)=_
      ring
    rw [he]
    exact (abs_add_le _ _).trans (by linarith)
  · have hnr : (n:ℝ)≤8 := by exact_mod_cast (show n≤8 by omega)
    have ht8 : t≤8 := by
      have h7 : (n:ℝ)≤7 := by exact_mod_cast (show n≤7 by omega)
      linarith
    have H := psi_le_total a n
    have hp := Chebyshev.psi_mono hnr
    have hψ : psi a n≤18 := by linarith [H.2,checkpoint8.2]
    have hdiv : t/(q.totient:ℝ)≤8 := by
      apply (div_le_iff₀ hphi).2
      linarith
    have hsmall : |psiReal a t-t/(q.totient:ℝ)|≤26 := by
      change |psi a n-t/(q.totient:ℝ)|≤26
      rw [abs_le]
      constructor <;> linarith [H.1,show 0≤t/(q.totient:ℝ) by positivity]
    have hmain : 0≤ep3RealMain q t := by
      have hlog := Real.log_pos (show 1<t by linarith)
      unfold ep3RealMain
      positivity
    unfold uniformR
    linarith


-- Original published EP3 budget, but with a uniform remainder.
-- Keep the stronger raw coefficients until after the prime-power
-- transport, so the existing coarse Mathlib bound is sufficient.
def ep3PublishedMain (q : ℕ) (t : ℝ) : ℝ :=
  let L := Real.log t
  let Q := Real.log (q:ℝ)
  let X := Real.sqrt t
  X*((1/(8*Real.pi*(q.totient:ℝ))+1/(6*Real.pi))*L^2+
    (0.184*Q+8.250)*L+5.314*Q+124.318+
    (5.048*Q^2+109.573*Q+725.316)/L)+(2.015*Q+0.5)*L

theorem raw_room_for_powers {q : ℕ} (hq : 3≤q) {t : ℝ} (ht : 2≤t) :
    ep3RealMain q t+16.2*Real.sqrt t≤ep3PublishedMain q t := by
  let Q := Real.log (q:ℝ)
  let L := Real.log t
  have hQ : 0≤Q := Real.log_nonneg (by exact_mod_cast (show 1≤q by omega))
  have hL : 0<L := Real.log_pos (by linarith)
  have hB : (0.184*Q+7.778)*L≤(0.184*Q+8.250)*L :=
    mul_le_mul_of_nonneg_right (by linarith) hL.le
  have hD : (2.033*Q^2+13.447*Q+24.352)/L≤(5.048*Q^2+109.573*Q+725.316)/L :=
    div_le_div_of_nonneg_right (by nlinarith [sq_nonneg Q]) hL.le
  have hC : 4.039*Q+92.648+16.2≤5.314*Q+124.318 := by linarith
  let A := 1/(8*Real.pi*(q.totient:ℝ))+1/(6*Real.pi)
  have H : A*L^2+(0.184*Q+7.778)*L+4.039*Q+92.648+
      (2.033*Q^2+13.447*Q+24.352)/L+16.2≤
      A*L^2+(0.184*Q+8.250)*L+5.314*Q+124.318+
      (5.048*Q^2+109.573*Q+725.316)/L := by linarith
  have HH := mul_le_mul_of_nonneg_left H (Real.sqrt_nonneg t)
  unfold ep3RealMain ep3PublishedMain
  change Real.sqrt t*(A*L^2+(0.184*Q+7.778)*L+4.039*Q+92.648+
    (2.033*Q^2+13.447*Q+24.352)/L)+(2.015*Q+0.5)*L+16.2*Real.sqrt t≤_
  change _≤Real.sqrt t*(A*L^2+(0.184*Q+8.250)*L+5.314*Q+124.318+
    (5.048*Q^2+109.573*Q+725.316)/L)+(2.015*Q+0.5)*L
  linarith only [HH]

theorem actual_real_ep3_published (hs : PrincipalSource)
    {q : ℕ} [NeZero q] (hq : 3≤q) (a : ZMod q) (ha : IsUnit a)
    (hGRH : ∀ (d : ℕ) [NeZero d] (η : DirichletCharacter ℂ d),
      d ∣ q → η.IsPrimitive → ∀ ρ, IsNontrivialZeroL η ρ → ρ.re=1/2)
    {t : ℝ} (ht : 2≤t) :
    |psiReal a t-t/(q.totient:ℝ)|≤ep3PublishedMain q t+uniformR (Real.log q) := by
  have H := actual_real_ep3_uniform hs hq a ha hGRH ht
  have H' := raw_room_for_powers hq ht
  linarith [Real.sqrt_nonneg t]

theorem total_proper_powers_le {t : ℝ} (ht : 2≤t) :
    Chebyshev.psi t-Chebyshev.theta t≤16.2*Real.sqrt t := by
  have h := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi t
  have hroot (n : ℕ) (hn : 2≤n) :
      Chebyshev.psi (t^(1/(n:ℝ)))≤(Real.log 4+4)*Real.sqrt t := by
    grw [Chebyshev.psi_le_const_mul_self (by positivity),Real.sqrt_eq_rpow t]
    gcongr
    norm_cast
  have h4 : Real.log 4≤1.4 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    norm_num
    linarith [ep_round_log_two.2]
  have h2 := hroot 2 (by decide)
  have h3 := hroot 3 (by decide)
  have h5 := hroot 5 (by decide)
  norm_num [one_div] at h2 h3 h5
  nlinarith [h,h2,h3,h5,mul_nonneg (sub_nonneg.mpr h4) (Real.sqrt_nonneg t)]

theorem residual_le_total {q : ℕ} [NeZero q] (a : ZMod q) (n : ℕ) :
    0≤residual a n ∧ residual a n≤Chebyshev.psi (n:ℝ)-Chebyshev.theta (n:ℝ) := by
  classical
  constructor
  · unfold residual
    exact Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  · rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast]
    unfold residual
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk
      have H := Finset.mem_filter.mp hk
      have hpos : 0<k := by
        by_contra! h
        have he : k=0 := by omega
        rw [he] at H
        exact not_isPrimePow_zero H.2.2.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
        ⟨hpos,by have h := Finset.mem_range.mp H.1; omega⟩,H.2.2.1⟩
    · intro k hk hnot
      exact ArithmeticFunction.vonMangoldt_nonneg

def thetaReal {q : ℕ} [NeZero q] (a : ZMod q) (t : ℝ) : ℝ :=
  theta a ⌊t⌋₊

theorem actual_real_theta_ep1_input (hs : PrincipalSource)
    {q : ℕ} [NeZero q] (hq : 3≤q) (a : ZMod q) (ha : IsUnit a)
    (hGRH : ∀ (d : ℕ) [NeZero d] (η : DirichletCharacter ℂ d),
      d ∣ q → η.IsPrimitive → ∀ ρ, IsNontrivialZeroL η ρ → ρ.re=1/2)
    {t : ℝ} (ht : 2≤t) :
    |thetaReal a t-t/(q.totient:ℝ)|≤ep3PublishedMain q t+uniformR (Real.log q) := by
  let n := ⌊t⌋₊
  have h := actual_real_ep3_uniform hs hq a ha hGRH ht
  have hsplit := prime_power_split a n
  have hR := residual_le_total a n
  have hP := total_proper_powers_le ht
  rw [Chebyshev.psi_eq_psi_coe_floor t,Chebyshev.theta_eq_theta_coe_floor t] at hP
  change Chebyshev.psi (n:ℝ)-Chebyshev.theta (n:ℝ)≤_ at hP
  have H : |residual a n|≤16.2*Real.sqrt t := by
    rw [abs_of_nonneg hR.1]
    exact hR.2.trans hP
  have he : thetaReal a t-t/(q.totient:ℝ)=
      (psiReal a t-t/(q.totient:ℝ))-residual a n := by
    unfold thetaReal psiReal
    change theta a n-t/(q.totient:ℝ)=_
    rw [hsplit]
    ring
  rw [he]
  apply (abs_sub _ _).trans
  have HH := raw_room_for_powers hq ht
  linarith

#print axioms actual_real_ep3_published
#print axioms actual_real_theta_ep1_input


open MeasureTheory Filter Set
open scoped Interval

-- Public counting retains the original natural residue predicate
-- and closed floor cutoff. Abel uses the literal selected log sum.
def publicCountReal (q a : ℕ) (t : ℝ) : ℝ :=
  publicCount q a ⌊t⌋₊

private theorem range_eq_Icc_zero (n : ℕ) :
    Finset.range (n+1)=Finset.Icc 0 n := by
  ext k
  simp only [Finset.mem_range,Finset.mem_Icc,Nat.zero_le,true_and]
  omega

theorem actual_public_abel (q a : ℕ) [NeZero q] {t : ℝ} (ht : 2≤t) :
    publicCountReal q a t =
      thetaReal (a:ZMod q) t/Real.log t+
        ∫ u in 2..t, thetaReal (a:ZMod q) u/(u*(Real.log u)^2) := by
  classical
  let c : ℕ → ℝ := fun k => if (a:ZMod q)=(k:ZMod q) ∧ k.Prime then Real.log k else 0
  let f : ℝ → ℝ := fun u => 1/Real.log u
  have hc0 : c 0=0 := by simp [c]
  have hc1 : c 1=0 := by simp [c]
  have hder (u : ℝ) (hu : u∈Set.Icc (2:ℝ) t) :
      HasDerivAt f (-(1/(u*(Real.log u)^2))) u := by
    have h0 : 0<u := by linarith [hu.1]
    have hlog : 0<Real.log u := Real.log_pos (by linarith [hu.1])
    have H := (Real.hasDerivAt_log h0.ne').inv hlog.ne'
    convert H using 1
    · funext z
      simp [f,one_div]
    · field_simp [h0.ne',hlog.ne'] <;> ring
  have hcont : ContinuousOn (fun u : ℝ => -(1/(u*(Real.log u)^2))) (Set.Icc (2:ℝ) t) := by
    apply ContinuousOn.neg
    apply continuousOn_const.div
    · apply continuousOn_id.mul
      apply ContinuousOn.pow
      exact Real.continuousOn_log.mono (fun u hu => by
        have H := hu.1
        simp only [Set.mem_compl_iff,Set.mem_singleton_iff]
        linarith)
    · intro u hu
      have h0 : 0<u := by linarith [hu.1]
      have hlog : 0<Real.log u := Real.log_pos (by linarith [hu.1])
      positivity
  have hfi : IntegrableOn (deriv f) (Set.Icc (2:ℝ) t) := by
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    exact hcont.congr (fun u hu => (hder u hu).deriv)
  have H := sum_mul_eq_sub_integral_mul₁ (f:=f) (c:=c) hc0 hc1 t
    (fun u hu => (hder u hu).differentiableAt) hfi
  have htheta (u : ℝ) :
      (∑ k∈Finset.Icc 0 ⌊u⌋₊,c k)=thetaReal (a:ZMod q) u := by
    unfold thetaReal
    rw [theta_log,range_eq_Icc_zero]
    rfl
  have hcount : (∑ k∈Finset.Icc 0 ⌊t⌋₊,f k*c k)=publicCountReal q a t := by
    unfold publicCountReal
    rw [publicCount_eq_sum,range_eq_Icc_zero]
    push_cast
    apply Finset.sum_congr rfl
    intro k hk
    by_cases h : (a:ZMod q)=(k:ZMod q) ∧ k.Prime
    · have hlog : Real.log (k:ℝ)≠0 :=
        (Real.log_pos (by exact_mod_cast h.2.one_lt)).ne'
      have hr := (nat_residue_iff q a k).mp h.1
      simp [f,c,h,h.2,hr,hlog]
    · have hr : ¬ (k.Prime ∧ k%q=a%q) := by
        intro hh
        exact h ⟨(nat_residue_iff q a k).mpr hh.2,hh.1⟩
      simp [f,c,h,hr]
  rw [hcount,htheta t] at H
  simp_rw [htheta] at H
  have hi : (∫ u in Set.Ioc (2:ℝ) t, deriv f u*thetaReal (a:ZMod q) u) =
      -(∫ u in 2..t,thetaReal (a:ZMod q) u/(u*(Real.log u)^2)) := by
    rw [intervalIntegral.integral_of_le ht,← integral_neg]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [(hder u ⟨hu.1.le,hu.2⟩).deriv]
    ring
  rw [hi] at H
  dsimp [f] at H
  linarith

#print axioms actual_public_abel

#print axioms actual_real_ep3_uniform

#print axioms principal_small_integer
#print axioms actual_integer_ep3_uniform
end Dashi.GRHEPUniformProgressionExact
