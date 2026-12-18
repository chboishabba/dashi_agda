import GRHEPWeightedIntervalExact

/-! Johl Brown / DASHI. Actual interval residual, with the original
minFac owner and exponent Nat.log. Integer root brackets are the exact
arithmetic certificates produced by iroot; no analytic residual premise.
EP and Mathlib attribution retained. Source-written, unelaborated. -/
noncomputable section
namespace Dashi.GRHEPLocalPowerBudgetExact
open Dashi.GRHDirichletWeightedPrimeExact
open Dashi.GRHEPWeightedIntervalExact
open scoped BigOperators ArithmeticFunction

def RootBracket (x k r : ℕ) : Prop := r^k ≤ x ∧ x < (r+1)^k

theorem bracket_base_iff {l h k p r s : ℕ}
    (hk : k ≠ 0) (hl : RootBracket l k r) (hh : RootBracket h k s) :
    l < p^k ∧ p^k ≤ h ↔ r < p ∧ p ≤ s := by
  constructor
  · rintro ⟨h1,h2⟩
    constructor
    · by_contra! hn
      exact (not_lt_of_ge ((Nat.pow_le_pow_left hn k).trans hl.1)) h1
    · by_contra! hn
      have H := Nat.pow_le_pow_left (show s+1 ≤ p by omega) k
      exact (not_lt_of_ge (H.trans h2)) hh.2
  · rintro ⟨h1,h2⟩
    exact ⟨hl.2.trans_le (Nat.pow_le_pow_left (show r+1 ≤ p by omega) k),
      (Nat.pow_le_pow_left h2 k).trans hh.1⟩

theorem proper_subset {q l h : ℕ} [NeZero q] (a : ZMod q)
    (hl : l ≤ h) : properSupport a l ⊆ properSupport a h := by
  classical
  intro n hn
  unfold properSupport at *
  have H := Finset.mem_filter.mp hn
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
    (by have := Finset.mem_range.mp H.1; omega),H.2⟩

def localSupport {q : ℕ} [NeZero q] (a : ZMod q) (l h : ℕ) : Finset ℕ :=
  properSupport a h \ properSupport a l

theorem local_mem {q l h n : ℕ} [NeZero q] {a : ZMod q}
    (hn : n ∈ localSupport a l h) :
    n ∈ properSupport a h ∧ l < n := by
  classical
  have H := Finset.mem_sdiff.mp hn
  refine ⟨H.1,?_⟩
  by_contra! hl
  apply H.2
  have hp := H.1
  unfold properSupport at *
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
    (Finset.mem_filter.mp hp).2⟩

theorem residual_interval_eq {q l h : ℕ} [NeZero q] (a : ZMod q)
    (hl : l ≤ h) :
    residual a h-residual a l = ∑ n ∈ localSupport a l h, Λ n := by
  classical
  unfold residual localSupport
  have H := Finset.sum_sdiff (f := fun n : ℕ => Λ n) (proper_subset a hl)
  linarith

def exponent (n : ℕ) : ℕ := Nat.log n.minFac n

-- No selected proper power gets lost, and no integer can occupy two
-- distinct exponent/base addresses. The prime base is the actual minFac.
theorem local_owner {q l h n : ℕ} [NeZero q] {a : ZMod q}
    (hn : n ∈ localSupport a l h) :
    2 ≤ exponent n ∧ exponent n ≤ Nat.log 2 h ∧ n.minFac.Prime ∧
      n = n.minFac ^ exponent n ∧ l < n ∧ n ≤ h := by
  have H := local_mem hn
  obtain ⟨k,hk,hp,he,hhi⟩ := proper_owner H.1
  have hk' : exponent n=k := by
    unfold exponent
    calc
      Nat.log n.minFac n = Nat.log n.minFac (n.minFac^k) :=
        congrArg (Nat.log n.minFac) he
      _ = k := Nat.log_pow hp.one_lt
  have h2 : 2^k ≤ h :=
    (Nat.pow_le_pow_left hp.two_le k).trans (he ▸ hhi)
  rw [hk']
  exact ⟨hk,Nat.le_log_of_pow_le (by decide : 1<2) h2,hp,he,H.2,hhi⟩

def exponentFibre {q : ℕ} [NeZero q] (a : ZMod q) (l h k : ℕ) : Finset ℕ :=
  (localSupport a l h).filter (fun n => exponent n=k)

def powerBudget (h : ℕ) (rl rh : ℕ → ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 2 (Nat.log 2 h), ((rh k-rl k : ℕ):ℝ)/(k:ℝ)

theorem fibre_card_le {q l h k : ℕ} [NeZero q] (a : ZMod q)
    {r s : ℕ} (hk : 2 ≤ k) (hl : RootBracket l k r) (hh : RootBracket h k s) :
    (exponentFibre a l h k).card ≤ s-r := by
  classical
  have H : (exponentFibre a l h k).card ≤ (Finset.Ioc r s).card := by
    apply Finset.card_le_card_of_injOn Nat.minFac
    · intro n hn
      have hm := Finset.mem_filter.mp hn
      obtain ⟨_,_,hp,he,hlo,hhi⟩ := local_owner hm.1
      rw [hm.2] at he
      exact Finset.mem_Ioc.mpr ((bracket_base_iff (by omega) hl hh).mp
        ⟨by simpa only [← he] using hlo,by simpa only [← he] using hhi⟩)
    · intro n hn m hm hnm
      have hn' := Finset.mem_filter.mp hn
      have hm' := Finset.mem_filter.mp hm
      obtain ⟨_,_,_,he,_,_⟩ := local_owner hn'.1
      obtain ⟨_,_,_,hf,_,_⟩ := local_owner hm'.1
      rw [hn'.2] at he
      rw [hm'.2] at hf
      exact he.trans ((congrArg (fun p : ℕ => p^k) hnm).trans hf.symm)
  simpa only [Nat.card_Ioc] using H

theorem fibre_mass_le {q l h k : ℕ} [NeZero q] (a : ZMod q)
    {r s : ℕ} (hk : 2 ≤ k) (hhi : 2 ≤ h)
    (hl : RootBracket l k r) (hh : RootBracket h k s) :
    (∑ n ∈ exponentFibre a l h k, Λ n) ≤
      Real.log h * (((s-r : ℕ):ℝ)/(k:ℝ)) := by
  classical
  have hkR : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have hlog : 0 ≤ Real.log (h:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤h by omega))
  have hc : ((exponentFibre a l h k).card:ℝ) ≤ ((s-r:ℕ):ℝ) := by
    exact_mod_cast fibre_card_le a hk hl hh
  calc
    _ ≤ ∑ _n ∈ exponentFibre a l h k, Real.log h/(k:ℝ) := by
      apply Finset.sum_le_sum
      intro n hn
      have hm := Finset.mem_filter.mp hn
      obtain ⟨_,_,hp,he,_,hnhi⟩ := local_owner hm.1
      rw [hm.2] at he
      have hweight : Λ n = Real.log (n.minFac:ℝ) := by
        calc
          Λ n = Λ (n.minFac^k) := congrArg (fun t : ℕ => Λ t) he
          _ = Real.log (n.minFac:ℝ) := by
            rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
              ArithmeticFunction.vonMangoldt_apply_prime hp]
      rw [hweight]
      apply (le_div_iff₀ hkR).2
      rw [mul_comm,← Real.log_pow]
      apply Real.log_le_log (by positivity)
      exact_mod_cast (show n.minFac^k ≤ h by rw [← he]; exact hnhi)
    _ = ((exponentFibre a l h k).card:ℝ)*(Real.log h/(k:ℝ)) := by simp [nsmul_eq_mul]
    _ ≤ ((s-r:ℕ):ℝ)*(Real.log h/(k:ℝ)) :=
      mul_le_mul_of_nonneg_right hc (div_nonneg hlog hkR.le)
    _ = _ := by ring

-- Root brackets are supplied only on the finite exponent interval.
-- The conclusion is the actual weighted local residual, not a new
-- estimate on a substitute prime-power carrier.
theorem residual_interval_le_powerBudget {q l h : ℕ} [NeZero q]
    (a : ZMod q) (hl : l ≤ h) (hhi : 2 ≤ h) (rl rh : ℕ → ℕ)
    (hroots : ∀ k ∈ Finset.Icc 2 (Nat.log 2 h),
      RootBracket l k (rl k) ∧ RootBracket h k (rh k)) :
    residual a h-residual a l ≤ Real.log h*powerBudget h rl rh := by
  classical
  rw [residual_interval_eq a hl]
  have hm : ∀ n ∈ localSupport a l h, exponent n ∈ Finset.Icc 2 (Nat.log 2 h) := by
    intro n hn
    have H := local_owner hn
    exact Finset.mem_Icc.mpr ⟨H.1,H.2.1⟩
  rw [← Finset.sum_fiberwise_of_maps_to
    (t := Finset.Icc 2 (Nat.log 2 h)) (g := exponent) hm (fun n => Λ n)]
  unfold powerBudget
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  exact fibre_mass_le a (Finset.mem_Icc.mp hk).1 hhi (hroots k hk).1 (hroots k hk).2

theorem weighted_count_of_root_brackets {q a l h k : ℕ} [NeZero q]
    (hl : l ≤ h) (hhi : 2 ≤ h) (rl rh : ℕ → ℕ)
    (hroots : ∀ j ∈ Finset.Icc 2 (Nat.log 2 h),
      RootBracket l j (rl j) ∧ RootBracket h j (rh j))
    {w : ℝ}
    (hel : |psi (a : ZMod q) l-(l:ℝ)/(q.totient:ℝ)| < epError q l)
    (heh : |psi (a : ZMod q) h-(h:ℝ)/(q.totient:ℝ)| < epError q h)
    (hw : w ≤ (h:ℝ)/(q.totient:ℝ)-(l:ℝ)/(q.totient:ℝ)-epError q l-epError q h)
    (hk : (k:ℝ)-1 ≤ w/Real.log h-powerBudget h rl rh) :
    k ≤ publicCount q a h-publicCount q a l :=
  weighted_interval_count hl hhi hel heh hw
    (residual_interval_le_powerBudget (a:ZMod q) hl hhi rl rh hroots) hk

-- Padded common root carrier: beyond the endpoint's binary log the
-- integer floor root is one, hence its (root-1)/k contribution is zero.
theorem rootBracket_one_above {x k r : ℕ} (hx : 1 ≤ x)
    (hk : Nat.log 2 x < k) (hr : RootBracket x k r) : r=1 := by
  have hlt : x < 2^k := Nat.lt_pow_of_log_lt (by decide : 1<2) hk
  have hkn : k ≠ 0 := by omega
  have hr0 : r ≠ 0 := by
    intro he
    subst r
    simp [RootBracket] at hr
    omega
  have hr2 : ¬ 2 ≤ r := by
    intro H
    exact (not_lt_of_ge ((Nat.pow_le_pow_left H k).trans hr.1)) hlt
  omega

def rootPotential (x : ℕ) (roots : ℕ → ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 2 (Nat.log 2 x), ((roots k-1 : ℕ):ℝ)/(k:ℝ)

theorem rootBracket_mono {l h k r s : ℕ} (hlh : l≤h)
    (hl : RootBracket l k r) (hh : RootBracket h k s) : r≤s := by
  by_contra! H
  have hp := Nat.pow_le_pow_left (show s+1≤r by omega) k
  exact (not_lt_of_ge (hp.trans (hl.1.trans hlh))) hh.2

theorem rootPotential_pad {x H : ℕ} (hx : 1≤x) (hxh : x≤H)
    (r : ℕ → ℕ) (hr : ∀ k ∈ Finset.Icc 2 (Nat.log 2 H), RootBracket x k (r k)) :
    rootPotential x r =
      ∑ k ∈ Finset.Icc 2 (Nat.log 2 H), ((r k-1 : ℕ):ℝ)/(k:ℝ) := by
  classical
  unfold rootPotential
  apply Finset.sum_subset
  · intro k hk
    have h := Finset.mem_Icc.mp hk
    exact Finset.mem_Icc.mpr ⟨h.1,h.2.trans (Nat.log_mono_right hxh)⟩
  · intro k hk hn
    have h := Finset.mem_Icc.mp hk
    have hlt : Nat.log 2 x < k := by
      by_contra! H
      exact hn (Finset.mem_Icc.mpr ⟨h.1,H⟩)
    rw [rootBracket_one_above hx hlt (hr k hk)]
    simp

-- Exact source-specific telescope, not a claimed new prime bound.
theorem powerBudget_potential {l h : ℕ} (hl : 1≤l) (hlh : l≤h)
    (rl rh : ℕ → ℕ)
    (hroots : ∀ k ∈ Finset.Icc 2 (Nat.log 2 h),
       RootBracket l k (rl k) ∧ RootBracket h k (rh k)) :
    powerBudget h rl rh = rootPotential h rh-rootPotential l rl := by
  classical
  rw [rootPotential_pad hl hlh rl (fun k hk => (hroots k hk).1)]
  unfold powerBudget rootPotential
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  have hm := rootBracket_mono hlh (hroots k hk).1 (hroots k hk).2
  have hn : 1≤rl k := by
    have H := (hroots k hk).1.2
    by_contra! he
    have hz : rl k=0 := by omega
    rw [hz] at H
    simp at H
    omega
  have hs : (rh k-1 : ℕ) = (rh k-rl k)+(rl k-1) := by omega
  rw [hs,Nat.cast_add,add_div]
  ring

-- Every internal endpoint potential cancels, even when binary-log
-- cutoffs differ across child intervals.
theorem powerBudget_glue {l m h : ℕ} (hl : 1≤l) (hlm : l≤m) (hmh : m≤h)
    (rl rm rh : ℕ → ℕ)
    (hroots : ∀ k ∈ Finset.Icc 2 (Nat.log 2 h),
       RootBracket l k (rl k) ∧ RootBracket m k (rm k) ∧ RootBracket h k (rh k)) :
    powerBudget h rl rh = powerBudget m rl rm + powerBudget h rm rh := by
  have hm : 1≤m := hl.trans hlm
  have hLM : ∀ k ∈ Finset.Icc 2 (Nat.log 2 m),
      RootBracket l k (rl k) ∧ RootBracket m k (rm k) := by
    intro k hk
    have H := Finset.mem_Icc.mp hk
    have hk' := Finset.mem_Icc.mpr ⟨H.1,H.2.trans (Nat.log_mono_right hmh)⟩
    exact ⟨(hroots k hk').1,(hroots k hk').2.1⟩
  rw [powerBudget_potential hl (hlm.trans hmh) rl rh
    (fun k hk => ⟨(hroots k hk).1,(hroots k hk).2.2⟩),
    powerBudget_potential hl hlm rl rm hLM,
    powerBudget_potential hm hmh rm rh (fun k hk => (hroots k hk).2)]
  ring

-- Numeric readout uses the correct sign-dependent denominator. A
-- negative lower numerator divided by a lower log stays a lower bound.
theorem signed_division_lower {w l L logH : ℝ}
    (hl : 0<l) (hlo : l≤logH) (hhi : logH≤L) :
    w/(if 0≤w then L else l) ≤ w/logH := by
  have hlog : 0<logH := hl.trans_le hlo
  have hL : 0<L := hlog.trans_le hhi
  by_cases hw : 0≤w
  · rw [if_pos hw]
    apply (div_le_div_iff₀ hL hlog).2
    exact mul_le_mul_of_nonneg_left hhi hw
  · rw [if_neg hw]
    apply (div_le_div_iff₀ hl hlog).2
    exact mul_le_mul_of_nonpos_left hlo (le_of_not_ge hw)

-- Normalize the original finite Icc sum to a range with an explicit
-- two-index guard, for proof-producing concrete rational evaluation.
theorem powerBudget_range (h : ℕ) (rl rh : ℕ → ℕ) :
    powerBudget h rl rh =
      ∑ j ∈ Finset.range (Nat.log 2 h+1),
        if 2≤j then ((rh j-rl j : ℕ):ℝ)/(j:ℝ) else 0 := by
  classical
  unfold powerBudget
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_Icc,Finset.mem_filter,Finset.mem_range]
  omega

-- The two consumers are deliberately evaluated BEFORE signed log division
-- and integer projection. The right log bracket belongs to the whole
-- joined interval, not to each child.
structure WeightedLedger where
  numerator : ℝ
  powers : ℝ
  lowerLog : ℝ
  upperLog : ℝ

def endpointLedger (M El Eh Pl Ph L U : ℝ) : WeightedLedger :=
  ⟨M-El-Eh, Ph-Pl, L, U⟩

def mergeLedger (a b : WeightedLedger) (Em : ℝ) : WeightedLedger :=
  ⟨a.numerator+b.numerator+2*Em, a.powers+b.powers,
    b.lowerLog, b.upperLog⟩

noncomputable def ledgerMargin (a : WeightedLedger) : ℝ :=
  a.numerator/(if 0≤a.numerator then a.upperLog else a.lowerLog)-a.powers

-- The shared endpoint is the compatibility witness; no count projection
-- is involved. Equality is at the full intermediate ledger.
theorem endpointLedger_square (M N El Em Eh Pl Pm Ph Lm Um Lh Uh : ℝ) :
    endpointLedger (M+N) El Eh Pl Ph Lh Uh =
      mergeLedger (endpointLedger M El Em Pl Pm Lm Um)
        (endpointLedger N Em Eh Pm Ph Lh Uh) Em := by
  have hw : M+N-El-Eh=(M-El-Em)+(N-Em-Eh)+2*Em := by ring
  have hp : Ph-Pl=(Pm-Pl)+(Ph-Pm) := by ring
  simp only [endpointLedger, mergeLedger, hw, hp]

-- Specialization to the actual EP3 width / totient enclosure and original
-- finite integer-root budget, including varying exponent cutoffs.
def intervalLedger (l h : ℕ) (phiU El Eh L U : ℝ) (rl rh : ℕ → ℕ) :
    WeightedLedger :=
  ⟨((h:ℝ)-(l:ℝ))/phiU-El-Eh, powerBudget h rl rh,L,U⟩

theorem intervalLedger_square {l m h : ℕ} (hl : 1≤l)
    (hlm : l≤m) (hmh : m≤h) (rl rm rh : ℕ → ℕ)
    (hroots : ∀ k ∈ Finset.Icc 2 (Nat.log 2 h),
       RootBracket l k (rl k) ∧ RootBracket m k (rm k) ∧ RootBracket h k (rh k))
    (phiU El Em Eh Lm Um Lh Uh : ℝ) :
    intervalLedger l h phiU El Eh Lh Uh rl rh =
      mergeLedger (intervalLedger l m phiU El Em Lm Um rl rm)
        (intervalLedger m h phiU Em Eh Lh Uh rm rh) Em := by
  have hw : ((h:ℝ)-(l:ℝ))/phiU-El-Eh =
      (((m:ℝ)-(l:ℝ))/phiU-El-Em)+(((h:ℝ)-(m:ℝ))/phiU-Em-Eh)+2*Em := by
    simp only [sub_div]
    ring
  have hp := powerBudget_glue hl hlm hmh rl rm rh hroots
  simp only [intervalLedger,mergeLedger,hw,hp]

-- Any downstream consumer of the complete ledger follows the square,
-- in particular the sign-sensitive rational margin.
theorem endpointLedger_consumer_square {Y : Type*} (read : WeightedLedger → Y)
    (M N El Em Eh Pl Pm Ph Lm Um Lh Uh : ℝ) :
    read (endpointLedger (M+N) El Eh Pl Ph Lh Uh) =
      read (mergeLedger (endpointLedger M El Em Pl Pm Lm Um)
        (endpointLedger N Em Eh Pm Ph Lh Uh) Em) :=
  congrArg read (endpointLedger_square M N El Em Eh Pl Pm Ph Lm Um Lh Uh)

-- Exact information recovery when endpoint caps are retained. Ledger
-- equality by itself does not recover the ordered child history.
theorem ledger_recovers_main (M El Eh Pl Ph L U : ℝ) :
    (endpointLedger M El Eh Pl Ph L U).numerator+El+Eh=M := by
  simp only [endpointLedger]
  ring

-- Actual signed rational margin commutes, not only the generic
-- endpoint-potential representation. Integer clamping occurs afterwards.
theorem intervalLedger_margin_square {l m h : ℕ} (hl : 1≤l)
    (hlm : l≤m) (hmh : m≤h) (rl rm rh : ℕ → ℕ)
    (hroots : ∀ k ∈ Finset.Icc 2 (Nat.log 2 h),
       RootBracket l k (rl k) ∧ RootBracket m k (rm k) ∧ RootBracket h k (rh k))
    (phiU El Em Eh Lm Um Lh Uh : ℝ) :
    ledgerMargin (intervalLedger l h phiU El Eh Lh Uh rl rh) =
      ledgerMargin (mergeLedger (intervalLedger l m phiU El Em Lm Um rl rm)
        (intervalLedger m h phiU Em Eh Lh Uh rm rh) Em) :=
  congrArg ledgerMargin (intervalLedger_square hl hlm hmh rl rm rh hroots
    phiU El Em Eh Lm Um Lh Uh)

-- For three compatible adjacent sections, E1 and E2 are the two
-- distinct seams. This arithmetic law does not authorize invalid joins.
theorem mergeLedger_assoc (a b c : WeightedLedger) (E1 E2 : ℝ) :
    mergeLedger (mergeLedger a b E1) c E2 =
      mergeLedger a (mergeLedger b c E2) E1 := by
  have hw : (a.numerator+b.numerator+2*E1)+c.numerator+2*E2 =
    a.numerator+(b.numerator+c.numerator+2*E2)+2*E1 := by ring
  have hp : (a.powers+b.powers)+c.powers=a.powers+(b.powers+c.powers) := by ring
  simp only [mergeLedger,hw,hp]

end Dashi.GRHEPLocalPowerBudgetExact
