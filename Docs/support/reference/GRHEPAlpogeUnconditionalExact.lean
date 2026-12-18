import Main
import SchoenfeldRH.Main
import GRHEPPublicEP1Exact
import GRHEPIntervalAcquisitionExact
import GRHEPLocalPowerBudgetExact
import GRHJournalEuclideanExact

/-! DASHI same-toolchain terminal composition. Source pins:
Alpöge/Claude, Sernau et al. compact rewrite, lsernau/grh-lean
72fead102f663d5c7a407964a13dc0cf9d977207 (Apache-2.0);
AndrewVSutherland/schoenfeld-rh-lean
0e52d7b1a83fb548f6395546828a923a2e3d9627 (Apache-2.0);
both Lean v4.35.0, Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.
External verification https://math.mit.edu/~drew/shortgrh/
EP: Ernvall-Hytönen–Palojärvi, DOI 10.1090/MCOM/3691.
No donor proof copied, no cross-version olean, no new axiom.
These local compositions require kernel replay before admission.
-/
noncomputable section
namespace Dashi.GRHEPAlpogeUnconditionalExact
open Zeta23 Zeta23.ThmE
open Dashi.GRHEPPublicEP1Exact Dashi.GRHEPUniformProgressionExact
open Dashi.GRHDirichletWeightedPrimeExact Dashi.GRHAllCharacterSharpBudgetExact
open MeasureTheory intervalIntegral

-- Literally the same Mathlib Dirichlet L-function and strip.
theorem actual_zero_line (d : ℕ) [NeZero d] (η : DirichletCharacter ℂ d)
    (ρ : ℂ) (h : IsNontrivialZeroL η ρ) : ρ.re = 1/2 := by
  exact _root_.LFunction_eq_zero_re d η ρ h.2.1 h.2.2 h.1

theorem actual_level_zero_line (q : ℕ) :
    ∀ (d : ℕ) [NeZero d] (η : DirichletCharacter ℂ d),
      d ∣ q → η.IsPrimitive → ∀ ρ, IsNontrivialZeroL η ρ → ρ.re=1/2 := by
  intro d inst η hd hp ρ hρ
  exact actual_zero_line d η ρ hρ

-- Original RH donor on the same Mathlib principal zeta function.
-- MIT challenge comparison (25 Nov 2026):
-- https://math.mit.edu/~drew/shortgrh/
theorem actual_zeta_zero_line (rho : ℂ) (hz : riemannZeta rho=0)
    (hn : ¬∃ n : ℕ,rho= -2*((n:ℂ)+1)) (hp : rho≠1) :
    rho.re=1/2 :=
  _root_.riemannZeta_eq_zero_re rho hz hn hp

#print axioms actual_zeta_zero_line

theorem actual_principal_source : PrincipalSource := by
  intro t ht
  have H := SchoenfeldRH.schoenfeldBoundStrict_of_riemannHypothesis
    _root_.riemannHypothesis t ht
  convert H using 1 <;> ring

theorem unconditional_ep1 {q : ℕ} [NeZero q] (hq : 3≤q)
    (a : ℤ) (ha : IsUnit (a:ZMod q)) {x : ℝ} (hx : (q:ℝ)≤x) :
    |publicCountIntReal q a x-classicalLi x/(q.totient:ℝ)|<ep1Target q x :=
  actual_real_ep1_integer_residue actual_principal_source hq a ha
    (actual_level_zero_line q) hx

theorem unconditional_ep3 {q : ℕ} [NeZero q] (hq : 3≤q)
    (a : ZMod q) (ha : IsUnit a) {x : ℝ} (hx : 2≤x) :
    |psiReal a x-x/(q.totient:ℝ)|<ep3PublishedMain q x+epR1 q :=
  actual_real_ep3_original actual_principal_source hq a ha
    (actual_level_zero_line q) hx

theorem unconditional_least_prime_margin {q : ℕ} [NeZero q] (hq : 3≤q)
    (a : ZMod q) (ha : IsUnit a) {x : ℕ} (hx : 2≤x)
    (hmargin : epError q x+(properSupport a x).card*Real.log x<
      (x:ℝ)/(q.totient:ℝ)) :
    ∃ p : ℕ, p≤x ∧ p.Prime ∧ a=(p:ZMod q) :=
  actual_prime_exists_of_ep_margin actual_principal_source hq a ha
    (actual_level_zero_line q) hx hmargin

-- Reuse the original integer-endpoint receiver, not a new count.
theorem actual_interval_source :
    Dashi.GRHEPIntervalAcquisitionExact.EPSource classicalLi := by
  intro q a x hq hx ha
  letI : NeZero q := ⟨by omega⟩
  have hu : IsUnit (a:ZMod q) := (ZMod.isUnit_iff_coprime a q).2 ha
  have H := actual_real_ep1 actual_principal_source hq a hu
    (actual_level_zero_line q) (show (q:ℝ)≤x by exact_mod_cast hx)
  unfold publicCountReal at H
  rw [Nat.floor_natCast] at H
  change _ < Dashi.GRHEPIntervalAcquisitionExact.epError q x
  exact H

theorem actual_li_increment :
    Dashi.GRHEPIntervalAcquisitionExact.LiIncrement classicalLi := by
  intro lo hi hlo hhi
  have hcont : ContinuousOn (fun t : ℝ => 1/Real.log t) (Set.Icc 2 hi) := by
    apply continuousOn_const.div
    · exact Real.continuousOn_log.mono (fun t ht => by
        have H := ht.1
        simp; linarith)
    · intro t ht
      exact (Real.log_pos (by linarith [ht.1])).ne'
  have ha : IntervalIntegrable (fun t : ℝ => 1/Real.log t) volume 2 lo := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by linarith : (2:ℝ)≤lo)]
    exact hcont.mono (fun t ht => ⟨ht.1,ht.2.trans hhi⟩)
  have hb : IntervalIntegrable (fun t : ℝ => 1/Real.log t) volume lo hi := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hhi]
    exact hcont.mono (fun t ht => ⟨by linarith [ht.1],ht.2⟩)
  have H := intervalIntegral.integral_add_adjacent_intervals ha hb
  unfold classicalLi
  linarith

theorem unconditional_interval_count {q a lo hi k : ℕ}
    (hq : 3≤q) (hlo : q≤lo) (hhi : lo≤hi) (ha : a.Coprime q)
    {main elo ehi : ℝ}
    (hm : main ≤ classicalLi hi/(q.totient:ℝ)-classicalLi lo/(q.totient:ℝ))
    (hel : Dashi.GRHEPIntervalAcquisitionExact.epError q lo ≤ elo)
    (heh : Dashi.GRHEPIntervalAcquisitionExact.epError q hi ≤ ehi)
    (hk : (k:ℝ)-1 ≤ main-elo-ehi) :
    k ≤ publicCount q a hi-publicCount q a lo :=
  Dashi.GRHEPIntervalAcquisitionExact.integer_lower
    (Dashi.GRHEPIntervalAcquisitionExact.endpoint_lower hq hlo hhi ha
      actual_interval_source hm hel heh) hk

theorem unconditional_interval_witness {q a lo hi : ℕ}
    (hq : 3≤q) (hlo : q≤lo) (hhi : lo≤hi) (ha : a.Coprime q)
    {main elo ehi : ℝ}
    (hm : main ≤ classicalLi hi/(q.totient:ℝ)-classicalLi lo/(q.totient:ℝ))
    (hel : Dashi.GRHEPIntervalAcquisitionExact.epError q lo ≤ elo)
    (heh : Dashi.GRHEPIntervalAcquisitionExact.epError q hi ≤ ehi)
    (hmargin : 0≤main-elo-ehi) :
    ∃ p : ℕ, lo<p ∧ p≤hi ∧ p.Prime ∧ p%q=a%q :=
  Dashi.GRHEPIntervalAcquisitionExact.ep_scheduled_witness hq hlo hhi ha
    actual_interval_source hm hel heh hmargin

#print axioms actual_zero_line
#print axioms actual_principal_source
#print axioms unconditional_ep1
#print axioms unconditional_ep3
#print axioms unconditional_least_prime_margin
#print axioms actual_interval_source
#print axioms actual_li_increment
#print axioms unconditional_interval_count
#print axioms unconditional_interval_witness


-- Numerical source obligations are now elementary enclosure checks.
-- They do not include an assumed prime-distribution or integral bound.
open Dashi.GRHEPIntervalAcquisitionExact in
theorem unconditional_enclosed_interval_count {q a lo hi k : ℕ}
    (hq : 3≤q) (hlo : q≤lo) (hhi : lo≤hi) (ha : a.Coprime q)
    (p logs : ℕ → ℝ) (n : ℕ)
    (hp : Monotone p) (hp0 : p 0=(lo:ℝ)) (hpn : p n=(hi:ℝ))
    (hlogs : ∀ j, Real.log (p j)≤logs j)
    {phiL phiU Q l0 L0 V0 X0 Y0 l1 L1 V1 X1 Y1 : ℝ}
    (hphiL0 : 0<phiL) (hphiL : phiL≤(q.totient:ℝ))
    (hphiU : (q.totient:ℝ)≤phiU) (hQ : Real.log (q:ℝ)≤Q)
    (hl0 : 1≤l0) (hl0x : l0≤Real.log (lo:ℝ))
    (hL0 : Real.log (lo:ℝ)≤L0) (hV0 : Real.log L0≤V0)
    (hX0 : 0≤X0) (hY0 : 0≤Y0)
    (hX0sq : (lo:ℝ)≤X0^2) (hY0four : (lo:ℝ)≤Y0^4)
    (hl1 : 1≤l1) (hl1x : l1≤Real.log (hi:ℝ))
    (hL1 : Real.log (hi:ℝ)≤L1) (hV1 : Real.log L1≤V1)
    (hX1 : 0≤X1) (hY1 : 0≤Y1)
    (hX1sq : (hi:ℝ)≤X1^2) (hY1four : (hi:ℝ)≤Y1^4)
    (hk : k=0 ∨ (k:ℝ)-1≤rectangleSum p logs n/phiU-
      endpointUpper phiL Q l0 L0 V0 X0 Y0-
      endpointUpper phiL Q l1 L1 V1 X1 Y1) :
    k≤publicCount q a hi-publicCount q a lo := by
  rcases hk with rfl | hk
  · exact Nat.zero_le _
  have h3 : (3:ℝ)≤lo := by exact_mod_cast hq.trans hlo
  have h0 : 3≤p 0 := by rwa [hp0]
  have horder : (lo:ℝ)≤hi := by exact_mod_cast hhi
  have hM := rectangle_projected_lower hq p logs n hp h0 hlogs hphiU
  rw [hp0,hpn,← actual_li_increment _ _ h3 horder,sub_div] at hM
  have hE0 := epError_le_endpointUpper hq hlo hphiL0 hphiL hQ
    hl0 hl0x hL0 hV0 hX0 hY0 hX0sq hY0four
  have hE1 := epError_le_endpointUpper hq (hlo.trans hhi) hphiL0 hphiL hQ
    hl1 hl1x hL1 hV1 hX1 hY1 hX1sq hY1four
  exact unconditional_interval_count hq hlo hhi ha hM hE0 hE1 hk

#print axioms actual_level_zero_line
#print axioms unconditional_enclosed_interval_count

#print axioms Dashi.GRHEPIntervalAcquisitionExact.root_caps
#print axioms Dashi.GRHEPIntervalAcquisitionExact.epError_le_endpointUpper
#print axioms Dashi.GRHEPIntervalAcquisitionExact.rectangle_projected_lower
#print axioms Dashi.GRHEPIntervalAcquisitionExact.logOdd_enclosure
#print axioms Dashi.GRHEPIntervalAcquisitionExact.dyadic_log_enclosure
#print axioms Dashi.GRHEPIntervalAcquisitionExact.totient_coarse_caps
#print axioms Dashi.GRHEPIntervalAcquisitionExact.totient_exact_census
#print axioms Dashi.GRHEPIntervalAcquisitionExact.rectangleSum_split
#print axioms Dashi.GRHEPIntervalAcquisitionExact.rectangle_margin_glue
#print axioms Dashi.GRHEPIntervalAcquisitionExact.oriented_endpoint_chain
#print axioms Dashi.GRHEPIntervalAcquisitionExact.endpoint_margin_chain
#print axioms Dashi.GRHEPIntervalAcquisitionExact.endpoint_seam_zero
#print axioms Dashi.GRHEPIntervalAcquisitionExact.rectangleChain_eq
#print axioms Dashi.GRHEPIntervalAcquisitionExact.publicCount_interval_compose

-- Actual EP3 endpoint theorem directly pays the weighted interval receiver
-- with the literal local power budget. The root and rational enclosures
-- are still the arithmetic certificate's responsibility.
theorem unconditional_weighted_interval_count {q a lo hi k : ℕ} [NeZero q]
    (hq : 3≤q) (hlo : 2≤lo) (hlh : lo≤hi) (ha : a.Coprime q)
    (rl rh : ℕ → ℕ)
    (hroots : ∀ j ∈ Finset.Icc 2 (Nat.log 2 hi),
       Dashi.GRHEPLocalPowerBudgetExact.RootBracket lo j (rl j) ∧
       Dashi.GRHEPLocalPowerBudgetExact.RootBracket hi j (rh j))
    {w : ℝ}
    (hw : w ≤ (hi:ℝ)/(q.totient:ℝ)-(lo:ℝ)/(q.totient:ℝ)-
      Dashi.GRHDirichletWeightedPrimeExact.epError q lo-
      Dashi.GRHDirichletWeightedPrimeExact.epError q hi)
    (hk : k=0 ∨ (k:ℝ)-1≤w/Real.log hi-
      Dashi.GRHEPLocalPowerBudgetExact.powerBudget hi rl rh) :
    k≤publicCount q a hi-publicCount q a lo := by
  rcases hk with rfl | hk
  · exact Nat.zero_le _
  have hu : IsUnit (a:ZMod q) := (ZMod.isUnit_iff_coprime a q).2 ha
  exact Dashi.GRHEPLocalPowerBudgetExact.weighted_count_of_root_brackets
    hlh (hlo.trans hlh) rl rh hroots
    (actual_integer_ep3_original actual_principal_source hq (a:ZMod q) hu
      (actual_level_zero_line q) hlo)
    (actual_integer_ep3_original actual_principal_source hq (a:ZMod q) hu
      (actual_level_zero_line q) (hlo.trans hlh)) hw hk

-- An accepted exhausted trace and accepted analytical lower bound
-- compare on the identical public-count carrier.
theorem exhausted_frame_lower_consistency {q a lo cur hi k : ℕ} {bs : List Bool}
    (hq : 0<q) (h : Dashi.GRHJournalEuclideanExact.FrameTrace q a lo bs cur)
    (hcur : cur≤hi) (hend : hi<Dashi.GRHJournalEuclideanExact.nextAddress q a lo bs)
    (hk : k≤publicCount q a hi-publicCount q a lo) :
    k≤Dashi.GRHJournalEuclideanExact.hits bs := by
  rw [Dashi.GRHJournalEuclideanExact.frameTrace_exhausted hq h hcur hend] at hk
  exact hk

#print axioms unconditional_weighted_interval_count
#print axioms exhausted_frame_lower_consistency
#print axioms Dashi.GRHEPLocalPowerBudgetExact.powerBudget_potential
#print axioms Dashi.GRHEPLocalPowerBudgetExact.powerBudget_glue
#print axioms Dashi.GRHEPLocalPowerBudgetExact.signed_division_lower
#print axioms Dashi.GRHJournalEuclideanExact.frameTrace_exact
#print axioms Dashi.GRHJournalEuclideanExact.frameTrace_next
#print axioms Dashi.GRHJournalEuclideanExact.frameTrace_exhausted

-- Literal native EP3 numerical receiver. Each arithmetic premise is
-- a finite rational enclosure or integer power comparison. No supplied
-- analytic estimate, proper-power bound, or prime-count authority.
open Dashi.GRHEPWeightedIntervalExact Dashi.GRHEPLocalPowerBudgetExact in
theorem unconditional_weighted_enclosed_interval_count {q a lo hi k : ℕ} [NeZero q]
    (hq : 3≤q) (hlo : 2≤lo) (hlh : lo≤hi) (ha : a.Coprime q)
    (rl rh : ℕ → ℕ)
    (hroots : ∀ j ∈ Finset.Icc 2 (Nat.log 2 hi),
       RootBracket lo j (rl j) ∧ RootBracket hi j (rh j))
    {phiL phiU Q V Xq l0 L0 X0 l1 L1 X1 : ℝ}
    (hphi0 : 0<phiL) (hphiL : phiL≤(q.totient:ℝ))
    (hphiU : (q.totient:ℝ)≤phiU)
    (hqlog : 1≤Real.log (q:ℝ)) (hQ : Real.log (q:ℝ)≤Q)
    (hV : Real.log Q≤V) (hXq : 0≤Xq) (hXqsq : (q:ℝ)≤Xq^2)
    (hl0 : 0<l0) (hl0x : l0≤Real.log (lo:ℝ))
    (hL0 : Real.log (lo:ℝ)≤L0) (hX0 : 0≤X0) (hX0sq : (lo:ℝ)≤X0^2)
    (hl1 : 0<l1) (hl1x : l1≤Real.log (hi:ℝ))
    (hL1 : Real.log (hi:ℝ)≤L1) (hX1 : 0≤X1) (hX1sq : (hi:ℝ)≤X1^2)
    (hk : k=0 ∨
      let R := weightedR1Upper q Q V Xq
      let w := ((hi:ℝ)-(lo:ℝ))/phiU-
        weightedErrorUpper phiL Q l0 L0 X0 R-
        weightedErrorUpper phiL Q l1 L1 X1 R
      (k:ℝ)-1≤w/(if 0≤w then L1 else l1)-powerBudget hi rl rh) :
    k≤publicCount q a hi-publicCount q a lo := by
  rcases hk with rfl | hk
  · exact Nat.zero_le _
  let R := weightedR1Upper q Q V Xq
  let w := ((hi:ℝ)-(lo:ℝ))/phiU-
        weightedErrorUpper phiL Q l0 L0 X0 R-
        weightedErrorUpper phiL Q l1 L1 X1 R
  change (k:ℝ)-1≤w/(if 0≤w then L1 else l1)-powerBudget hi rl rh at hk
  have hR : epR1 q≤R := epR1_le_weightedR1Upper hq hqlog hQ hV hXq hXqsq
  have hE0 := epError_le_weightedErrorUpper hq hlo hphi0 hphiL hQ
    hl0 hl0x hL0 hX0 hX0sq hR
  have hE1 := epError_le_weightedErrorUpper hq (hlo.trans hlh) hphi0 hphiL hQ
    hl1 hl1x hL1 hX1 hX1sq hR
  have hM := weighted_main_lower (q:=q) hq hlh hphiU
  have hW : w≤(hi:ℝ)/(q.totient:ℝ)-(lo:ℝ)/(q.totient:ℝ)-
      Dashi.GRHDirichletWeightedPrimeExact.epError q lo-
      Dashi.GRHDirichletWeightedPrimeExact.epError q hi := by
    dsimp [w]
    linarith only [hM,hE0,hE1]
  have hD := signed_division_lower (w:=w) hl1 hl1x hL1
  exact unconditional_weighted_interval_count hq hlo hlh ha rl rh hroots hW
    (Or.inr (by linarith only [hk,hD]))

#print axioms unconditional_weighted_enclosed_interval_count
#print axioms Dashi.GRHEPWeightedIntervalExact.epR1_le_weightedR1Upper
#print axioms Dashi.GRHEPWeightedIntervalExact.epError_le_weightedErrorUpper
#print axioms Dashi.GRHEPWeightedIntervalExact.weighted_main_lower
#print axioms Dashi.GRHEPLocalPowerBudgetExact.powerBudget_range

#print axioms Dashi.GRHJournalEuclideanExact.frameTrace_histogram_exact
#print axioms Dashi.GRHJournalEuclideanExact.frameTrace_character_readout

#print axioms Dashi.GRHEPLocalPowerBudgetExact.endpointLedger_square
#print axioms Dashi.GRHEPLocalPowerBudgetExact.intervalLedger_square
#print axioms Dashi.GRHEPLocalPowerBudgetExact.endpointLedger_consumer_square
#print axioms Dashi.GRHEPLocalPowerBudgetExact.ledger_recovers_main

-- Exact count composition is a DIFFERENT commuting square from the
-- analytical ledger: it has no endpoint-loss correction and no clamp.
-- The two admitted traces cover all residues of adjacent intervals.
open Dashi.GRHJournalEuclideanExact in
theorem exhausted_histogram_glue {q lo mid hi : ℕ}
    (hq : 0<q) (hl : lo≤mid) (hh : mid≤hi)
    (bl br : Fin q → List Bool) (cl cr : Fin q → ℕ)
    (tl : ∀ a, FrameTrace q a.val lo (bl a) (cl a))
    (tr : ∀ a, FrameTrace q a.val mid (br a) (cr a))
    (hcl : ∀ a, cl a≤mid) (hcr : ∀ a, cr a≤hi)
    (hel : ∀ a, mid<nextAddress q a.val lo (bl a))
    (her : ∀ a, hi<nextAddress q a.val mid (br a)) :
    (fun a : Fin q => hits (bl a)+hits (br a)) =
      (fun a : Fin q => publicCount q a.val hi-publicCount q a.val lo) := by
  funext a
  change hits (bl a)+hits (br a)=_
  rw [← frameTrace_exhausted hq (tl a) (hcl a) (hel a),
      ← frameTrace_exhausted hq (tr a) (hcr a) (her a)]
  exact (Dashi.GRHEPIntervalAcquisitionExact.publicCount_interval_compose q a.val lo mid hi hl hh).symm

-- Character projection and exact interval composition commute over any
-- semiring, provided both histograms use the same weight / field chart.
open Dashi.GRHJournalEuclideanExact in
theorem exhausted_character_glue {q lo mid hi : ℕ} {R : Type*} [Semiring R]
    (hq : 0<q) (hl : lo≤mid) (hh : mid≤hi)
    (bl br : Fin q → List Bool) (cl cr : Fin q → ℕ)
    (tl : ∀ a, FrameTrace q a.val lo (bl a) (cl a))
    (tr : ∀ a, FrameTrace q a.val mid (br a) (cr a))
    (hcl : ∀ a, cl a≤mid) (hcr : ∀ a, cr a≤hi)
    (hel : ∀ a, mid<nextAddress q a.val lo (bl a))
    (her : ∀ a, hi<nextAddress q a.val mid (br a))
    (weight : Fin q → R) :
    (∑ a : Fin q, (hits (bl a):R)*weight a) +
      (∑ a : Fin q, (hits (br a):R)*weight a) =
      ∑ a : Fin q, ((publicCount q a.val hi-publicCount q a.val lo:ℕ):R)*weight a := by
  classical
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [← add_mul, ← Nat.cast_add]
  exact congrArg (fun n : ℕ => (n:R)*weight a)
    (congrFun (exhausted_histogram_glue hq hl hh bl br cl cr tl tr hcl hcr hel her) a)

#print axioms exhausted_histogram_glue
#print axioms exhausted_character_glue

#print axioms Dashi.GRHEPLocalPowerBudgetExact.intervalLedger_margin_square
#print axioms Dashi.GRHEPLocalPowerBudgetExact.mergeLedger_assoc

#print axioms Dashi.GRHJournalEuclideanExact.histFold_append
#print axioms Dashi.GRHJournalEuclideanExact.fixedMode_add
#print axioms Dashi.GRHJournalEuclideanExact.fixedMode_reopen
#print axioms Dashi.GRHJournalEuclideanExact.fixedMode_reopen_assoc
#print axioms Dashi.GRHJournalEuclideanExact.histMass_add
#print axioms Dashi.GRHJournalEuclideanExact.resident_bin_lt
#print axioms Dashi.GRHJournalEuclideanExact.resident_lift_unique

#print axioms Dashi.GRHJournalEuclideanExact.coarseBin_add
#print axioms Dashi.GRHJournalEuclideanExact.unit_nonunit_partition
#print axioms Dashi.GRHJournalEuclideanExact.coarseBin_sideband
#print axioms Dashi.GRHJournalEuclideanExact.coarseBin_reopen
#print axioms Dashi.GRHJournalEuclideanExact.coarseBin_lt

end Dashi.GRHEPAlpogeUnconditionalExact
