import GRHEPBoundedHeightExact
import Mathlib.Tactic

/-! Closed-height admission of a bound established at regular heights.
The actual zeta23 zero configuration and analytic multiplicities remain
unchanged. BMOR's closed symmetric count is the target, not an alternate
half-open count. Original BMOR, zeta23 and Mathlib attribution retained.
DASHI boundary transport; source-written and unelaborated. -/
noncomputable section
namespace Dashi.GRHEPClosedCountTransportExact
open Set Filter Zeta23 Zeta23.ThmE
open Dashi.GRHEPBoundedHeightExact

-- Finite physical ordinate window supplies a genuine right-neighborhood
-- gap even at a height carrying multiple zeros.
theorem exists_right_height_gap (Z : ZeroConfig) (T : ℝ) :
    ∃ U : ℝ, T < U ∧ U ≤ T+1 ∧
      ∀ r ∈ Z.carrier, T < |r.im| → |r.im| < U → False := by
  classical
  let s := (closedHeightZeros Z (T+1)).filter (fun r => T < |r.im|)
  let a : Finset ℝ := insert (T+1) (s.image (fun r => |r.im|))
  have ha : a.Nonempty := ⟨T+1,Finset.mem_insert_self _ _⟩
  let U := a.min' ha
  have hU : U ∈ a := Finset.min'_mem _ _
  have hTU : T < U := by
    rcases Finset.mem_insert.mp hU with H | H
    · linarith
    · obtain ⟨r,hr,hrU⟩ := Finset.mem_image.mp H
      rw [← hrU]
      exact (Finset.mem_filter.mp hr).2
  refine ⟨U,hTU,Finset.min'_le _ _ (Finset.mem_insert_self _ _),?_⟩
  intro r hr hT hlt
  have hrU : |r.im| ≤ T+1 := hlt.le.trans
    (Finset.min'_le _ _ (Finset.mem_insert_self _ _))
  have hmem : r ∈ s := Finset.mem_filter.mpr ⟨mem_closedHeightZeros.mpr ⟨hr,hrU⟩,hT⟩
  have ha' : |r.im| ∈ a := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hmem)
  exact (not_lt_of_ge (Finset.min'_le _ _ ha')) hlt

-- The closed count is locally constant on the right. At u strictly
-- inside the gap no zero lies at either endpoint.
theorem closed_count_right_gap (Z : ZeroConfig) (T : ℝ) :
    ∃ U : ℝ, T < U ∧ ∀ u : ℝ, T < u → u < U →
      closedHeightZeros Z u = closedHeightZeros Z T ∧
      (∀ r ∈ Z.carrier, |r.im| ≠ u) := by
  obtain ⟨U,hU,_,hg⟩ := exists_right_height_gap Z T
  refine ⟨U,hU,fun u hu huU => ⟨?_,?_⟩⟩
  · ext r
    simp only [mem_closedHeightZeros]
    constructor
    · rintro ⟨hr,hru⟩
      refine ⟨hr,?_⟩
      by_contra H
      exact hg r hr (lt_of_not_ge H) (hru.trans_lt huU)
    · rintro ⟨hr,hrT⟩
      exact ⟨hr,hrT.trans hu.le⟩
  · intro r hr H
    exact hg r hr (by rw [H]; exact hu) (by rw [H]; exact huU)

-- At regular heights the exact closed symmetric count equals the donor
-- half-open count. No endpoint is silently deleted at a zero ordinate.
theorem closedCount_eq_window_regular (Z : ZeroConfig) {u : ℝ}
    (hreg : ∀ r ∈ Z.carrier, |r.im| ≠ u) :
    closedCount Z u = (Z.N (-u) u : ℝ) := by
  classical
  let f := Z.finite_window (-u) u
  have he : closedHeightZeros Z u = f.toFinset := by
    ext r
    rw [mem_closedHeightZeros,Set.Finite.mem_toFinset]
    change (r ∈ Z.carrier ∧ |r.im| ≤ u) ↔
      r ∈ Z.carrier ∧ -u < r.im ∧ r.im ≤ u
    constructor
    · rintro ⟨hr,hh⟩
      have ht := lt_of_le_of_ne hh (hreg r hr)
      exact ⟨hr,(abs_lt.mp ht).1,(abs_lt.mp ht).2.le⟩
    · rintro ⟨hr,h1,h2⟩
      exact ⟨hr,abs_le.mpr ⟨h1.le,h2⟩⟩
  unfold closedCount ZeroConfig.N
  rw [he,finsum_mem_eq_finite_toFinset_sum _ f]
  push_cast
  rfl

-- Transfer a continuous two-sided budget at all regular heights to
-- every closed height in its domain, by an explicit right gap.
theorem closed_count_from_regular {Z : ZeroConfig} {a : ℝ}
    (main err : ℝ → ℝ)
    (hm : ∀ T, a ≤ T → ContinuousAt main T)
    (he : ∀ T, a ≤ T → ContinuousAt err T)
    (h : ∀ u : ℝ, a ≤ u → (∀ r ∈ Z.carrier, |r.im| ≠ u) →
      |(Z.N (-u) u : ℝ)-main u| ≤ err u) :
    ∀ T : ℝ, a ≤ T → |closedCount Z T-main T| ≤ err T := by
  intro T hT
  obtain ⟨U,hU,hgap⟩ := closed_count_right_gap Z T
  let u : ℕ → ℝ := fun n => T+(U-T)/((n:ℝ)+2)
  have hu (n : ℕ) : T < u n ∧ u n < U := by
    have hd : 0 < U-T := sub_pos.mpr hU
    have hn : (1:ℝ) < (n:ℝ)+2 := by positivity
    have h1 : 0 < (U-T)/((n:ℝ)+2) := div_pos hd (by positivity)
    have h2 : (U-T)/((n:ℝ)+2) < U-T := by
      apply (div_lt_iff₀ (by positivity : 0<(n:ℝ)+2)).2
      nlinarith
    dsimp [u]
    constructor <;> linarith
  have hlim : Tendsto u atTop (𝓝 T) := by
    have hd : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add_const_right _
    have h0 : Tendsto (fun n : ℕ => ((n:ℝ)+2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hd
    have H := tendsto_const_nhds.add (tendsto_const_nhds.mul h0)
    simpa [u,div_eq_mul_inv] using H
  have hb : ∀ n, |closedCount Z T-main (u n)| ≤ err (u n) := by
    intro n
    obtain ⟨H,hr⟩ := hgap (u n) (hu n).1 (hu n).2
    have H' := h (u n) (hT.trans (hu n).1.le) hr
    rw [← closedCount_eq_window_regular Z hr] at H'
    simpa [closedCount,H] using H'
  have hf : Tendsto (fun n => |closedCount Z T-main (u n)|) atTop
      (𝓝 |closedCount Z T-main T|) :=
    (tendsto_const_nhds.sub ((hm T hT).tendsto.comp hlim)).abs
  exact le_of_tendsto_of_tendsto' hf ((he T hT).tendsto.comp hlim) hb

end Dashi.GRHEPClosedCountTransportExact
