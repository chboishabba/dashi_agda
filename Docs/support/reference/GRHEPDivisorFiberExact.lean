import GRHEPActualHadamardExact
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-! Direct dependent equivalence from the original PNT+ divisor indices to
the existing zeta23 zero carrier with its analytic multiplicity slots.
Matteo Cipollina/PNT+, Alpöge–Furman/Anthropic and Mathlib attribution
retained (Apache-2.0). DASHI integration, source-written, unelaborated. -/
noncomputable section
namespace Dashi.GRHEPDivisorFiberExact
open Complex Complex.Hadamard Set Zeta23 Zeta23.ThmE
open Dashi.GRHEPActualHadamardExact

abbrev Slots {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : 1 < q) (hp : χ.IsPrimitive) :=
  Σ r : (LZeros (LSeam_of hq hp)).carrier, Fin (zeroMultL χ r)

-- Explicit forward/inverse maps with only equality casts on the slot.
-- There is no choice of an enumeration, count, or replacement multiset.
def toSlots {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : 1 < q) (hp : χ.IsPrimitive)
    (p : divisorZeroIndex₀ (completedLSym χ) Set.univ) : Slots χ hq hp :=
  let hr := completed_index_zero χ hq hp p
  ⟨⟨divisorZeroIndex₀_val p, hr⟩,
    Fin.cast (completed_divisor_mult χ hq hp hr) p.1.2⟩

def fromSlots {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : 1 < q) (hp : χ.IsPrimitive)
    (p : Slots χ hq hp) : divisorZeroIndex₀ (completedLSym χ) Set.univ :=
  ⟨⟨p.1, Fin.cast (completed_divisor_mult χ hq hp p.1.2).symm p.2⟩,
    fun h => by
      have hr := p.1.2.2.1
      rw [h] at hr
      norm_num at hr⟩

@[simp] theorem from_to {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : 1 < q) (hp : χ.IsPrimitive)
    (p : divisorZeroIndex₀ (completedLSym χ) Set.univ) :
    fromSlots χ hq hp (toSlots χ hq hp p) = p := by
  apply Subtype.ext
  rcases p with ⟨⟨r,i⟩,hr⟩
  simp [fromSlots,toSlots,divisorZeroIndex₀_val,Fin.cast_cast]

@[simp] theorem to_from {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : 1 < q) (hp : χ.IsPrimitive) (p : Slots χ hq hp) :
    toSlots χ hq hp (fromSlots χ hq hp p) = p := by
  rcases p with ⟨⟨r,hr⟩,i⟩
  simp [fromSlots,toSlots,divisorZeroIndex₀_val,Fin.cast_cast]

def slotEquiv {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : 1 < q) (hp : χ.IsPrimitive) :
    divisorZeroIndex₀ (completedLSym χ) Set.univ ≃ Slots χ hq hp where
  toFun := toSlots χ hq hp
  invFun := fromSlots χ hq hp
  left_inv := from_to χ hq hp
  right_inv := to_from χ hq hp

-- Regroup only an admitted summable series. In particular no rearrangement
-- of the individual (potentially divergent) bare reciprocals.
theorem divisor_tsum_group {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : 1 < q) (hp : χ.IsPrimitive) (k : ℂ → ℂ)
    (hs : Summable (fun p : divisorZeroIndex₀ (completedLSym χ) Set.univ =>
      k (divisorZeroIndex₀_val p))) :
    (∑' p : divisorZeroIndex₀ (completedLSym χ) Set.univ,
      k (divisorZeroIndex₀_val p)) =
      ∑' r : (LZeros (LSeam_of hq hp)).carrier, (zeroMultL χ r : ℂ)*k r := by
  let e := slotEquiv χ hq hp
  have hS : Summable (fun p : Slots χ hq hp => k p.1) := by
    apply e.summable_iff.mp
    simpa [e,slotEquiv,toSlots] using hs
  calc
    _ = ∑' p : Slots χ hq hp, k p.1 := by
      simpa [e,slotEquiv,toSlots] using (e.tsum_eq (fun p : Slots χ hq hp => k p.1))
    _ = ∑' r : (LZeros (LSeam_of hq hp)).carrier,
          ∑' _i : Fin (zeroMultL χ r), k r := hS.tsum_sigma
    _ = _ := by
      apply tsum_congr
      intro r
      rw [tsum_fintype]
      simp [nsmul_eq_mul]

theorem completed_paired_actual {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1 < q) (hp : χ.IsPrimitive)
    (ho : EntireOfOrderAtMost 1 (completedLSym χ))
    {s w : ℂ} (hs : completedLSym χ s ≠ 0) (hw : completedLSym χ w ≠ 0) :
    logDeriv (completedLSym χ) s-logDeriv (completedLSym χ) w =
      ∑' r : (LZeros (LSeam_of hq hp)).carrier,
        (zeroMultL χ r : ℂ)*(1/(s-(r:ℂ))-1/(w-(r:ℂ))) := by
  let I := divisorZeroIndex₀ (completedLSym χ) Set.univ
  have hsum : Summable (fun p : I => ‖divisorZeroIndex₀_val p‖⁻¹ ^ (2:ℕ)) := by
    simpa [I] using ho.summable_norm_inv_pow_divisorZeroIndex₀
      (by norm_num : (0:ℝ) ≤ 1) ⟨0,completed_origin_ne χ hq hp⟩
  have hav (z : ℂ) (hz : completedLSym χ z ≠ 0) (p : I) :
      z ≠ divisorZeroIndex₀_val p := by
    intro H
    apply hz
    rw [H]
    exact (completedLSym_eq_zero_iff hq hp).mpr (completed_index_zero χ hq hp p)
  have h1 := summable_logDerivTerms_divisorZeroIndex₀_of_summable_inv_sq hsum (hav s hs)
  have h2 := summable_logDerivTerms_divisorZeroIndex₀_of_summable_inv_sq hsum (hav w hw)
  have hpair : Summable (fun p : I =>
      1/(s-divisorZeroIndex₀_val p)-1/(w-divisorZeroIndex₀_val p)) := by
    apply (h1.sub h2).congr
    intro p
    ring
  rw [completed_paired_divisor χ hq hp ho hs hw]
  exact divisor_tsum_group χ hq hp (fun r => 1/(s-r)-1/(w-r)) hpair

end Dashi.GRHEPDivisorFiberExact
