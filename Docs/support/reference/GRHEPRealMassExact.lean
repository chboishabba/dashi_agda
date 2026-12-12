import GRHEPActualReflectionExact
import GRHEPCompletedOrderAssemblyExact
import GRHEPReflectedBudgetExact
import GRHEPBoundedHeightExact
import Mathlib.Analysis.Complex.Basic

/-! Actual positive mass, real projection and finite/infinite budget transport.
No BMOR assumption or replacement carrier. PNT+, zeta23, Mathlib and EP
attribution retained. DASHI composition, source-written, unelaborated. -/
noncomputable section
namespace Dashi.GRHEPRealMassExact
open Complex Set Zeta23 Zeta23.ThmE Complex.Hadamard
open Dashi.GRHEPActualReflectionExact Dashi.GRHEPCanonicalKernelExact
open Dashi.GRHEPCompletedOrderAssemblyExact Dashi.GRHEPReflectedBudgetExact

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : 1 < q) (hp : χ.IsPrimitive)

abbrev Carrier := (LZeros (LSeam_of hq hp)).carrier

def massTerm (h : ℝ) (r : Carrier χ hq hp) : ℝ :=
  (zeroMultL χ r : ℝ)*reflectedMass ((r:ℂ).im-h)

def mass (h : ℝ) : ℝ := ∑' r : Carrier χ hq hp, massTerm χ hq hp h r

theorem massTerm_nonneg (h : ℝ) (r : Carrier χ hq hp) :
    0 ≤ massTerm χ hq hp h r :=
  mul_nonneg (Nat.cast_nonneg _) (reflectedMass_nonneg _)

theorem massTerm_summable
    (hGRH : ∀ r, IsNontrivialZeroL χ r → r.re = 1/2) (h : ℝ) :
    Summable (massTerm χ hq hp h) := by
  let w : ℂ := 2+(h:ℂ)*I
  let v : ℂ := -1+(h:ℂ)*I
  have hs := (primitive_canonical_summable χ hq hp w).sub
    (primitive_canonical_summable χ hq hp v)
  apply Complex.summable_ofReal.mp
  apply hs.congr
  intro r
  rw [← mul_sub,canonical_difference]
  change (zeroMultL χ r : ℂ)*((w-(r:ℂ))⁻¹-(v-(r:ℂ))⁻¹) =
    ((massTerm χ hq hp h r:ℝ):ℂ)
  rw [← one_div,← one_div,show 1/(w-(r:ℂ))-1/(v-(r:ℂ)) =
    ((3/(9/4+((r:ℂ).im-h)^2):ℝ):ℂ) from reflected_kernel_eq r h (hGRH r r.2)]
  simp [massTerm,reflectedMass]

-- Actual order is obtained from the preceding growth proof, not a
-- separate endpoint hypothesis. This entire chain is still unelaborated.
theorem mass_eq_re
    (hGRH : ∀ r, IsNontrivialZeroL χ r → r.re = 1/2) (h : ℝ) :
    mass χ hq hp h =
      (logDeriv (completedLSym χ) ((2:ℂ)+(h:ℂ)*I)).re +
      (logDeriv (completedLSym χ⁻¹) ((2:ℂ)-(h:ℂ)*I)).re := by
  have H := reflected_actual_mass_complex χ hq hp
    (completed_order_actual χ hq hp) hGRH h
  have he : (∑' r : Carrier χ hq hp,
      (zeroMultL χ r : ℂ)*((3/(9/4+((r:ℂ).im-h)^2):ℝ):ℂ)) =
      ((mass χ hq hp h:ℝ):ℂ) := by
    unfold mass
    rw [Complex.ofReal_tsum]
    apply tsum_congr
    intro r
    simp [massTerm,reflectedMass]
  rw [he] at H
  have Hr := congrArg Complex.re H
  simpa using Hr.symm

theorem mass_nonneg (h : ℝ) : 0 ≤ mass χ hq hp h :=
  tsum_nonneg (massTerm_nonneg χ hq hp h)

theorem mass_le_right_budget
    (hGRH : ∀ r, IsNontrivialZeroL χ r → r.re = 1/2) (h B C : ℝ)
    (hB : (logDeriv (completedLSym χ) ((2:ℂ)+(h:ℂ)*I)).re ≤ B)
    (hC : (logDeriv (completedLSym χ⁻¹) ((2:ℂ)-(h:ℂ)*I)).re ≤ C) :
    mass χ hq hp h ≤ B+C := by
  rw [mass_eq_re χ hq hp hGRH h]
  linarith

theorem near_multiplicity_le
    (hGRH : ∀ r, IsNontrivialZeroL χ r → r.re = 1/2) (h : ℝ)
    (s : Finset (Carrier χ hq hp))
    (hs : ∀ r ∈ s, |(r:ℂ).im-h| ≤ 1) :
    (∑ r ∈ s, (zeroMultL χ r:ℝ)) ≤ (13/12)*mass χ hq hp h := by
  have hm := massTerm_summable χ hq hp hGRH h
  have H : (12/13:ℝ)*(∑ r ∈ s, (zeroMultL χ r:ℝ)) ≤ mass χ hq hp h := by
    calc
      _ = ∑ r ∈ s, (zeroMultL χ r:ℝ)*(12/13) := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
      _ ≤ ∑ r ∈ s, massTerm χ hq hp h r := by
        apply Finset.sum_le_sum
        intro r hr
        exact mul_le_mul_of_nonneg_left (reflected_near _ (hs r hr)) (Nat.cast_nonneg _)
      _ ≤ _ := hm.sum_le_tsum s (fun r _ => massTerm_nonneg χ hq hp h r)
  linarith

-- Charge the outer absolute majorant to the exact same infinite mass.
theorem outer_finite_le
    (hGRH : ∀ r, IsNontrivialZeroL χ r → r.re = 1/2) (h : ℝ)
    (s : Finset (Carrier χ hq hp))
    (hs : ∀ r ∈ s, 1 ≤ |(r:ℂ).im-h|) :
    (∑ r ∈ s, (zeroMultL χ r:ℝ)*(3/((r:ℂ).im-h)^2)) ≤
      (13/4)*mass χ hq hp h := by
  have hm := massTerm_summable χ hq hp hGRH h
  calc
    _ ≤ ∑ r ∈ s, (13/4)*massTerm χ hq hp h r := by
      apply Finset.sum_le_sum
      intro r hr
      unfold massTerm
      have H := mul_le_mul_of_nonneg_left (reflected_outer _ (hs r hr)) (show (0:ℝ) ≤ zeroMultL χ r by positivity)
      convert H using 1 <;> ring
    _ = (13/4)*(∑ r ∈ s, massTerm χ hq hp h r) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (hm.sum_le_tsum s (fun r _ => massTerm_nonneg χ hq hp h r)) (by norm_num)

end Dashi.GRHEPRealMassExact
