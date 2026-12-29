import GRHSharpCutoffGammaIntegralExact
import GRHSharpCutoffRadixShellExact
import GRHSharpCutoffGlobalNormExact

/-! The actual primitive sharp sum under the original zero-location
hypothesis. Compose the original Weil identity, the sharp cutoff error,
the arbitrary-radix zero budget and the actual Gamma integral bound.
No principal/conductor-one estimate or EP constant is inferred here.
Original zeta23 attribution retained (Alpöge–Furman / Anthropic);
DASHI owns this explicit quantitative composition. -/
noncomputable section
namespace Dashi.GRHSharpCutoffExact
open MeasureTheory Set Complex Zeta23 Zeta23.ThmE
open scoped BigOperators ArithmeticFunction

def primitiveSharpBudget (A₀ : ℝ) (q x h b J : ℕ) (A B C T : ℝ) : ℝ :=
  (h:ℝ)*Real.log (x+h : ℕ) +
    A₀*radixTotalBudget b q J A B C +
    2*gammaHalfBudget (gammaLogConstant q) A B C T

-- The remaining positive constants are linear in the three true norms.
theorem gammaHalfBudget_mono {D A B C A' B' C' T : ℝ}
    (hD : 0 ≤ D) (hT : 1 ≤ T)
    (ha : A ≤ A') (hb : B ≤ B') (hc : C ≤ C') :
    gammaHalfBudget D A B C T ≤ gammaHalfBudget D A' B' C' T := by
  have hl := Real.log_nonneg hT
  have hT0 : 0 < T := by linarith
  have hp : 0 < 2*Real.pi := by positivity
  have h1 : 0 ≤ D*Real.log T+(Real.log T)^2/2 := by positivity
  have h2 : 0 ≤ (D+Real.log T+1)/T := by positivity
  unfold gammaHalfBudget
  apply (div_le_div_iff_of_pos_right hp).2
  simp only [mul_div_assoc]
  exact add_le_add
    (add_le_add (mul_le_mul_of_nonneg_right ha hD)
      (mul_le_mul_of_nonneg_right hb h1))
    (mul_le_mul_of_nonneg_right hc h2)

theorem radixTotalBudget_mono {b q J : ℕ} {A B C A' B' C' : ℝ}
    (hb : 2 ≤ b) (hq : 1 ≤ q)
    (ha : A ≤ A') (hB : B ≤ B') (hc : C ≤ C') :
    radixTotalBudget b q J A B C ≤ radixTotalBudget b q J A' B' C' := by
  have hbR : (1:ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have hqR : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hb0 : 0 ≤ (b:ℝ)-1 := by linarith
  have hb1 : 0 < (b:ℝ)-1 := by linarith
  have h0 : 0 ≤ Real.log (4*(q:ℝ)) := Real.log_nonneg (by linarith)
  have hL := radixLog_nonneg hb hq J
  have hlog : 0 ≤ Real.log ((q:ℝ)*((b:ℝ)+3)) :=
    Real.log_nonneg (by nlinarith)
  have hc0 := Real.log_nonneg hbR.le
  have hR : 0 ≤ radixRemainder (b:ℝ)
      (Real.log ((q:ℝ)*((b:ℝ)+3))) (Real.log b) J := by
    unfold radixRemainder
    positivity
  unfold radixTotalBudget
  exact add_le_add
    (add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by norm_num)) h0)
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hB (by positivity)) (Nat.cast_nonneg _)) hL))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by positivity)) hR)

theorem primitiveSharpBudget_mono {A₀ : ℝ} {q x h b J : ℕ}
    {A B C A' B' C' T : ℝ}
    (hA₀ : 0 ≤ A₀) (hb : 2 ≤ b) (hq : 1 ≤ q) (hT : 1 ≤ T)
    (ha : A ≤ A') (hB : B ≤ B') (hc : C ≤ C') :
    primitiveSharpBudget A₀ q x h b J A B C T ≤
      primitiveSharpBudget A₀ q x h b J A' B' C' T := by
  unfold primitiveSharpBudget
  exact add_le_add (add_le_add_left
    (mul_le_mul_of_nonneg_left (radixTotalBudget_mono hb hq ha hB hc) hA₀) _)
    (mul_le_mul_of_nonneg_left
      (gammaHalfBudget_mono (gammaLogConstant_nonneg hq) hT ha hB hc) (by norm_num))

-- Both analytical terms act on the exact same k and zero family.
theorem primitive_sharp_budget_bounded :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ A₀ ≤ 100 ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
        (hq : 1 < q) (hp : χ.IsPrimitive),
        (∀ ρ, IsNontrivialZeroL χ ρ → ρ.re = 1/2) →
        ∀ (x h b J : ℕ), 0 < h → 2 ≤ b →
          ∀ (T : ℝ), 1 ≤ T →
          ‖sharp (twistedCoeff χ) x‖ ≤
            primitiveSharpBudget A₀ q x h b J
              (∫ u, ‖cutoffTest x h u‖)
              (∫ u, ‖deriv (cutoffTest x h) u‖)
              (∫ u, ‖deriv (deriv (cutoffTest x h)) u‖) T := by
  classical
  obtain ⟨A₀,hA₀,hcap,hzero⟩ := primitive_infinite_zero_radix_bounded
  refine ⟨A₀,hA₀,hcap,?_⟩
  intro q _ χ hq hp hGRH x h b J hh hb T hT
  have hhR : (0:ℝ) < h := by exact_mod_cast hh
  have hxR : (0:ℝ) < (x:ℝ)+h := by positivity
  let L := Real.log ((x:ℝ)+h)
  have hL : 0 ≤ L := Real.log_nonneg
    (by exact_mod_cast (show 1 ≤ x+h by omega))
  have hs : ∀ u, cutoffTest x h u ≠ 0 → |u| ≤ L := by
    intro u hu
    have H := cutoffTest_support hhR hxR hu
    rw [abs_of_nonneg H.1]
    exact H.2
  have hκ : parity χ ≤ 1 := by unfold parity; split_ifs <;> omega
  have hZ := hzero q χ hq hp hGRH (cutoffTest x h)
    (cutoffTest_contDiff x h) L hL hs b J hb
  have hG := cutoffGamma_integral_budget (x := x) (h := h)
    hκ (by omega : 1 ≤ q) hh T hT
  have he := primitive_sharp_error χ hq hp x h hh
  let Z : ℂ := ∑' ρ : (LZeros (LSeam_of hq hp)).carrier,
    ((LZeros (LSeam_of hq hp)).mult ρ : ℂ) *
      paperFT (cutoffTest x h) (gammaOf ρ)
  let G := cutoffGamma (parity χ) q x h
  let S := sharp (twistedCoeff χ) x
  have he' : ‖S-(G-Z)‖ ≤ (h:ℝ)*Real.log (x+h : ℕ) := he
  have hZ' : ‖Z‖ ≤ A₀*radixTotalBudget b q J
    (∫ u, ‖cutoffTest x h u‖) (∫ u, ‖deriv (cutoffTest x h) u‖)
    (∫ u, ‖deriv (deriv (cutoffTest x h)) u‖) := hZ
  have hG' : ‖G‖ ≤ 2*gammaHalfBudget (gammaLogConstant q)
    (∫ u, ‖cutoffTest x h u‖) (∫ u, ‖deriv (cutoffTest x h) u‖)
    (∫ u, ‖deriv (deriv (cutoffTest x h)) u‖) T := hG
  change ‖S‖ ≤ _
  have ht : S = (S-(G-Z))+(G-Z) := by ring
  calc
    ‖S‖ = ‖(S-(G-Z))+(G-Z)‖ := congrArg norm ht
    _ ≤ ‖S-(G-Z)‖+‖G-Z‖ := norm_add_le _ _
    _ ≤ ‖S-(G-Z)‖+(‖G‖+‖Z‖) :=
      add_le_add_left (norm_sub_le _ _) _
    _ ≤ _ := by
      unfold primitiveSharpBudget
      linarith

-- Full explicit primitive estimate, with the earlier actual cutoff
-- derivative constants and freely selected radix/depth. Choose T=sqrt x.
theorem primitive_sharp_scaled_budget_bounded :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ A₀ ≤ 100 ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
        (hq : 1 < q) (hp : χ.IsPrimitive),
        (∀ ρ, IsNontrivialZeroL χ ρ → ρ.re = 1/2) →
        ∀ (x h b J : ℕ), 2 ≤ x → Real.sqrt x ≤ (h:ℝ) → h ≤ x → 2 ≤ b →
          ‖sharp (twistedCoeff χ) x‖ ≤
            primitiveSharpBudget A₀ q x h b J
              (3*Real.sqrt x) (5*Real.sqrt x) (30*(x:ℝ)) (Real.sqrt x) := by
  obtain ⟨A₀,hA₀,hcap,hsharp⟩ := primitive_sharp_budget_bounded
  refine ⟨A₀,hA₀,hcap,?_⟩
  intro q _ χ hq hp hGRH x h b J hx hhlo hhhi hb
  have hxR : (2:ℝ) ≤ x := by exact_mod_cast hx
  have hhR : (h:ℝ) ≤ x := by exact_mod_cast hhhi
  have hx0 : (0:ℝ) < x := by linarith
  have hs : 1 ≤ Real.sqrt (x:ℝ) := by
    have hs0 := Real.sqrt_nonneg (x:ℝ)
    have hs2 := Real.sq_sqrt hx0.le
    by_contra hn
    push_neg at hn
    nlinarith [mul_nonneg hs0 (show 0 ≤ 1-Real.sqrt (x:ℝ) by linarith)]
  have hh0 : (0:ℝ) < h := (Real.sqrt_pos.2 hx0).trans_le hhlo
  have hh : 0 < h := by exact_mod_cast hh0
  obtain ⟨h0,h1,h2⟩ := cutoff_global_scaled_norms hxR hhlo hhR
  exact (hsharp q χ hq hp hGRH x h b J hh hb _ hs).trans
    (primitiveSharpBudget_mono (by linarith) hb (by omega) hs h0 h1 h2)


-- Preserve the previous unbounded-existential interface.
theorem primitive_sharp_budget :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
        (hq : 1 < q) (hp : χ.IsPrimitive),
        (∀ ρ, IsNontrivialZeroL χ ρ → ρ.re = 1/2) →
        ∀ (x h b J : ℕ), 0 < h → 2 ≤ b →
          ∀ (T : ℝ), 1 ≤ T →
          ‖sharp (twistedCoeff χ) x‖ ≤
            primitiveSharpBudget A₀ q x h b J
              (∫ u, ‖cutoffTest x h u‖)
              (∫ u, ‖deriv (cutoffTest x h) u‖)
              (∫ u, ‖deriv (deriv (cutoffTest x h)) u‖) T := by
  obtain ⟨A₀,hA,_,h⟩ := primitive_sharp_budget_bounded
  exact ⟨A₀,hA,h⟩

theorem primitive_sharp_scaled_budget :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
        (hq : 1 < q) (hp : χ.IsPrimitive),
        (∀ ρ, IsNontrivialZeroL χ ρ → ρ.re = 1/2) →
        ∀ (x h b J : ℕ), 2 ≤ x → Real.sqrt x ≤ (h:ℝ) → h ≤ x → 2 ≤ b →
          ‖sharp (twistedCoeff χ) x‖ ≤
            primitiveSharpBudget A₀ q x h b J
              (3*Real.sqrt x) (5*Real.sqrt x) (30*(x:ℝ)) (Real.sqrt x) := by
  obtain ⟨A₀,hA,_,h⟩ := primitive_sharp_scaled_budget_bounded
  exact ⟨A₀,hA,h⟩

end Dashi.GRHSharpCutoffExact
