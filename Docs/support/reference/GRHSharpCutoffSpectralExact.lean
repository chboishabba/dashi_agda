import GRHSharpCutoffFourierExact
import GRHLocalCountBoundedExact
import Zeta23.ThmE.GammaFactsChiProof
import Zeta23.WeilEF.ZeroSummability

/-! Literal finite zero-family contraction and uniform archimedean density.
Reuses the actual zeta23 ZeroConfig, analytic multiplicities and unit-window
key. Attribution: original Alpöge–Furman / Anthropic zeta23, Apache-2.0;
finite window proof follows Zeta23.Tail.LocalCount.ofWindowCount.
The global quantitative infinite sum is a subsequent obligation. -/
noncomputable section
namespace Dashi.GRHSharpCutoffExact
open Complex Set MeasureTheory Zeta23 Zeta23.ThmE Zeta23.ThmE.GammaChi
open scoped BigOperators

-- Preserve q dependence rather than replacing it by a q-dependent A0.
theorem actual_window_mass_le (Z : ZeroConfig) (t : ℝ)
    (s : Finset Z.carrier)
    (hs : ∀ ρ ∈ s, t < (ρ:ℂ).im ∧ (ρ:ℂ).im ≤ t+1) :
    (∑ ρ ∈ s, (Z.mult ρ : ℝ)) ≤ (Z.N t (t+1) : ℝ) := by
  classical
  have hfin : (Z.window t (t+1)).Finite := Z.finite_window t (t+1)
  unfold ZeroConfig.N
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  have hsub : s.map (Function.Embedding.subtype _) ⊆ hfin.toFinset := by
    intro z hz
    rw [Finset.mem_map] at hz
    obtain ⟨ρ,hρ,rfl⟩ := hz
    rw [Set.Finite.mem_toFinset]
    exact ⟨ρ.2,hs ρ hρ⟩
  have h := Finset.sum_le_sum_of_subset (f := Z.mult) hsub
  rw [Finset.sum_map] at h
  exact_mod_cast h

theorem gammaOf_real_of_line {ρ : ℂ} (h : ρ.re = 1/2) :
    gammaOf ρ = (ρ.im : ℂ) := by
  apply Complex.ext
  · simp [Zeta23.WeilEF.gammaOf_re]
  · simp [Zeta23.WeilEF.gammaOf_im,h]

-- The three branches are retained separately; no loss of the intermediate
-- 1/|t| regime. The key n represents the exact half-open interval (n,n+1].
def windowEnvelope (A B C : ℝ) (n : ℤ) : ℝ :=
  if 1 < |(n:ℝ)| then
    min A (min (B/(|(n:ℝ)|-1)) (C/(|(n:ℝ)|-1)^2))
  else A

theorem windowEnvelope_nonneg {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (n : ℤ) : 0 ≤ windowEnvelope A B C n := by
  unfold windowEnvelope
  split_ifs with h
  · exact le_min hA (le_min
      (div_nonneg hB (by linarith))
      (div_nonneg hC (sq_nonneg _)))
  · exact hA

theorem paperFT_window_bound {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k)
    {L : ℝ} (hL : 0 ≤ L) (hs : ∀ u, k u ≠ 0 → |u| ≤ L)
    (n : ℤ) (t : ℝ) (ht1 : (n:ℝ) < t) (ht2 : t ≤ (n:ℝ)+1) :
    ‖paperFT k (t:ℂ)‖ ≤ windowEnvelope
      (∫ u, ‖k u‖) (∫ u, ‖deriv k u‖) (∫ u, ‖deriv (deriv k) u‖) n := by
  have hc : HasCompactSupport k := Zeta23.hasCompactSupport_of_support_subset_abs hs
  have hki : Integrable k := hk.continuous.integrable_of_hasCompactSupport hc
  have h0 := Zeta23.norm_paperFT_le hki hs (t:ℂ)
  have h1 := norm_paperFT_mul_abs_le (hk.of_le (by norm_num)) hL hs t
  have h2 := Zeta23.norm_paperFT_mul_sq_le hk hs (t:ℂ)
  simp only [Complex.ofReal_im,abs_zero,zero_mul,Real.exp_zero,one_mul,
    Complex.norm_real,Real.norm_eq_abs,sq_abs] at h0 h2
  unfold windowEnvelope
  split_ifs with hn
  · have hd : 0 < |(n:ℝ)|-1 := by linarith
    have hnt : |(n:ℝ)| ≤ |t|+1 := by
      apply abs_le.mpr
      constructor <;> linarith [neg_abs_le t,le_abs_self t]
    have hlower : |(n:ℝ)|-1 ≤ |t| := by linarith
    have hsq : (|(n:ℝ)|-1)^2 ≤ t^2 := by
      calc
        _ ≤ |t|^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hlower)
          (show 0 ≤ |t|+(|(n:ℝ)|-1) by positivity)]
        _ = _ := sq_abs t
    refine le_min h0 (le_min ?_ ?_)
    · apply (le_div_iff₀ hd).2
      exact (mul_le_mul_of_nonneg_left hlower (norm_nonneg _)).trans h1
    · apply (le_div_iff₀ (sq_pos_of_pos hd)).2
      exact (mul_le_mul_of_nonneg_left hsq (norm_nonneg _)).trans h2
  · exact h0

-- A single uniform A0, the original primitive count, actual zero carrier and
-- multiplicity; finite arbitrary subsets, not a fabricated model of zeros.
theorem primitive_finite_zero_window_bound_bounded :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ A₀ ≤ 100 ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
        (hq : 1 < q) (hp : χ.IsPrimitive),
        (∀ ρ, IsNontrivialZeroL χ ρ → ρ.re = 1/2) →
        ∀ (k : ℝ → ℂ) (hk : ContDiff ℝ 2 k)
          (L : ℝ) (hL : 0 ≤ L) (hs : ∀ u, k u ≠ 0 → |u| ≤ L)
          (s : Finset (LZeros (LSeam_of hq hp)).carrier),
          (∑ ρ ∈ s, ‖((LZeros (LSeam_of hq hp)).mult ρ : ℂ) *
            paperFT k (gammaOf ρ)‖) ≤
          ∑ n ∈ s.image (fun ρ => Zeta23.WeilEF.key (ρ:ℂ).im),
            A₀ * Real.log (q*(|(n:ℝ)|+3)) *
              windowEnvelope (∫ u, ‖k u‖) (∫ u, ‖deriv k u‖)
                (∫ u, ‖deriv (deriv k) u‖) n := by
  classical
  obtain ⟨A₀,hA,hcap,hcount⟩ := localCountChi_uniform_bounded
  refine ⟨A₀,hA,hcap,?_⟩
  intro q _ χ hq hp hGRH k hk L hL hs s
  let Z := LZeros (LSeam_of hq hp)
  let κ : Z.carrier → ℤ := fun ρ => Zeta23.WeilEF.key (ρ:ℂ).im
  let E : ℤ → ℝ := windowEnvelope
    (∫ u, ‖k u‖) (∫ u, ‖deriv k u‖) (∫ u, ‖deriv (deriv k) u‖)
  have hE : ∀ n, 0 ≤ E n := fun n =>
    windowEnvelope_nonneg (integral_nonneg (fun u => norm_nonneg _))
      (integral_nonneg (fun u => norm_nonneg _))
      (integral_nonneg (fun u => norm_nonneg _)) n
  change (∑ ρ ∈ s, ‖(Z.mult ρ : ℂ)*paperFT k (gammaOf ρ)‖) ≤
    ∑ n ∈ s.image κ, A₀*Real.log (q*(|(n:ℝ)|+3))*E n
  rw [← Finset.sum_fiberwise_of_maps_to (g := κ) (t := s.image κ)
    (fun ρ hρ => Finset.mem_image_of_mem κ hρ)]
  apply Finset.sum_le_sum
  intro n hn
  have hwin : ∀ ρ ∈ s.filter (fun ρ => κ ρ = n),
      (n:ℝ) < (ρ:ℂ).im ∧ (ρ:ℂ).im ≤ (n:ℝ)+1 := by
    intro ρ hρ
    have hkey := (Finset.mem_filter.mp hρ).2
    rw [← hkey]
    exact ⟨Zeta23.WeilEF.key_lt _, Zeta23.WeilEF.le_key_add_one _⟩
  have hm := actual_window_mass_le Z (n:ℝ) (s.filter (fun ρ => κ ρ = n)) hwin
  have hc := hcount q χ hq hp (n:ℝ)
  have hm' : (∑ ρ ∈ s.filter (fun ρ => κ ρ = n), (Z.mult ρ : ℝ)) ≤
      A₀*Real.log (q*(|(n:ℝ)|+3)) := by
    apply hm.trans
    simpa [Z,LZeros_N] using hc
  calc
    _ ≤ ∑ ρ ∈ s.filter (fun ρ => κ ρ = n), (Z.mult ρ : ℝ)*E n := by
      apply Finset.sum_le_sum
      intro ρ hρ
      have hline : (ρ:ℂ).re = 1/2 := hGRH ρ ρ.2
      rw [gammaOf_real_of_line hline,norm_mul,Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left
        (paperFT_window_bound hk hL hs n (ρ:ℂ).im (hwin ρ hρ).1 (hwin ρ hρ).2)
        (Nat.cast_nonneg _)
    _ = (∑ ρ ∈ s.filter (fun ρ => κ ρ = n), (Z.mult ρ : ℝ))*E n := by
      rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hm' (hE n)

-- Uniform density on the outer real-frequency region directly from the
-- original Gamma theorem, including the q-dependent log (not q-dependent
-- hidden constants). Central interval uses monotonicity separately.
theorem muq_outer_bound {κ q : ℕ} (hκ : κ ≤ 1) (hq : 1 ≤ q)
    (t : ℝ) (ht : 1 ≤ |t|) :
    |muq κ q t| ≤ (Real.log q + Real.log |t| +
      |Real.log (2*Real.pi)| + 20)/(2*Real.pi) := by
  have hqR : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have htR : 0 < |t| := by linarith
  have hpi : 0 < 2*Real.pi := by positivity
  have hqlog : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  have htlog : 0 ≤ Real.log |t| := Real.log_nonneg ht
  have hlog : Real.log (q*|t|/(2*Real.pi)) =
      Real.log q + Real.log |t| - Real.log (2*Real.pi) := by
    rw [Real.log_div (mul_ne_zero hqR.ne' htR.ne') hpi.ne',
      Real.log_mul hqR.ne' htR.ne']
  have hmodel : |(1/(2*Real.pi))*Real.log (q*|t|/(2*Real.pi))| ≤
      (Real.log q+Real.log |t|+|Real.log (2*Real.pi)|)/(2*Real.pi) := by
    rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 1/(2*Real.pi)),hlog]
    have h := abs_sub (Real.log q+Real.log |t|) (Real.log (2*Real.pi))
    rw [abs_of_nonneg (add_nonneg hqlog htlog)] at h
    rw [div_eq_mul_inv,one_div]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hpi.le)
  have hst := muq_stirling_const hκ hq t ht
  have hs : 1 ≤ t^2 := by
    rw [← sq_abs t]
    nlinarith [sq_nonneg (|t|-1)]
  have he : (20/(2*Real.pi))/t^2 ≤ 20/(2*Real.pi) :=
    div_le_self (by positivity) hs
  let m := (1/(2*Real.pi))*Real.log (q*|t|/(2*Real.pi))
  calc
    _ = |(muq κ q t-m)+m| := by congr 1; ring
    _ ≤ |muq κ q t-m|+|m| := abs_add _ _
    _ ≤ 20/(2*Real.pi)+(Real.log q+Real.log |t|+|Real.log (2*Real.pi)|)/(2*Real.pi) :=
      add_le_add (hst.trans he) hmodel
    _ = _ := by ring



-- Inner Gamma interval. The lower bound at zero and the actual monotone
-- even density reduce the entire core to the already owned endpoint 1.
theorem muq_core_bound {κ q : ℕ} (hκ : κ ≤ 1) (hq : 1 ≤ q)
    (t : ℝ) (ht : |t| ≤ 1) :
    |muq κ q t| ≤ 1 + (Real.log q +
      |Real.log (2*Real.pi)| + 20)/(2*Real.pi) := by
  have he : muq κ q t = muq κ q |t| := by
    rcases le_or_gt 0 t with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, GammaChi.muq_even hκ]
  have hlo : (-1:ℝ) ≤ muq κ q t :=
    (GammaChi.neg_one_lt_muq_zero hκ hq).le.trans (GammaChi.muq_zero_le hκ t)
  have hhi : muq κ q t ≤ muq κ q 1 := by
    rw [he]
    exact GammaChi.muq_monotoneOn hκ (Set.mem_Ici.mpr (abs_nonneg t))
      (Set.mem_Ici.mpr (by norm_num)) ht
  have h1 := muq_outer_bound hκ hq 1 (by norm_num)
  simp only [abs_one, Real.log_one, add_zero] at h1
  have hqlog : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  have hB : 0 ≤ (Real.log q+|Real.log (2*Real.pi)|+20)/(2*Real.pi) := by positivity
  apply abs_le.mpr
  constructor
  · linarith
  · linarith [hhi.trans ((le_abs_self _).trans h1)]

-- A single logarithmic majorant covers the actual density on all ℝ.
theorem muq_global_log_bound {κ q : ℕ} (hκ : κ ≤ 1) (hq : 1 ≤ q)
    (t : ℝ) :
    |muq κ q t| ≤ (Real.log q + |Real.log (2*Real.pi)| + 20 +
      2*Real.pi + Real.log (max 1 |t|))/(2*Real.pi) := by
  have hp : 0 < 2*Real.pi := by positivity
  by_cases ht : |t| ≤ 1
  · rw [max_eq_left ht, Real.log_one, add_zero]
    have h := muq_core_bound hκ hq t ht
    convert h using 1
    field_simp [hp.ne'] <;> ring
  · have h : 1 ≤ |t| := by linarith
    rw [max_eq_right h]
    apply (muq_outer_bound hκ hq t h).trans
    apply (div_le_div_iff_of_pos_right hp).2
    linarith


-- Preserve the previous unbounded-existential interface.
theorem primitive_finite_zero_window_bound :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
        (hq : 1 < q) (hp : χ.IsPrimitive),
        (∀ ρ, IsNontrivialZeroL χ ρ → ρ.re = 1/2) →
        ∀ (k : ℝ → ℂ) (hk : ContDiff ℝ 2 k)
          (L : ℝ) (hL : 0 ≤ L) (hs : ∀ u, k u ≠ 0 → |u| ≤ L)
          (s : Finset (LZeros (LSeam_of hq hp)).carrier),
          (∑ ρ ∈ s, ‖((LZeros (LSeam_of hq hp)).mult ρ : ℂ) *
            paperFT k (gammaOf ρ)‖) ≤
          ∑ n ∈ s.image (fun ρ => Zeta23.WeilEF.key (ρ:ℂ).im),
            A₀ * Real.log (q*(|(n:ℝ)|+3)) *
              windowEnvelope (∫ u, ‖k u‖) (∫ u, ‖deriv k u‖)
                (∫ u, ‖deriv (deriv k) u‖) n := by
  obtain ⟨A₀,hA,_,h⟩ := primitive_finite_zero_window_bound_bounded
  exact ⟨A₀,hA,h⟩

end Dashi.GRHSharpCutoffExact
