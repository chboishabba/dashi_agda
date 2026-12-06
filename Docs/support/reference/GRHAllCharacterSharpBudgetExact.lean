import GRHSharpPrimitiveBudgetExact
import GRHDirichletWeightedPrimeExact

/-! All-character sharp estimate, retaining literal Mathlib conductor and
prime-power correction. The original Schoenfeld proposition is an explicit
input: the isolated 4.36 proof must not be silently imported into the
zeta23 toolchain. Attribution Schoenfeld, original zeta23 authors and
Mathlib contributors; DASHI owns this composition. -/
noncomputable section
namespace Dashi.GRHAllCharacterSharpBudgetExact
open MeasureTheory Complex Zeta23 Zeta23.ThmE
open Dashi.GRHSharpCutoffExact Dashi.GRHDirichletWeightedPrimeExact
open scoped BigOperators ArithmeticFunction

def smoothingWidth (x : ℕ) : ℕ := x.sqrt+1
def spectralDepth (b x : ℕ) : ℕ := Nat.log b (smoothingWidth x)+1

theorem smoothingWidth_spec {x : ℕ} (hx : 2 ≤ x) :
    Real.sqrt (x:ℝ) ≤ (smoothingWidth x:ℝ) ∧
    smoothingWidth x ≤ x ∧
    (smoothingWidth x:ℝ) ≤ Real.sqrt (x:ℝ)+1 := by
  have hxR : 0 ≤ (x:ℝ) := by positivity
  have h0 := Real.sqrt_nonneg (x:ℝ)
  have hs := Real.sq_sqrt hxR
  have hl : (x.sqrt:ℝ)^2 ≤ (x:ℝ) := by exact_mod_cast Nat.sqrt_le' x
  have hu : (x:ℝ) < ((x.sqrt:ℝ)+1)^2 := by exact_mod_cast Nat.lt_succ_sqrt' x
  have hlow : (x.sqrt:ℝ) ≤ Real.sqrt (x:ℝ) := by
    by_contra! H
    nlinarith [mul_pos (sub_pos.mpr H)
      (show 0 < (x.sqrt:ℝ)+Real.sqrt (x:ℝ) by linarith)]
  have hhigh : Real.sqrt (x:ℝ) ≤ (x.sqrt:ℝ)+1 := by
    by_contra! H
    nlinarith [mul_pos (sub_pos.mpr H)
      (show 0 < Real.sqrt (x:ℝ)+(x.sqrt:ℝ)+1 by positivity)]
  unfold smoothingWidth
  push_cast
  exact ⟨hhigh, by have := Nat.sqrt_lt_self (show 1 < x by omega); omega,
    by linarith⟩

theorem spectralDepth_spec {b x : ℕ} (hb : 2 ≤ b) :
    smoothingWidth x < b^spectralDepth b x ∧
    b^spectralDepth b x ≤ b*smoothingWidth x := by
  unfold spectralDepth
  constructor
  · exact Nat.lt_pow_succ_log_self (by omega) _
  · have hp := Nat.pow_log_le_self b (show smoothingWidth x ≠ 0 by
      unfold smoothingWidth; omega)
    rw [pow_succ,mul_comm]
    exact Nat.mul_le_mul_left b hp

def chosenPrimitiveBudget (A₀ : ℝ) (b q x : ℕ) : ℝ :=
  primitiveSharpBudget A₀ q x (smoothingWidth x) b (spectralDepth b x)
    (3*Real.sqrt x) (5*Real.sqrt x) (30*(x:ℝ)) (Real.sqrt x)

theorem chosen_primitive_estimate_bounded :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ A₀ ≤ 100 ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
        (hq : 1 < q) (hp : χ.IsPrimitive),
        (∀ ρ, IsNontrivialZeroL χ ρ → ρ.re = 1/2) →
        ∀ (b x : ℕ), 2 ≤ b → 2 ≤ x →
          ‖sharp (twistedCoeff χ) x‖ ≤ chosenPrimitiveBudget A₀ b q x := by
  obtain ⟨A₀,hA,hcap,hp⟩ := primitive_sharp_scaled_budget_bounded
  refine ⟨A₀,hA,hcap,?_⟩
  intro q _ χ hq hprim hz b x hb hx
  obtain ⟨hl,hu,_⟩ := smoothingWidth_spec hx
  exact hp q χ hq hprim hz x (smoothingWidth x) b (spectralDepth b x)
    hx hl hu hb

-- The source cutoff is the literal finite prime sum, not merely an
-- asymptotic comparison of two separately defined functions.
theorem sharp_eq_charPsi {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (x : ℕ) :
    sharp (twistedCoeff χ) x = charPsi χ x := rfl

theorem primitivePsi_eq_sharp {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (x : ℕ) :
    letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero (NeZero.ne q)⟩
    primitivePsi χ x = sharp (twistedCoeff χ.primitiveCharacter) x := rfl

private theorem level_one_value {d : ℕ} (hd : d = 1)
    (χ : DirichletCharacter ℂ d) (n : ℕ) : χ (n : ZMod d) = 1 := by
  subst d
  have he : (n : ZMod 1) = 1 := Subsingleton.elim _ _
  rw [he,map_one]

theorem primitivePsi_conductor_one {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (x : ℕ) (hd : χ.conductor = 1) :
    primitivePsi χ x = (Chebyshev.psi (x:ℝ) : ℂ) := by
  unfold primitivePsi
  rw [Chebyshev.psi_eq_sum_Icc]
  simp only [Nat.floor_natCast]
  have he : Finset.Icc 0 x = Finset.range (x+1) := by
    ext n
    simp only [Finset.mem_Icc,Finset.mem_range,Nat.zero_le,true_and]
    omega
  rw [he]
  push_cast
  apply Finset.sum_congr rfl
  intro n hn
  rw [level_one_value hd χ.primitiveCharacter n,mul_one]

-- Exact original Schoenfeld threshold, with a small-range unconditional
-- fallback. This input is a proposition about the actual Chebyshev.psi.
def PrincipalSource : Prop :=
  ∀ t : ℝ, 73.2 ≤ t →
    |Chebyshev.psi t-t| < (1/(8*Real.pi))*(Real.sqrt t*(Real.log t)^2)

def principalBudget (x : ℕ) : ℝ :=
  if 74 ≤ x then (1/(8*Real.pi))*(Real.sqrt x*(Real.log x)^2)
  else (Real.log 4+5)*(x:ℝ)

theorem principalBudget_bound (hs : PrincipalSource) (x : ℕ) :
    |Chebyshev.psi (x:ℝ)-(x:ℝ)| ≤ principalBudget x := by
  unfold principalBudget
  split_ifs with hx
  · have H : (74:ℝ) ≤ x := by exact_mod_cast hx
    exact (hs x (by linarith)).le
  · have h0 := Chebyshev.psi_nonneg (x:ℝ)
    have h1 := Chebyshev.psi_le_const_mul_self (show (0:ℝ) ≤ x by positivity)
    have h := abs_sub (Chebyshev.psi (x:ℝ)) (x:ℝ)
    rw [abs_of_nonneg h0,abs_of_nonneg (show (0:ℝ) ≤ x by positivity)] at h
    calc
      _ ≤ Chebyshev.psi (x:ℝ)+(x:ℝ) := h
      _ ≤ (Real.log 4+4)*(x:ℝ)+(x:ℝ) := by linarith
      _ = _ := by ring

def exactMissingBudget (q x : ℕ) : ℝ :=
  ∑ p ∈ q.primeFactors, (Nat.log p x : ℝ)*Real.log p

theorem primitive_difference_exact_budget {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {x : ℕ} (hx : 1 ≤ x) :
    ‖primitivePsi χ x-charPsi χ x‖ ≤ exactMissingBudget q x := by
  unfold exactMissingBudget
  rw [← missing_mass_exact hx]
  exact primitive_difference_norm χ x

def allCharacterBudget {q : ℕ} [NeZero q]
    (A₀ : ℝ) (b x : ℕ) (χ : DirichletCharacter ℂ q) : ℝ :=
  (if χ.conductor = 1 then principalBudget x
    else chosenPrimitiveBudget A₀ b χ.conductor x) + exactMissingBudget q x

-- All primitive nontrivial-zero line claims are explicit inputs.
-- Principal and nonprincipal characters use disjoint branches.
theorem all_character_sharp_estimate_bounded (hs : PrincipalSource) :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ A₀ ≤ 100 ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
        (hGRH : ∀ (d : ℕ) [NeZero d] (η : DirichletCharacter ℂ d),
          η.IsPrimitive → ∀ ρ, IsNontrivialZeroL η ρ → ρ.re = 1/2)
        (b x : ℕ), 2 ≤ b → 2 ≤ x →
        ‖charPsi χ x-principalTerm χ x‖ ≤ allCharacterBudget A₀ b x χ := by
  classical
  obtain ⟨A₀,hA,hcap,hprim⟩ := chosen_primitive_estimate_bounded
  refine ⟨A₀,hA,hcap,?_⟩
  intro q _ χ hGRH b x hb hx
  have hcorr := primitive_difference_exact_budget χ (show 1 ≤ x by omega)
  letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero (NeZero.ne q)⟩
  have hprimitive :
      ‖primitivePsi χ x-principalTerm χ x‖ ≤
        if χ.conductor = 1 then principalBudget x
        else chosenPrimitiveBudget A₀ b χ.conductor x := by
    by_cases hd : χ.conductor = 1
    · have he := (DirichletCharacter.eq_one_iff_conductor_eq_one
        (χ := χ) (NeZero.ne q)).2 hd
      rw [if_pos hd,primitivePsi_conductor_one χ x hd,principalTerm,if_pos he,
        ← Complex.ofReal_natCast,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      exact principalBudget_bound hs x
    · have he : χ ≠ 1 := fun h =>
        hd ((DirichletCharacter.eq_one_iff_conductor_eq_one
          (χ := χ) (NeZero.ne q)).1 h)
      have hd' : 1 < χ.conductor := by
        have hne := χ.conductor_ne_zero (NeZero.ne q)
        omega
      rw [if_neg hd,principalTerm,if_neg he,sub_zero,primitivePsi_eq_sharp]
      exact hprim χ.conductor χ.primitiveCharacter hd' χ.primitiveCharacter_isPrimitive
        (hGRH _ _ χ.primitiveCharacter_isPrimitive) b x hb hx
  have he : charPsi χ x-principalTerm χ x =
      (charPsi χ x-primitivePsi χ x)+(primitivePsi χ x-principalTerm χ x) := by ring
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_sub_rev (charPsi χ x) (primitivePsi χ x)]
  unfold allCharacterBudget
  linarith

theorem progression_sharp_estimate_bounded (hs : PrincipalSource) :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ A₀ ≤ 100 ∧
      ∀ (q : ℕ) [NeZero q] (a : ZMod q) (ha : IsUnit a)
        (hGRH : ∀ (d : ℕ) [NeZero d] (η : DirichletCharacter ℂ d),
          η.IsPrimitive → ∀ ρ, IsNontrivialZeroL η ρ → ρ.re = 1/2)
        (b x : ℕ), 2 ≤ b → 2 ≤ x →
        |psi a x-(x:ℝ)/(q.totient:ℝ)| ≤
          (∑ χ : DirichletCharacter ℂ q, allCharacterBudget A₀ b x χ)/(q.totient:ℝ) := by
  obtain ⟨A₀,hA,hcap,hchar⟩ := all_character_sharp_estimate_bounded hs
  exact ⟨A₀,hA,hcap,fun q _ a ha hz b x hb hx =>
    character_error_assembly a ha x (allCharacterBudget A₀ b x)
      (fun χ => hchar q χ hz b x hb hx)⟩

theorem public_count_of_sharp_budget_bounded (hs : PrincipalSource) :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ A₀ ≤ 100 ∧
      ∀ (q a x b : ℕ) [NeZero q]
        (ha : IsUnit (a : ZMod q))
        (hGRH : ∀ (d : ℕ) [NeZero d] (η : DirichletCharacter ℂ d),
          η.IsPrimitive → ∀ ρ, IsNontrivialZeroL η ρ → ρ.re = 1/2),
        2 ≤ b → 2 ≤ x →
        (∑ χ : DirichletCharacter ℂ q, allCharacterBudget A₀ b x χ)/(q.totient:ℝ)
          + Real.sqrt (x:ℝ)*Real.log x < (x:ℝ)/(q.totient:ℝ) →
        0 < Dashi.GRHDirichletWeightedPrimeExact.publicCount q a x := by
  obtain ⟨A₀,hA,hcap,hprog⟩ := progression_sharp_estimate_bounded hs
  refine ⟨A₀,hA,hcap,?_⟩
  intro q a x b _ ha hz hb hx hm
  exact publicCount_pos_of_margin q a x (by omega) _
    (hprog q (a:ZMod q) ha hz b x hb hx) hm


-- Preserve the previous unbounded-existential interface.
theorem chosen_primitive_estimate :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
        (hq : 1 < q) (hp : χ.IsPrimitive),
        (∀ ρ, IsNontrivialZeroL χ ρ → ρ.re = 1/2) →
        ∀ (b x : ℕ), 2 ≤ b → 2 ≤ x →
          ‖sharp (twistedCoeff χ) x‖ ≤ chosenPrimitiveBudget A₀ b q x := by
  obtain ⟨A₀,hA,_,h⟩ := chosen_primitive_estimate_bounded
  exact ⟨A₀,hA,h⟩

theorem all_character_sharp_estimate (hs : PrincipalSource) :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
        (hGRH : ∀ (d : ℕ) [NeZero d] (η : DirichletCharacter ℂ d),
          η.IsPrimitive → ∀ ρ, IsNontrivialZeroL η ρ → ρ.re = 1/2)
        (b x : ℕ), 2 ≤ b → 2 ≤ x →
        ‖charPsi χ x-principalTerm χ x‖ ≤ allCharacterBudget A₀ b x χ := by
  obtain ⟨A₀,hA,_,h⟩ := all_character_sharp_estimate_bounded hs
  exact ⟨A₀,hA,h⟩

theorem progression_sharp_estimate (hs : PrincipalSource) :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧
      ∀ (q : ℕ) [NeZero q] (a : ZMod q) (ha : IsUnit a)
        (hGRH : ∀ (d : ℕ) [NeZero d] (η : DirichletCharacter ℂ d),
          η.IsPrimitive → ∀ ρ, IsNontrivialZeroL η ρ → ρ.re = 1/2)
        (b x : ℕ), 2 ≤ b → 2 ≤ x →
        |psi a x-(x:ℝ)/(q.totient:ℝ)| ≤
          (∑ χ : DirichletCharacter ℂ q, allCharacterBudget A₀ b x χ)/(q.totient:ℝ) := by
  obtain ⟨A₀,hA,_,h⟩ := progression_sharp_estimate_bounded hs
  exact ⟨A₀,hA,h⟩

theorem public_count_of_sharp_budget (hs : PrincipalSource) :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧
      ∀ (q a x b : ℕ) [NeZero q]
        (ha : IsUnit (a : ZMod q))
        (hGRH : ∀ (d : ℕ) [NeZero d] (η : DirichletCharacter ℂ d),
          η.IsPrimitive → ∀ ρ, IsNontrivialZeroL η ρ → ρ.re = 1/2),
        2 ≤ b → 2 ≤ x →
        (∑ χ : DirichletCharacter ℂ q, allCharacterBudget A₀ b x χ)/(q.totient:ℝ)
          + Real.sqrt (x:ℝ)*Real.log x < (x:ℝ)/(q.totient:ℝ) →
        0 < Dashi.GRHDirichletWeightedPrimeExact.publicCount q a x := by
  obtain ⟨A₀,hA,_,h⟩ := public_count_of_sharp_budget_bounded hs
  exact ⟨A₀,hA,h⟩

end Dashi.GRHAllCharacterSharpBudgetExact
