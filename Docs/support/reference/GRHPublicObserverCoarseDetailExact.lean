import GRHSignedPublicObserverExact

/-! Coarse/detail dual observation, inspired by #1576
GeometricFourierCoarseFineMaskExact. General finite fibre identity;
the chart is supplied, and a character must actually factor through it.
Classical finite character theory; DASHI source transport only.
No hidden-state reconstruction, factorization or performance claim. -/
noncomputable section
namespace Dashi.GRHDirichletWeightedPrimeExact
open scoped BigOperators

theorem coarse_weighted_sum {α β : Type*} [DecidableEq β]
    (s : Finset α) (p : α → β) (c : α → ℂ) (w : β → ℂ) :
    (∑ a ∈ s, c a * w (p a)) =
      ∑ b ∈ s.image p, (∑ a ∈ s.filter (fun a => p a = b), c a) * w b := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := p) (t := s.image p)
    (fun a ha => Finset.mem_image_of_mem p ha)]
  apply Finset.sum_congr rfl
  intro b hb
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  rw [(Finset.mem_filter.mp ha).2]

theorem factored_character_coefficient {q : ℕ} [NeZero q]
    {β : Type*} [DecidableEq β]
    (s : Finset (ZMod q)) (p : ZMod q → β) (c : ZMod q → ℂ)
    (χ : DirichletCharacter ℂ q) (w : β → ℂ)
    (h : ∀ a ∈ s, χ a⁻¹ = w (p a)) :
    observerCoefficient s c χ =
      ∑ b ∈ s.image p, (∑ a ∈ s.filter (fun a => p a = b), c a) * w b := by
  classical
  calc
    _ = ∑ a ∈ s, c a * w (p a) := by
      unfold observerCoefficient
      apply Finset.sum_congr rfl
      intro a ha
      rw [h a ha]
    _ = _ := coarse_weighted_sum s p c w

-- Fibre-balanced detail is invisible to precisely the factored observer
-- class. It is not generally invisible to a nonfactoring character.
theorem balanced_detail_annihilates_factored_character {q : ℕ} [NeZero q]
    {β : Type*} [DecidableEq β]
    (s : Finset (ZMod q)) (p : ZMod q → β) (c : ZMod q → ℂ)
    (χ : DirichletCharacter ℂ q) (w : β → ℂ)
    (h : ∀ a ∈ s, χ a⁻¹ = w (p a))
    (hz : ∀ b ∈ s.image p, (∑ a ∈ s.filter (fun a => p a = b), c a) = 0) :
    observerCoefficient s c χ = 0 := by
  classical
  rw [factored_character_coefficient s p c χ w h]
  apply Finset.sum_eq_zero
  intro b hb
  rw [hz b hb, zero_mul]

end Dashi.GRHDirichletWeightedPrimeExact
