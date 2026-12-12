import GRHPublicObserverCoarseDetailExact

/-! Literal public character inversion and conductor fibres.
The original finite Dirichlet orthogonality is the only inverse
authority. A complete coefficient family is sufficient for this
finite public measure; this says nothing about affordable acquisition
of coefficients that depend on unknown secrets. -/
noncomputable section
namespace Dashi.GRHDirichletWeightedPrimeExact
open scoped BigOperators

theorem observer_inversion_scaled {q : ℕ} [NeZero q]
    (s : Finset (ZMod q)) (c : ZMod q → ℂ)
    (hs : ∀ b ∈ s, IsUnit b) {a : ZMod q} (ha : a ∈ s) :
    (∑ χ : DirichletCharacter ℂ q, observerCoefficient s c χ * χ a) =
      (q.totient:ℂ)*c a := by
  classical
  calc
    _ = ∑ χ : DirichletCharacter ℂ q, ∑ b ∈ s, c b*(χ b⁻¹*χ a) := by
      apply Finset.sum_congr rfl
      intro χ _
      rw [observerCoefficient,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro b hb
      ring
    _ = ∑ b ∈ s, ∑ χ : DirichletCharacter ℂ q, c b*(χ b⁻¹*χ a) := Finset.sum_comm
    _ = ∑ b ∈ s, c b*(if b=a then (q.totient:ℂ) else 0) := by
      apply Finset.sum_congr rfl
      intro b hb
      rw [← Finset.mul_sum,DirichletCharacter.sum_char_inv_mul_char_eq ℂ (hs b hb) a]
    _ = _ := by
      simp [mul_ite,ha,Finset.sum_ite_eq',mul_comm]

theorem observer_inversion {q : ℕ} [NeZero q]
    (s : Finset (ZMod q)) (c : ZMod q → ℂ)
    (hs : ∀ b ∈ s, IsUnit b) {a : ZMod q} (ha : a ∈ s) :
    (∑ χ : DirichletCharacter ℂ q, observerCoefficient s c χ * χ a) /
      (q.totient:ℂ) = c a := by
  have hφ : (q.totient:ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))).ne'
  rw [observer_inversion_scaled s c hs ha]
  field_simp [hφ]

theorem full_observer_separates {q : ℕ} [NeZero q]
    (s : Finset (ZMod q)) (c d : ZMod q → ℂ)
    (hs : ∀ b ∈ s, IsUnit b)
    (h : ∀ χ : DirichletCharacter ℂ q,
      observerCoefficient s c χ = observerCoefficient s d χ) :
    ∀ a ∈ s, c a = d a := by
  intro a ha
  rw [← observer_inversion s c hs ha,← observer_inversion s d hs ha]
  simp only [h]

theorem primitive_character_coarse {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (a : ZMod q) (ha : IsUnit a) :
    χ a⁻¹ = χ.primitiveCharacter (ZMod.cast a⁻¹ : ZMod χ.conductor) := by
  obtain ⟨u,rfl⟩ := ha
  rw [ZMod.inv_coe_unit]
  have H := DirichletCharacter.changeLevel_eq_cast_of_dvd
    χ.primitiveCharacter χ.conductor_dvd_level u⁻¹
  rw [χ.changeLevel_primitiveCharacter] at H
  exact H

theorem conductor_observer_coefficient {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (s : Finset (ZMod q))
    (c : ZMod q → ℂ) (hs : ∀ a ∈ s, IsUnit a) :
    observerCoefficient s c χ =
      ∑ b ∈ s.image (fun a => (ZMod.cast a⁻¹ : ZMod χ.conductor)),
        (∑ a ∈ s.filter (fun a => (ZMod.cast a⁻¹ : ZMod χ.conductor)=b), c a) *
          χ.primitiveCharacter b := by
  exact factored_character_coefficient s _ c χ _ (fun a ha => primitive_character_coarse χ a (hs a ha))

-- Every retained conductor observable misses a balanced detail on that
-- conductor. Full inversion then forces some *other* character to see
-- a nonzero detail. This is existential separation, not a cheap search.
theorem nonzero_detail_has_observer {q : ℕ} [NeZero q]
    (s : Finset (ZMod q)) (c : ZMod q → ℂ)
    (hs : ∀ a ∈ s, IsUnit a) {a : ZMod q} (ha : a ∈ s) (hc : c a ≠ 0) :
    ∃ χ : DirichletCharacter ℂ q, observerCoefficient s c χ ≠ 0 := by
  classical
  by_contra! h
  apply hc
  rw [← observer_inversion s c hs ha]
  simp [h]

end Dashi.GRHDirichletWeightedPrimeExact
