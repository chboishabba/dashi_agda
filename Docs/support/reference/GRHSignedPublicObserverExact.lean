import GRHDirichletWeightedPrimeExact

/-! Actual signed public residue observer. A linear combination of exact
Dirichlet projections retains its own Fourier coefficients, rather than
paying the sum of separate worst-case pointwise residue bounds.
Original Dirichlet orthogonality: Michael Stoll / Mathlib contributors.
No assertion of a secret-dependent observable, factor acquisition, or clock. -/
noncomputable section
namespace Dashi.GRHDirichletWeightedPrimeExact
open scoped BigOperators

def signedObservation {q : ℕ} [NeZero q] (s : Finset (ZMod q))
    (c : ZMod q → ℂ) (x : ℕ) (w : ℕ → ℂ) : ℂ :=
  ∑ a ∈ s, c a * selectedWeight a x w

def observerCoefficient {q : ℕ} [NeZero q] (s : Finset (ZMod q))
    (c : ZMod q → ℂ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ a ∈ s, c a * χ a⁻¹

theorem signed_projection {q : ℕ} [NeZero q] (s : Finset (ZMod q))
    (c : ZMod q → ℂ) (hs : ∀ a ∈ s, IsUnit a)
    (x : ℕ) (w : ℕ → ℂ) :
    (∑ χ : DirichletCharacter ℂ q, observerCoefficient s c χ * twistedWeight χ x w) =
      (q.totient : ℂ) * signedObservation s c x w := by
  classical
  calc
    _ = ∑ χ : DirichletCharacter ℂ q, ∑ a ∈ s,
        c a * (χ a⁻¹ * twistedWeight χ x w) := by
          apply Finset.sum_congr rfl
          intro χ _
          rw [observerCoefficient, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro a _
          ring
    _ = ∑ a ∈ s, ∑ χ : DirichletCharacter ℂ q,
        c a * (χ a⁻¹ * twistedWeight χ x w) := Finset.sum_comm
    _ = ∑ a ∈ s, c a * ((q.totient : ℂ)*selectedWeight a x w) := by
          apply Finset.sum_congr rfl
          intro a ha
          rw [← Finset.mul_sum, weighted_projection a (hs a ha)]
    _ = _ := by
          unfold signedObservation
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a _
          ring

theorem observer_principal {q : ℕ} [NeZero q] (s : Finset (ZMod q))
    (c : ZMod q → ℂ) (hs : ∀ a ∈ s, IsUnit a) :
    observerCoefficient s c (1 : DirichletCharacter ℂ q) = ∑ a ∈ s, c a := by
  classical
  unfold observerCoefficient
  apply Finset.sum_congr rfl
  intro a ha
  have hai : IsUnit a⁻¹ := by
    obtain ⟨u,rfl⟩ := hs a ha
    rw [ZMod.inv_coe_unit]
    exact (u⁻¹).isUnit
  simp [MulChar.one_apply hai]

-- The exact principal-cancelled signed prime measure on the actual psi.
def signedPrime {q : ℕ} [NeZero q] (s : Finset (ZMod q))
    (c : ZMod q → ℂ) (x : ℕ) : ℂ :=
  ∑ a ∈ s, c a * (psi a x : ℂ)

theorem signed_prime_projection {q : ℕ} [NeZero q] (s : Finset (ZMod q))
    (c : ZMod q → ℂ) (hs : ∀ a ∈ s, IsUnit a) (x : ℕ) :
    (∑ χ : DirichletCharacter ℂ q, observerCoefficient s c χ * charPsi χ x) =
      (q.totient : ℂ) * signedPrime s c x := by
  classical
  calc
    _ = ∑ χ : DirichletCharacter ℂ q, ∑ a ∈ s,
        c a * (χ a⁻¹ * charPsi χ x) := by
          apply Finset.sum_congr rfl
          intro χ _
          rw [observerCoefficient, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro a _
          ring
    _ = ∑ a ∈ s, ∑ χ : DirichletCharacter ℂ q,
        c a * (χ a⁻¹ * charPsi χ x) := Finset.sum_comm
    _ = ∑ a ∈ s, c a * ((q.totient : ℂ)*(psi a x : ℂ)) := by
          apply Finset.sum_congr rfl
          intro a ha
          rw [← Finset.mul_sum]
          exact congrArg (c a * ·) (psi_projection a (hs a ha) x)
    _ = _ := by
          unfold signedPrime
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a _
          ring

theorem signed_prime_error {q : ℕ} [NeZero q] (s : Finset (ZMod q))
    (c : ZMod q → ℂ) (hs : ∀ a ∈ s, IsUnit a) (x : ℕ)
    (E : DirichletCharacter ℂ q → ℝ)
    (hE : ∀ χ, ‖charPsi χ x - principalTerm χ x‖ ≤ E χ) :
    ‖(q.totient : ℂ) * signedPrime s c x -
      (x : ℂ) * (∑ a ∈ s, c a)‖ ≤
      ∑ χ : DirichletCharacter ℂ q, ‖observerCoefficient s c χ‖ * E χ := by
  classical
  have hprincipal : (∑ χ : DirichletCharacter ℂ q,
      observerCoefficient s c χ * principalTerm χ x) =
      (x : ℂ) * (∑ a ∈ s, c a) := by
    simp [principalTerm, mul_ite, observer_principal s c hs, mul_comm]
  have he : (∑ χ : DirichletCharacter ℂ q,
      observerCoefficient s c χ * (charPsi χ x - principalTerm χ x)) =
      (q.totient : ℂ)*signedPrime s c x - (x : ℂ)*(∑ a ∈ s, c a) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [signed_prime_projection s c hs x, hprincipal]
  rw [← he]
  apply le_trans (norm_sum_le _ _)
  apply Finset.sum_le_sum
  intro χ _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hE χ) (norm_nonneg _)

-- An exactly balanced contrast has no principal component at all.
theorem balanced_signed_prime_error {q : ℕ} [NeZero q]
    (s : Finset (ZMod q)) (c : ZMod q → ℂ)
    (hs : ∀ a ∈ s, IsUnit a) (x : ℕ) (hc : (∑ a ∈ s, c a) = 0)
    (E : DirichletCharacter ℂ q → ℝ)
    (hE : ∀ χ, ‖charPsi χ x - principalTerm χ x‖ ≤ E χ) :
    ‖(q.totient : ℂ)*signedPrime s c x‖ ≤
      ∑ χ : DirichletCharacter ℂ q, ‖observerCoefficient s c χ‖ * E χ := by
  simpa [hc] using signed_prime_error s c hs x E hE

end Dashi.GRHDirichletWeightedPrimeExact
