import Mathlib

/-! P.408: finite mask geometry on the original source.
Theorems concern finite sets and exact dependence only. Wilson conditional
factorization, the source correspondence and the physical rate remain analytic.
-/
namespace DASHI.YM.P408

theorem commonSafeOffset {q : ℕ} (A B : Finset (Fin q))
    (h : A.card + B.card < q) :
    ∃ j : Fin q, j ∉ A ∧ j ∉ B := by
  classical
  by_contra hn
  have hsub : (Finset.univ : Finset (Fin q)) ⊆ A ∪ B := by
    intro j _
    by_cases ha : j ∈ A
    · exact Finset.mem_union.mpr (Or.inl ha)
    · by_cases hb : j ∈ B
      · exact Finset.mem_union.mpr (Or.inr hb)
      · exact False.elim (hn ⟨j, ha, hb⟩)
  have hc := Finset.card_le_card hsub
  simp only [Finset.card_univ, Fintype.card_fin] at hc
  have hu : (A ∪ B).card ≤ A.card + B.card := Finset.card_union_le _ _
  omega

theorem coordinateSafeOffsets {d q : ℕ}
    (A B : Fin d → Finset (Fin q))
    (h : ∀ i, (A i).card + (B i).card < q) :
    ∃ s : Fin d → Fin q, ∀ i, s i ∉ A i ∧ s i ∉ B i := by
  classical
  let s : Fin d → Fin q := fun i =>
    Classical.choose (commonSafeOffset (A i) (B i) (h i))
  exact ⟨s, fun i => Classical.choose_spec
    (commonSafeOffset (A i) (B i) (h i))⟩

theorem unchangedOnSafeSupport {I X Y : Type*} [DecidableEq I]
    (support retained : Finset I) (F : (I → X) → Y)
    (depends : ∀ u v, (∀ i ∈ support, u i = v i) → F u = F v)
    (safe : ∀ i ∈ support, i ∉ retained)
    (u v : I → X) (shift : ∀ i ∉ retained, u i = v i) :
    F u = F v := by
  apply depends
  intro i hi
  exact shift i (safe i hi)

theorem sumUnchangedOnSafeSupports {I X Y J : Type*}
    [DecidableEq I] [AddCommMonoid Y]
    (terms : Finset J) (support : J → Finset I) (retained : Finset I)
    (F : J → (I → X) → Y)
    (depends : ∀ j ∈ terms, ∀ u v,
      (∀ i ∈ support j, u i = v i) → F j u = F j v)
    (safe : ∀ j ∈ terms, ∀ i ∈ support j, i ∉ retained)
    (u v : I → X) (shift : ∀ i ∉ retained, u i = v i) :
    ∑ j ∈ terms, F j u = ∑ j ∈ terms, F j v := by
  apply Finset.sum_congr rfl
  intro j hj
  exact unchangedOnSafeSupport (support j) retained (F j)
    (depends j hj) (safe j hj) u v shift


-- Integer multiples of the physical separator period preserve a fixed
-- smooth mask. The actual smooth construction and mesh guard are analytic.
theorem clockAlignedMask {A : Type*} (f : ℝ → A) (ell : ℝ)
    (hp : ∀ x, f (x + ell) = f x) (n : ℕ) (x : ℝ) :
    f (x + (n : ℝ) * ell) = f x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, hp, ih]

-- Synthesis in the reconstructed positive decrement seminorm: instantiate
-- L with T^(n/2) (I-T)^(1/2) after the admitted ordered limits.
theorem finitePhysicalSynthesis {J E H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (s : Finset J) (v : J → E) (L : E →ₗ[ℂ] H) :
    ‖L (∑ j ∈ s, v j)‖ ≤ ∑ j ∈ s, ‖L (v j)‖ := by
  rw [map_sum]
  exact norm_sum_le _ _

end DASHI.YM.P408
