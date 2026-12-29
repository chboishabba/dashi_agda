/-!
Independent scalar accounting and polynomial-model negative controls.
No cryptographic decoder or physical resource estimate.
-/
import Mathlib
namespace DASHI.CryptoResourceModelBoundaryExact

-- A cheaper inner operation does not suffice when all other phases cost
-- more. This iff is for a single fixed, declared additive cost model.
theorem affordable_overhead (before after overhead : ℕ) :
    after + overhead ≤ before ↔
      after ≤ before ∧ overhead ≤ before - after := by omega

theorem paid_improvement (before after overhead net : ℕ)
    (h : before = after + overhead + net) :
    after + overhead ≤ before ∧ before - (after + overhead) = net := by omega

-- Model translation is a separate premise, in both directions.
-- Bounds use arbitrary already supplied comparable resource units.
theorem comparison_with_overhead (a b c d : ℕ)
    (h : a ≤ b + c) (h' : b ≤ a + d) :
    a - b ≤ c ∧ b - a ≤ d := by omega

-- Equal zero predicates do NOT identify the formal polynomial or
-- degree filtration. This is a generic algebraic negative control,
-- not a refutation or validation of the ternary decoding theorem.
open Polynomial in
theorem same_zero_different_degree :
    (∀ x : ℤ, (X : ℤ[X]).eval x = 0 ↔ ((X : ℤ[X])^2).eval x = 0) ∧
    (X : ℤ[X]).natDegree ≠ ((X : ℤ[X])^2).natDegree := by
  constructor
  · intro x
    simp [pow_two, mul_eq_zero]
  · simp

#print axioms affordable_overhead
#print axioms comparison_with_overhead
#print axioms same_zero_different_degree

-- A genuine nilpotent coordinate in a truncated algebra cannot be
-- evaluated at a nonzero point in a domain via a ring homomorphism.
-- This distinguishes literal evaluation from associated-graded arguments.
-- It does not decide the validity of any particular filtered-algebra proof.
theorem nilpotent_maps_to_zero
    {R K : Type*} [CommRing R] [CommRing K] [IsDomain K]
    (f : R →+* K) (x : R) (n : ℕ) (h : x ^ n = 0) :
    f x = 0 := by
  by_contra hn
  have hz : (f x)^n = 0 := by
    rw [← map_pow, h, map_zero]
  exact (pow_ne_zero n hn) hz

theorem nonzero_evaluation_not_truncated
    {R K : Type*} [CommRing R] [CommRing K] [IsDomain K]
    (f : R →+* K) (x : R) (n : ℕ) (h : x ^ n = 0)
    (hne : f x ≠ 0) : False :=
  hne (nilpotent_maps_to_zero f x n h)

-- Compose separately justified translation bounds. No units are
-- converted by these arithmetic lemmas.
theorem directional_excess_trans (x y z a b : ℕ)
    (h₁ : x ≤ y + a) (h₂ : y ≤ z + b) :
    x ≤ z + (a + b) := by omega

theorem bidirectional_excess_trans (x y z a b c d : ℕ)
    (hxy : x ≤ y + a) (hyx : y ≤ x + b)
    (hyz : y ≤ z + c) (hzy : z ≤ y + d) :
    x ≤ z + (a+c) ∧ z ≤ x + (d+b) := by omega

#print axioms nilpotent_maps_to_zero
#print axioms bidirectional_excess_trans


-- A concrete public two-coordinate Fourier/Hadamard support example.
-- The scalar 1/sqrt(2) is irrelevant to the nonzero-support obstruction.
def twoMix (v : Fin 2 → ℚ) : Fin 2 → ℚ :=
  fun i => if i = 0 then v 0 + v 1 else v 0 - v 1

def delta (a : ℚ) : Fin 2 → ℚ :=
  fun i => if i = 0 then a else 0

theorem mix_has_two_nonzero (a : ℚ) (ha : a ≠ 0) :
    ∀ i, twoMix (delta a) i ≠ 0 := by
  intro i
  fin_cases i <;> simpa [twoMix, delta] using ha

theorem permutation_cannot_mix (a : ℚ) (ha : a ≠ 0)
    (p : Equiv.Perm (Fin 2)) :
    (fun i => delta a (p i)) ≠ twoMix (delta a) := by
  intro h
  have h1 := congrFun h (p.symm 1)
  have hz : delta a (p (p.symm 1)) = 0 := by simp [delta]
  exact mix_has_two_nonzero a ha (p.symm 1) (h1.symm.trans hz)

#print axioms permutation_cannot_mix

end DASHI.CryptoResourceModelBoundaryExact
