import Main
import BachSorenson.Two.Main
import GRHNativePublicCountExact
import GRHRSAPublicExponentExact

/-! External proof consumer: Bach–Sorenson (1996), senamakel formalization.
Use only in the separately materialized, pinned Lean 4.36 environment.
No imported GPL proof source is copied here. The original all-character
authority is used directly; this is not an axiom or an EP error estimate. -/
namespace Dashi.GRHDirectBachSorenson

open Dashi.GRHDirichletWeightedPrimeExact

theorem original_authority : Erdos985.DirichletLNonvanishingRightOfHalf :=
  _root_.LFunction_ne_zero_of_half_lt_re

theorem least_prime : BachSorenson.BachSorensonBound 2 :=
  BachSorenson.bachSorenson_two_of_GRH original_authority

theorem public_count (q a x : ℕ) (hq : 2 ≤ q) (ha : a.Coprime q)
    (hx : 2 * ((q : ℝ) * Real.log q)^2 ≤ (x : ℝ)+1) :
    0 < publicCount q a x := by
  obtain ⟨p,hp,hr,hB⟩ := least_prime q a hq ha
  exact publicCount_of_real_bound q a x p _ hp hr hB hx

-- The bound's q=1 exclusion is real, but the native public count is not empty.
theorem modulus_one (a x : ℕ) (hx : 2 ≤ x) :
    0 < publicCount 1 a x := by
  apply (publicCount_pos_iff 1 a x).mpr
  exact ⟨2,hx,Nat.prime_two,by simp⟩

#print axioms original_authority
#print axioms least_prime
#print axioms public_count
#print axioms modulus_one


-- Direct public arithmetic endpoint. This theorem is not a key generator:
-- in particular the least prime may be small, and no distribution is paid.
theorem public_exponent_compatible (e a b x : ℕ)
    (he : 2 ≤ e) (ha : 1 ≤ a) (hcop : a.Coprime e)
    (hinv : (a-1)*b ≡ 1 [MOD e])
    (hx : 2 * ((e : ℝ) * Real.log e)^2 ≤ (x : ℝ)+1) :
    ∃ p : ℕ, p ≤ x ∧ p.Prime ∧ p % e = a % e ∧ (p-1).Coprime e :=
  exponent_compatible_count_witness e a b x ha hinv
    (public_count e a x he hcop hx)

#print axioms public_exponent_compatible

end Dashi.GRHDirectBachSorenson
