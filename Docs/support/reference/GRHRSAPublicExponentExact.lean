import GRHNativePublicCountExact

/-! RSA public-exponent arithmetic for externally supplied public candidate
classes. The residue-inverse witness is supplied, not obtained from a secret.
No key generation distribution, secret factor recovery, or bit-cost claim. -/
namespace Dashi.GRHDirichletWeightedPrimeExact

-- A single public residue-class inverse certificate covers the entire class.
theorem exponent_compatible_of_class {e a p b : ℕ}
    (ha : 1 ≤ a) (hp : 1 ≤ p)
    (hclass : p ≡ a [MOD e])
    (hinv : (a-1)*b ≡ 1 [MOD e]) :
    (p-1).Coprime e := by
  have hsub : p-1 ≡ a-1 [MOD e] := Nat.ModEq.sub_right hp ha hclass
  exact Nat.coprime_of_mul_modEq_one b ((hsub.mul_right b).trans hinv)

-- Consume the SAME native strict interval count. In particular p is not
-- inferred from a von Mangoldt mass that might contain only prime powers.
theorem public_exponent_interval_witness (e a b lo hi : ℕ)
    (ha : 1 ≤ a) (hinv : (a-1)*b ≡ 1 [MOD e])
    (hcount : publicCount e a lo < publicCount e a hi) :
    ∃ p : ℕ, lo < p ∧ p ≤ hi ∧ p.Prime ∧ p % e = a % e ∧
      (p-1).Coprime e := by
  obtain ⟨p,hlo,hhi,hp,hr⟩ := (publicCount_interval_iff e a lo hi).mp hcount
  exact ⟨p,hlo,hhi,hp,hr,
    exponent_compatible_of_class ha hp.one_lt.le hr hinv⟩

-- Public audit of an already supplied candidate; no assumption of
-- enumeration cost, or inference of keygen randomness.
theorem exponent_compatible_count_witness (e a b x : ℕ)
    (ha : 1 ≤ a) (hinv : (a-1)*b ≡ 1 [MOD e])
    (hcount : 0 < publicCount e a x) :
    ∃ p : ℕ, p ≤ x ∧ p.Prime ∧ p % e = a % e ∧ (p-1).Coprime e := by
  obtain ⟨p,hp,hprime,hr⟩ := (publicCount_pos_iff e a x).mp hcount
  exact ⟨p,hp,hprime,hr,
    exponent_compatible_of_class ha hprime.one_lt.le hr hinv⟩

end Dashi.GRHDirichletWeightedPrimeExact
