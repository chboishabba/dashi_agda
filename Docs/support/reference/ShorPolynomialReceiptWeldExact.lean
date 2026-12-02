import Mathlib

/-!
Cut 48. Mathematical receipt boundary for the actual high-to-low native
rational list encoding (Cut 46/47). Reuse Mathlib's existing infinite-field
extensionality and monic remainder uniqueness, rather than re-proving
polynomial division in another arithmetic model. A native receipt must
supply the stated evaluation and length evidence; this Lean theorem is
not an Agda proof or evidence that an arbitrary external receipt is true.
-/
namespace DASHI.ShorPolynomialReceiptWeldExact
open Polynomial
noncomputable section

def encode : List ℚ → ℚ[X]
  | [] => 0
  | a :: as => C a * X ^ as.length + encode as

def evaluate (x : ℚ) : List ℚ → ℚ
  | [] => 0
  | a :: as => a * x ^ as.length + evaluate x as

theorem encode_eval (x : ℚ) (as : List ℚ) :
    (encode as).eval x = evaluate x as := by
  induction as with
  | nil => simp [encode, evaluate]
  | cons a as ih => simp [encode, evaluate, ih]

theorem encode_degree (as : List ℚ) :
    (encode as).degree < (as.length : WithBot ℕ) := by
  induction as with
  | nil => simp [encode]
  | cons a as ih =>
    have h : (encode (a :: as)).degree ≤ (as.length : WithBot ℕ) := by
      change (C a * X ^ as.length + encode as).degree ≤ _
      exact (degree_add_le _ _).trans
        (max_le (degree_C_mul_X_pow_le _ _) ih.le)
    exact h.trans_lt (by simp)

-- All-x rational conservation (the Cut47 invariant) entails a literal
-- polynomial identity, rather than just matching a finite test sample.
theorem identity_of_evaluation (p a q r : List ℚ)
    (h : ∀ x : ℚ, evaluate x p * evaluate x q + evaluate x r = evaluate x a) :
    encode r + encode p * encode q = encode a := by
  apply Polynomial.funext
  intro x
  simpa only [eval_add, eval_mul, encode_eval, add_comm] using h x

-- The exact producer/consumer weld. Degree evidence for the actual
-- modulus is essential: length alone is not enough for untrimmed lists.
theorem receipt_unique (p a q r : List ℚ)
    (hm : (encode p).Monic)
    (hr : (r.length : WithBot ℕ) ≤ (encode p).degree)
    (h : ∀ x : ℚ, evaluate x p * evaluate x q + evaluate x r = evaluate x a) :
    encode a /ₘ encode p = encode q ∧
      encode a %ₘ encode p = encode r :=
  div_modByMonic_unique (encode q) (encode r) hm
    ⟨identity_of_evaluation p a q r h, (encode_degree r).trans_le hr⟩

theorem receipts_same (p a q r q' r' : List ℚ)
    (hm : (encode p).Monic)
    (hr : (r.length : WithBot ℕ) ≤ (encode p).degree)
    (hr' : (r'.length : WithBot ℕ) ≤ (encode p).degree)
    (h : ∀ x : ℚ, evaluate x p * evaluate x q + evaluate x r = evaluate x a)
    (h' : ∀ x : ℚ, evaluate x p * evaluate x q' + evaluate x r' = evaluate x a) :
    encode q = encode q' ∧ encode r = encode r' := by
  have a₁ := receipt_unique p a q r hm hr h
  have a₂ := receipt_unique p a q' r' hm hr' h'
  exact ⟨a₁.1.symm.trans a₂.1, a₁.2.symm.trans a₂.2⟩

-- Explicit congruence for the mathematical remainder carrier.
theorem canonical_product (p a b : ℚ[X]) :
    (a * b) %ₘ p = ((a %ₘ p) * (b %ₘ p)) %ₘ p :=
  mul_modByMonic a b p

theorem canonical_sum (p a b : ℚ[X]) :
    (a + b) %ₘ p = (a %ₘ p) + (b %ₘ p) :=
  add_modByMonic _ _

theorem canonical_idempotent (p a : ℚ[X]) (hm : p.Monic) :
    (a %ₘ p) %ₘ p = a %ₘ p :=
  (modByMonic_eq_self_iff hm).2 (degree_modByMonic_lt _ hm)

theorem root_interpretation (p a : ℚ[X]) (z : ℂ)
    (hz : p.eval₂ (algebraMap ℚ ℂ) z = 0) :
    (a %ₘ p).eval₂ (algebraMap ℚ ℂ) z =
      a.eval₂ (algebraMap ℚ ℂ) z :=
  eval₂_modByMonic_eq_self_of_root hz

-- Reverse solve the divisor recurrence using the existing cyclotomic
-- factorization. A correct monic product of all proper divisors leaves
-- exactly Phi_n. Enumeration correspondence is a native obligation.
theorem proper_product_quotient (n : ℕ) (hn : 0 < n) :
    let p : ℚ[X] := ∏ d ∈ n.divisors.erase n, cyclotomic d ℚ
    (X ^ n - 1 : ℚ[X]) = cyclotomic n ℚ * p := by
  dsimp
  have hmem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_refl n, hn.ne'⟩
  rw [← Finset.mul_prod_erase _ _ hmem]
  exact (prod_cyclotomic_eq_X_pow_sub_one hn ℚ).symm

#print axioms receipt_unique
#print axioms receipts_same
#print axioms proper_product_quotient
end
end DASHI.ShorPolynomialReceiptWeldExact
