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


-- Literal high-to-low list canonicality, not only equality of quotient
-- classes. Internal zero coefficients remain meaningful.
def Trimmed : List ℚ → Prop
  | [] => True
  | a :: _ => a ≠ 0

theorem encode_cons_degree (a : ℚ) (as : List ℚ) (ha : a ≠ 0) :
    (encode (a :: as)).degree = (as.length : WithBot ℕ) := by
  change (C a * X ^ as.length + encode as).degree = _
  have hd := degree_C_mul_X_pow as.length ha
  rw [degree_add_eq_left_of_degree_lt (show (encode as).degree <
      (C a * X ^ as.length).degree by rw [hd]; exact encode_degree as), hd]

theorem encode_cons_head (a : ℚ) (as : List ℚ) :
    (encode (a :: as)).coeff as.length = a := by
  change (C a * X ^ as.length + encode as).coeff as.length = a
  rw [coeff_add, coeff_C_mul_X_pow, if_pos rfl,
    coeff_eq_zero_of_degree_lt (encode_degree as), add_zero]

theorem encode_fixed_length (as bs : List ℚ) (hl : as.length = bs.length)
    (he : encode as = encode bs) : as = bs := by
  induction as generalizing bs with
  | nil => cases bs <;> simp_all
  | cons a as ih =>
    cases bs with
    | nil => simp at hl
    | cons b bs =>
      have ht : as.length = bs.length := by simpa using hl
      have hh : a = b := by
        calc
          a = (encode (a :: as)).coeff as.length := (encode_cons_head a as).symm
          _ = (encode (b :: bs)).coeff bs.length := by rw [he, ht]
          _ = b := encode_cons_head b bs
      subst b
      have htail : encode as = encode bs := by
        change C a * X ^ as.length + encode as =
          C a * X ^ bs.length + encode bs at he
        rw [ht] at he
        exact add_left_cancel he
      rw [ih bs ht htail]

theorem trimmed_encode_injective (as bs : List ℚ)
    (ha : Trimmed as) (hb : Trimmed bs) (he : encode as = encode bs) : as = bs := by
  cases as with
  | nil =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      have hd := encode_cons_degree b bs hb
      rw [← he] at hd
      simp [encode] at hd
  | cons a as =>
    cases bs with
    | nil =>
      have hd := encode_cons_degree a as ha
      rw [he] at hd
      simp [encode] at hd
    | cons b bs =>
      have hd : (as.length : WithBot ℕ) = (bs.length : WithBot ℕ) := by
        rw [← encode_cons_degree a as ha, he, encode_cons_degree b bs hb]
      have hl : as.length = bs.length := by exact_mod_cast hd
      exact encode_fixed_length _ _ (by simp [hl]) he

theorem monic_list_degree (ps : List ℚ) :
    (encode (1 :: ps)).degree = (ps.length : WithBot ℕ) :=
  encode_cons_degree 1 ps one_ne_zero

theorem monic_list_monic (ps : List ℚ) : (encode (1 :: ps)).Monic := by
  change (C (1:ℚ) * X ^ ps.length + encode ps).leadingCoeff = 1
  rw [leadingCoeff_add_of_degree_lt' (show (encode ps).degree <
      (C (1:ℚ) * X ^ ps.length).degree by
        rw [degree_C_mul_X_pow ps.length one_ne_zero]; exact encode_degree ps),
    leadingCoeff_C_mul_X_pow]

-- Strengthen Cut48's receipt from polynomial equality to list equality
-- once both original producer outputs certify trimmed coordinates.
theorem monic_receipts_list_unique (ps a q r q' r' : List ℚ)
    (hr : r.length < (1 :: ps).length)
    (hr' : r'.length < (1 :: ps).length)
    (hq : Trimmed q) (hq' : Trimmed q') (hc : Trimmed r) (hc' : Trimmed r')
    (h : ∀ x : ℚ, evaluate x (1 :: ps) * evaluate x q + evaluate x r = evaluate x a)
    (h' : ∀ x : ℚ, evaluate x (1 :: ps) * evaluate x q' + evaluate x r' = evaluate x a) :
    q = q' ∧ r = r' := by
  have h₁ : r.length ≤ ps.length := by simpa using hr
  have h₂ : r'.length ≤ ps.length := by simpa using hr'
  have hh := receipts_same (1 :: ps) a q r q' r' (monic_list_monic ps)
    (by rw [monic_list_degree]; exact_mod_cast h₁)
    (by rw [monic_list_degree]; exact_mod_cast h₂) h h'
  exact ⟨trimmed_encode_injective q q' hq hq' hh.1,
    trimmed_encode_injective r r' hc hc' hh.2⟩

#print axioms trimmed_encode_injective
#print axioms monic_receipts_list_unique



-- Reflect the exact Cut50 all-x witnessed relation on bounded trimmed
-- lists, in Lean's polynomial interpretation. Agda still needs its
-- own native proof or an independently checked representation weld.
theorem monic_list_relation_reflect (ps a b q : List ℚ)
    (ha : Trimmed a) (hb : Trimmed b)
    (sa : a.length < (1 :: ps).length)
    (sb : b.length < (1 :: ps).length)
    (h : ∀ x : ℚ, evaluate x a = evaluate x b +
      evaluate x (1 :: ps) * evaluate x q) : a = b := by
  have ha' : a.length ≤ ps.length := by simpa using sa
  have hb' : b.length ≤ ps.length := by simpa using sb
  have hda : (encode a).degree < (encode (1 :: ps)).degree := by
    rw [monic_list_degree]
    exact (encode_degree a).trans_le (by exact_mod_cast ha')
  have hdb : (b.length : WithBot ℕ) ≤ (encode (1 :: ps)).degree := by
    rw [monic_list_degree]
    exact_mod_cast hb'
  have hrec := receipt_unique (1 :: ps) a q b (monic_list_monic ps) hdb
    (fun x => by simpa only [add_comm] using (h x).symm)
  have hself : encode a %ₘ encode (1 :: ps) = encode a :=
    (modByMonic_eq_self_iff (monic_list_monic ps)).2 hda
  exact trimmed_encode_injective a b ha hb (hself.symm.trans hrec.2)

-- Sequential exact division of a factor list. This implements the
-- mathematical product-side reverse solve; the Agda predecessor table
-- must separately prove it enumerates the same monic factor list.
def consumeFactors : List ℚ[X] → ℚ[X] → Option ℚ[X]
  | [], r => some r
  | p :: ps, r =>
    if r %ₘ p = 0 then consumeFactors ps (r /ₘ p) else none

theorem consumeFactors_exact (ps : List ℚ[X]) (target : ℚ[X])
    (hm : ∀ p ∈ ps, p.Monic) :
    consumeFactors ps (ps.prod * target) = some target := by
  induction ps with
  | nil => simp [consumeFactors]
  | cons p ps ih =>
    have hp : p.Monic := hm p (by simp)
    have ht : ∀ q ∈ ps, q.Monic := fun q hq => hm q (by simp [hq])
    have hdiv : (p * (ps.prod * target)) /ₘ p = ps.prod * target :=
      mul_divByMonic_cancel_left _ hp
    have hrem : (p * (ps.prod * target)) %ₘ p = 0 :=
      (modByMonic_eq_zero_iff_dvd hp).2 ⟨ps.prod * target, rfl⟩
    simpa only [List.prod_cons, mul_assoc, consumeFactors, hrem, if_pos rfl, hdiv]
      using ih ht

theorem recurrence_receipt (n : ℕ) (hn : 0 < n) (ps : List ℚ[X])
    (hm : ∀ p ∈ ps, p.Monic)
    (hprod : ps.prod = ∏ d ∈ n.divisors.erase n, cyclotomic d ℚ) :
    consumeFactors ps (X ^ n - 1) = some (cyclotomic n ℚ) := by
  have h := proper_product_quotient n hn
  dsimp at h
  have hf : (X ^ n - 1 : ℚ[X]) = ps.prod * cyclotomic n ℚ := by
    rw [hprod, mul_comm]
    exact h
  rw [hf]
  exact consumeFactors_exact ps _ hm

#print axioms monic_list_relation_reflect
#print axioms recurrence_receipt

end
end DASHI.ShorPolynomialReceiptWeldExact
