import ShorPolynomialReceiptWeldExact
import Mathlib

/-!
Dense high-to-low rational coefficient lists for the existing Mathlib
cyclotomic family. This is the mathematical representation side of the
Cut55 NativeFactorizationFamily receiver; it is NOT an Agda inhabitant.
No task-specific circuit or algorithmic resource claim.
-/
namespace DASHI.ShorDenseFactorFamilyExact
open Polynomial
open DASHI.ShorPolynomialReceiptWeldExact
open scoped BigOperators
noncomputable section

-- Retain internal and trailing zero coefficients. Only the requested
-- upper length is fixed; the monic constructor fixes the first entry.
def dense (p : ℚ[X]) : ℕ → List ℚ
  | 0 => []
  | n+1 => p.coeff n :: dense p n

theorem dense_length (p : ℚ[X]) (n : ℕ) :
    (dense p n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [dense, ih]

theorem dense_coeff (p : ℚ[X]) (n k : ℕ) :
    (encode (dense p n)).coeff k = if k < n then p.coeff k else 0 := by
  induction n with
  | zero => simp [dense, encode]
  | succ n ih =>
    rw [dense, encode, dense_length, coeff_add, coeff_C_mul_X_pow, ih]
    by_cases he : k = n
    · subst k
      simp
    · by_cases hl : k < n
      · have hs : k < n+1 := by omega
        simp [he, Ne.symm he, hl, hs]
      · have hs : ¬ k < n+1 := by omega
        simp [he, Ne.symm he, hl, hs]

theorem dense_full (p : ℚ[X]) (n : ℕ) (h : p.degree < (n : WithBot ℕ)) :
    encode (dense p n) = p := by
  ext k
  rw [dense_coeff]
  by_cases hk : k < n
  · simp [hk]
  · have hnk : n ≤ k := Nat.le_of_not_gt hk
    have hdk : p.degree < (k : WithBot ℕ) :=
      h.trans_le (by exact_mod_cast hnk)
    simp [hk, coeff_eq_zero_of_degree_lt hdk]

def monicTail (p : ℚ[X]) : List ℚ := dense p p.natDegree

theorem monic_encoding (p : ℚ[X]) (h : p.Monic) :
    encode (1 :: monicTail p) = p := by
  have hd : p.degree < ((p.natDegree+1 : ℕ) : WithBot ℕ) := by
    rw [degree_eq_natDegree h.ne_zero]
    exact_mod_cast Nat.lt_succ_self p.natDegree
  have he := dense_full p (p.natDegree+1) hd
  change encode (p.coeff p.natDegree :: dense p p.natDegree) = p at he
  rw [coeff_natDegree, h] at he
  exact he

def tails (n : ℕ) : List ℚ := monicTail (cyclotomic (n+1) ℚ)

theorem tails_encoding (n : ℕ) :
    encode (1 :: tails n) = cyclotomic (n+1) ℚ :=
  monic_encoding _ (cyclotomic.monic _ _)

-- Actual order of the predecessor table: k,k-1,...,1, with the
-- divisibility filter. The original Agda divides test must agree with
-- this divisibility predicate (Cut48 native divisor proof).
def selected (n : ℕ) : ℕ → List ℕ
  | 0 => []
  | k+1 => if k+1 ∣ n then (k+1) :: selected n k else selected n k

theorem selected_mem (n k d : ℕ) :
    d ∈ selected n k ↔ 0 < d ∧ d ≤ k ∧ d ∣ n := by
  induction k with
  | zero => simp [selected] <;> omega
  | succ k ih =>
    by_cases h : k+1 ∣ n
    · simp only [selected, if_pos h, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨hp,hle,hd⟩)
        · exact ⟨by omega, le_rfl, h⟩
        · exact ⟨hp, by omega, hd⟩
      · rintro ⟨hp,hle,hd⟩
        by_cases he : d = k+1
        · exact Or.inl he
        · exact Or.inr ⟨hp,by omega,hd⟩
    · simp only [selected, if_neg h, ih]
      constructor
      · rintro ⟨hp,hle,hd⟩
        exact ⟨hp,by omega,hd⟩
      · rintro ⟨hp,hle,hd⟩
        have hn : d ≠ k+1 := fun e => h (e ▸ hd)
        exact ⟨hp,by omega,hd⟩

theorem selected_nodup (n k : ℕ) : (selected n k).Nodup := by
  induction k with
  | zero => simp [selected]
  | succ k ih =>
    by_cases h : k+1 ∣ n
    · rw [selected, if_pos h, List.nodup_cons]
      exact ⟨fun hm => (Nat.not_succ_le_self k) ((selected_mem n k (k+1)).1 hm).2.1,ih⟩
    · simpa [selected,h] using ih

theorem proper_indices (n : ℕ) (hn : 0 < n) :
    (selected n (n-1)).toFinset = n.divisors.erase n := by
  ext d
  rw [List.mem_toFinset, selected_mem, Finset.mem_erase, Nat.mem_divisors]
  constructor
  · rintro ⟨hp,hle,hd⟩
    exact ⟨by omega,hd,hn.ne'⟩
  · rintro ⟨hne,hd,hzero⟩
    have hp : 0 < d := by
      cases d with
      | zero => simp at hd; contradiction
      | succ d => omega
    have hle := Nat.le_of_dvd hn hd
    exact ⟨hp,by omega,hd⟩

def priorProduct (n k : ℕ) : ℚ[X] :=
  ((selected n k).map (fun d => cyclotomic d ℚ)).prod

theorem priorProduct_exact (n : ℕ) (hn : 0 < n) :
    priorProduct n (n-1) = ∏ d ∈ n.divisors.erase n, cyclotomic d ℚ := by
  unfold priorProduct
  rw [← Finset.prod_toFinset _ (selected_nodup n (n-1)), proper_indices n hn]

theorem family_identity (n : ℕ) :
    (X^(n+1)-1 : ℚ[X]) = priorProduct (n+1) n * encode (1 :: tails n) := by
  have h := proper_product_quotient (n+1) (by omega)
  dsimp at h
  have he : n+1-1 = n := by omega
  have hp := priorProduct_exact (n+1) (by omega)
  rw [he] at hp
  rw [hp, tails_encoding, mul_comm]
  exact h

-- Same all-rational evaluation statement as Cut55, in the Lean list
-- interpretation. Cross-kernel rational encoding and actual native
-- evaluation must still be verified; this does not cast a proof.
theorem family_evaluation (n : ℕ) (x : ℚ) :
    x^(n+1)-1 =
      (priorProduct (n+1) n).eval x * evaluate x (1 :: tails n) := by
  have h := congrArg (fun p : ℚ[X] => p.eval x) (family_identity n)
  simpa [encode_eval] using h

#print axioms dense_full
#print axioms monic_encoding
#print axioms proper_indices
#print axioms family_identity
#print axioms family_evaluation

-- Whole-system closure: the original descending predecessor-table
-- recurrence, in the existing mathematical polynomial interpretation.
-- Unlike a supplied family, replayBuild actually computes each new
-- entry from the preceding entries by the existing consumeFactors.
def referenceTable : ℕ → List (ℕ × ℚ[X])
  | 0 => []
  | n+1 => (n+1, cyclotomic (n+1) ℚ) :: referenceTable n

def tableFactors (n : ℕ) : List (ℕ × ℚ[X]) → List ℚ[X]
  | [] => []
  | (d,p) :: ds => if d ∣ n then p :: tableFactors n ds else tableFactors n ds

theorem tableFactors_exact (n k : ℕ) :
    tableFactors n (referenceTable k) =
      (selected n k).map (fun d => cyclotomic d ℚ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases h : k+1 ∣ n <;> simp [referenceTable,tableFactors,selected,h,ih]

def replayBuild : ℕ → Option (List (ℕ × ℚ[X]))
  | 0 => some []
  | n+1 => do
      let prev ← replayBuild n
      let p ← consumeFactors (tableFactors (n+1) prev) (X^(n+1)-1)
      pure ((n+1,p)::prev)

theorem replayBuild_exact (n : ℕ) :
    replayBuild n = some (referenceTable n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hf : (tableFactors (n+1) (referenceTable n)).prod =
        ∏ d ∈ (n+1).divisors.erase (n+1), cyclotomic d ℚ := by
      rw [tableFactors_exact]
      change priorProduct (n+1) n = _
      simpa using priorProduct_exact (n+1) (by omega)
    have hm : ∀ p ∈ tableFactors (n+1) (referenceTable n), p.Monic := by
      rw [tableFactors_exact]
      intro p hp
      obtain ⟨d,_,rfl⟩ := List.mem_map.mp hp
      exact cyclotomic.monic _ _
    have he := recurrence_receipt (n+1) (by omega)
      (tableFactors (n+1) (referenceTable n)) hm hf
    simp [replayBuild,ih,he,referenceTable]

#print axioms replayBuild_exact



-- Uniform representation uniqueness: a literal native-style family
-- of monic rational lists with the original all-x recurrence cannot
-- denote a different cyclotomic modulus. This is a theorem on the
-- mathematical interpretation, not a cross-kernel proof import.
def suppliedPrior (f : ℕ → List ℚ) (n k : ℕ) : ℚ[X] :=
  ((selected n k).map (fun d => encode (1 :: f (d-1)))).prod

def SuppliedLaw (f : ℕ → List ℚ) : Prop :=
  ∀ n (x : ℚ), x^(n+1)-1 =
    (suppliedPrior f (n+1) n).eval x * evaluate x (1 :: f n)

theorem suppliedPrior_congr (f : ℕ → List ℚ) (n k : ℕ)
    (h : ∀ d < k, encode (1 :: f d) = cyclotomic (d+1) ℚ) :
    suppliedPrior f n k = priorProduct n k := by
  unfold suppliedPrior priorProduct
  congr 1
  apply List.map_congr_left
  intro d hd
  obtain ⟨hp,hk,_⟩ := (selected_mem n k d).1 hd
  have hl : d-1 < k := by omega
  have he : d-1+1 = d := by omega
  simpa only [he] using h (d-1) hl

theorem priorProduct_ne_zero (n k : ℕ) : priorProduct n k ≠ 0 := by
  unfold priorProduct
  generalize selected n k = ds
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons,List.prod_cons]
    exact mul_ne_zero (cyclotomic.monic d ℚ).ne_zero ih

theorem suppliedFamily_encoding (f : ℕ → List ℚ)
    (h : SuppliedLaw f) (n : ℕ) :
    encode (1 :: f n) = cyclotomic (n+1) ℚ := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hp := suppliedPrior_congr f (n+1) n ih
    have hf : (X^(n+1)-1 : ℚ[X]) =
        suppliedPrior f (n+1) n * encode (1 :: f n) := by
      apply Polynomial.funext
      intro x
      simpa only [eval_sub,eval_pow,eval_X,eval_one,eval_mul,encode_eval] using h n x
    rw [hp] at hf
    have hg := family_identity n
    rw [tails_encoding] at hg
    exact mul_left_cancel₀ (priorProduct_ne_zero (n+1) n) (hf.symm.trans hg)

theorem suppliedFamily_literal (f : ℕ → List ℚ)
    (h : SuppliedLaw f) (n : ℕ) : f n = tails n := by
  have he : encode (1 :: f n) = encode (1 :: tails n) :=
    (suppliedFamily_encoding f h n).trans (tails_encoding n).symm
  have hl := trimmed_encode_injective (1 :: f n) (1 :: tails n)
    (by simp [Trimmed]) (by simp [Trimmed]) he
  exact (List.cons.inj hl).2

#print axioms suppliedFamily_encoding
#print axioms suppliedFamily_literal


end
end DASHI.ShorDenseFactorFamilyExact
