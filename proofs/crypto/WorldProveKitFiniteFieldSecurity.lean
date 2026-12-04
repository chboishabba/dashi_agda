import Mathlib
import Mathlib.Algebra.MvPolynomial.SchwartzZippel

/-!
Classical Reed–Solomon distance (Reed and Solomon, 1960), polynomial
identity testing (DeMillo–Lipton, Schwartz, Zippel), sumcheck (LFKN),
Spartan (Setty), WHIR (Arnon/Chiesa/Fenzi/Yogev), World Foundation
ProveKit. Reuse mathlib's roots and Schwartz–Zippel theorems.
DASHI contribution is the consumer weld, not these results.
Source-written, no kernel acceptance claimed. No new axioms or sorry.
-/
namespace WorldProveKit
open scoped BigOperators
open Polynomial

variable {F : Type*} [Field F] [DecidableEq F]

def agreement (S : Finset F) (a b : Polynomial F) : Finset F :=
  S.filter (fun x => a.eval x = b.eval x)

def distance (S : Finset F) (a b : Polynomial F) : ℕ :=
  (S.filter (fun x => a.eval x ≠ b.eval x)).card

theorem rootsOn_bound (S : Finset F) (p : Polynomial F) (hp : p ≠ 0) :
    (S.filter (fun x => p.eval x = 0)).card ≤ p.natDegree := by
  apply Polynomial.card_le_degree_of_subset_roots
  intro x hx
  have hx' : x ∈ S.filter (fun x => p.eval x = 0) := hx
  exact (Polynomial.mem_roots hp).2 ((Finset.mem_filter.mp hx').2)

theorem agreement_bound (S : Finset F) (a b : Polynomial F) (h : a ≠ b) :
    (agreement S a b).card ≤ (a - b).natDegree := by
  have he : agreement S a b = S.filter (fun x => (a - b).eval x = 0) := by
    ext x
    simp [agreement, Polynomial.eval_sub, sub_eq_zero]
  rw [he]
  exact rootsOn_bound S (a - b) (sub_ne_zero.mpr h)

theorem agreement_distance_partition (S : Finset F) (a b : Polynomial F) :
    (agreement S a b).card + distance S a b = S.card := by
  unfold agreement distance
  exact Finset.card_filter_add_card_filter_not (s := S) (fun x => a.eval x = b.eval x)

-- d is an upper bound on the degree of the nonzero difference. Using
-- this form also handles the zero polynomial without degree conventions.
theorem rs_distance_bound (S : Finset F) (a b : Polynomial F) (h : a ≠ b)
    (d : ℕ) (hd : (a - b).natDegree ≤ d) :
    S.card - d ≤ distance S a b := by
  have ha := agreement_bound S a b h
  have hp := agreement_distance_partition S a b
  omega

-- Arbitrary received word, not required to be an RS codeword.
def receivedDistance (S : Finset F) (a : Polynomial F) (w : F → F) : ℕ :=
  (S.filter (fun x => a.eval x ≠ w x)).card

theorem received_triangle (S : Finset F) (a b : Polynomial F) (w : F → F) :
    distance S a b ≤ receivedDistance S a w + receivedDistance S b w := by
  unfold distance receivedDistance
  calc
    _ ≤ ((S.filter (fun x => a.eval x ≠ w x)) ∪
         (S.filter (fun x => b.eval x ≠ w x))).card := by
      apply Finset.card_le_card
      intro x hx
      have h := Finset.mem_filter.mp hx
      by_cases ha : a.eval x = w x
      · have hb : b.eval x ≠ w x := fun hb => h.2 (ha.trans hb.symm)
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h.1, hb⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h.1, ha⟩)
    _ ≤ _ := Finset.card_union_le

theorem rs_unique_within_radius (S : Finset F) (a b : Polynomial F) (w : F → F)
    (d e : ℕ) (hd : (a - b).natDegree ≤ d)
    (ha : receivedDistance S a w ≤ e) (hb : receivedDistance S b w ≤ e)
    (hr : 2 * e < S.card - d) : a = b := by
  by_contra h
  have hl := rs_distance_bound S a b h d hd
  have hu := received_triangle S a b w
  omega

-- Exact count ratio; the probability interpretation requires uniform
-- independent draws from nonempty S and a fixed polynomial.
theorem multivariate_zero_budget {n : ℕ} (p : MvPolynomial (Fin n) F)
    (hp : p ≠ 0) (S : Finset F) (d : ℕ) (hd : p.totalDegree ≤ d) :
    (((Fintype.piFinset (fun _ : Fin n => S)).filter
        (fun x => MvPolynomial.eval x p = 0)).card : ℚ≥0) /
        (S.card : ℚ≥0)^n ≤ (d : ℚ≥0) / S.card := by
  refine (MvPolynomial.schwartz_zippel_totalDegree hp S).trans ?_
  gcongr

-- A dishonest univariate round fixed before a fresh challenge: the
-- equal-evaluation set has at most d elements. For cubic rounds d=3.
theorem round_false_claim_budget (S : Finset F) (honest sent : Polynomial F)
    (hne : honest ≠ sent) (d : ℕ) (hd : (honest - sent).natDegree ≤ d) :
    (agreement S honest sent).card ≤ d :=
  (agreement_bound S honest sent hne).trans hd

-- Finite union composition on the entire sample space. Events may
-- overlap and need not be independent. Conditional-history bounds must
-- first be lifted to these unconditional event cardinalities.
theorem finite_failure_budget {Ω : Type*} [DecidableEq Ω] {k : ℕ}
    (bad : Fin k → Finset Ω) (budget : ℕ)
    (h : ∀ i, (bad i).card ≤ budget) :
    ((Finset.univ : Finset (Fin k)).biUnion bad).card ≤ k * budget := by
  calc
    _ ≤ ∑ i : Fin k, (bad i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin k, budget := Finset.sum_le_sum (fun i _ => h i)
    _ = k * budget := by simp

-- This is RS minimum-distance/unique-decoding algebra, NOT the WHIR
-- correlated-agreement / Johnson proximity theorem, which is separate.
-- This also does not establish degree certificates for actual prover
-- messages, QROM, commitment binding, or transcript soundness.
end WorldProveKit
