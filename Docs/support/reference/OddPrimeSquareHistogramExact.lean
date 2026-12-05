import Mathlib
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
Uniform odd-prime square histogram and weighted reflection.
Classical finite-field arithmetic, with the actual pinned Mathlib
legendreSym.card_sqrts, legendreSym.at_neg and chi_4 donors.
Related DASHI finite witnesses: LegendrePrimeLaneCliffordBridge;
the present theorem does not infer a universal law from those witnesses.
This is an interpreted finite-field proof source, not native Agda
admission, an executed kernel receipt, or an arithmetic cost theorem.
-/
namespace DASHI.OddPrimeSquareHistogramExact
open scoped BigOperators
open Finset
open ZMod

variable (p : ℕ) [Fact p.Prime]

def squareCount (r : ZMod p) : ℕ :=
  (univ.filter (fun x : ZMod p => x^2=r)).card

def reflectedCount (r : ZMod p) : ℕ :=
  (univ.filter (fun x : ZMod p => -(x^2)=r)).card

theorem reflectedCount_exact (r : ZMod p) :
    reflectedCount p r = squareCount p (-r) := by
  unfold reflectedCount squareCount
  congr 1
  ext x
  simp only [mem_filter,mem_univ,true_and]
  constructor
  · intro h
    have hn := congrArg Neg.neg h
    simpa using hn
  · intro h
    rw [h,neg_neg]

theorem squareCount_int (hp : p ≠ 2) (a : ℤ) :
    (squareCount p (a : ZMod p) : ℤ) = legendreSym p a+1 := by
  simpa [squareCount] using legendreSym.card_sqrts p hp a

theorem oddPrime_ne_two (hodd : p%2=1) : p≠2 := by
  intro h
  subst p
  norm_num at hodd

-- No nonzero-residue premise is needed: the zero fibre has one
-- element in either histogram and is included in both laws.
theorem reflected_even (hodd : p%2=1) (hfour : p%4=1)
    (r : ZMod p) : reflectedCount p r = squareCount p r := by
  let a : ℤ := (r.val : ℤ)
  have ha : (a : ZMod p)=r := by simp [a,ZMod.natCast_zmod_val]
  have hn : ((-a : ℤ) : ZMod p)=-r := by rw [Int.cast_neg,ha]
  have hp := oddPrime_ne_two p hodd
  have h := squareCount_int p hp (-a)
  have h' := squareCount_int p hp a
  rw [hn,legendreSym.at_neg p hp a,ZMod.χ₄_nat_eq_if_mod_four,
    hodd,hfour] at h
  norm_num at h
  rw [ha] at h'
  rw [reflectedCount_exact]
  exact_mod_cast h.trans h'.symm

theorem reflected_odd (hodd : p%2=1) (hfour : p%4=3)
    (r : ZMod p) : squareCount p r + reflectedCount p r = 2 := by
  let a : ℤ := (r.val : ℤ)
  have ha : (a : ZMod p)=r := by simp [a,ZMod.natCast_zmod_val]
  have hn : ((-a : ℤ) : ZMod p)=-r := by rw [Int.cast_neg,ha]
  have hp := oddPrime_ne_two p hodd
  have h := squareCount_int p hp (-a)
  have h' := squareCount_int p hp a
  rw [hn,legendreSym.at_neg p hp a,ZMod.χ₄_nat_eq_if_mod_four,
    hodd,hfour] at h
  norm_num at h
  rw [ha] at h'
  rw [reflectedCount_exact]
  have hs : (squareCount p r : ℤ)+(squareCount p (-r) : ℤ)=2 := by
    linarith
  exact_mod_cast hs

section Weighted
variable {A : Type*} [AddCommMonoid A]

-- The proof works for arbitrary weights on the residue space.
-- In particular the weight can itself be a coefficient-carrier value.
theorem squareWeighted (f : ZMod p → A) :
    (∑ x : ZMod p, f (x^2)) = ∑ r : ZMod p, squareCount p r • f r := by
  rw [← Finset.sum_fiberwise' (s := (univ : Finset (ZMod p))) (fun x => x^2) f]
  simp [squareCount]

theorem reflectedWeighted (f : ZMod p → A) :
    (∑ x : ZMod p, f (-(x^2))) = ∑ r : ZMod p, reflectedCount p r • f r := by
  rw [← Finset.sum_fiberwise' (s := (univ : Finset (ZMod p))) (fun x => -(x^2)) f]
  simp [reflectedCount]

theorem weighted_even (hodd : p%2=1) (hfour : p%4=1) (f : ZMod p → A) :
    (∑ x : ZMod p, f (x^2)) = ∑ x : ZMod p, f (-(x^2)) := by
  rw [squareWeighted p f,reflectedWeighted p f]
  apply Finset.sum_congr rfl
  intro r _
  rw [reflected_even p hodd hfour r]

theorem weighted_odd (hodd : p%2=1) (hfour : p%4=3) (f : ZMod p → A) :
    (∑ x : ZMod p, f (x^2)) + (∑ x : ZMod p, f (-(x^2))) =
      ∑ r : ZMod p, (2:ℕ) • f r := by
  rw [squareWeighted p f,reflectedWeighted p f,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  rw [← add_nsmul,reflected_odd p hodd hfour r]

end Weighted

-- General reflected-character phase, independent of conductor, choice
-- of additive character, positive square root, or analytic Gauss value.
-- For the antisymmetric case the full character cycle must vanish.
theorem weighted_phase (hodd : p%2=1) (f : ZMod p → ℂ)
    (hstar : ∀ r, star (f r) = f (-r))
    (hzero : (∑ r : ZMod p, f r)=0) :
    (∑ x : ZMod p, f (x^2)) =
      (-1:ℂ)^(p/2) * star (∑ x : ZMod p, f (x^2)) := by
  have href : star (∑ x : ZMod p, f (x^2)) =
      ∑ x : ZMod p, f (-(x^2)) := by
    simp only [star_sum,hstar]
  have hc : ((ZMod.χ₄ (p : ZMod 4) : ℤ) : ℂ)=(-1:ℂ)^(p/2) := by
    exact_mod_cast ZMod.χ₄_eq_neg_one_pow hodd
  rw [← hc,href]
  have hcases : p%4=1 ∨ p%4=3 := by omega
  rcases hcases with h1|h3
  · rw [ZMod.χ₄_nat_eq_if_mod_four,hodd,h1]
    norm_num
    exact weighted_even p hodd h1 f
  · rw [ZMod.χ₄_nat_eq_if_mod_four,hodd,h3]
    norm_num
    have h := weighted_odd p hodd h3 f
    simp only [two_nsmul,Finset.sum_add_distrib,hzero,add_zero] at h
    exact eq_neg_of_add_eq_zero_left h

#print axioms reflected_even
#print axioms reflected_odd
#print axioms weighted_even
#print axioms weighted_odd
#print axioms weighted_phase
end DASHI.OddPrimeSquareHistogramExact
