import Mathlib

/-!
Specialize DASHI.Foundations.HypergeometricBSplitIntegerMergeExact
at B=1, retaining the Paper 9 integer P/Q/T merge (Machin, 1706).
This is an independent Lean finite-sum interpretation of the existing
producer, not an import of an Agda proof or a new numerical method.
-/
namespace DASHI.ShorMachinIntegerSplitExact

structure Node where
  p q t : ℤ

def empty : Node := ⟨1,1,0⟩
def leaf (p q : ℤ) : Node := ⟨p,q,p⟩
def merge (a b : Node) : Node :=
  ⟨a.p*b.p,a.q*b.q,a.t*b.q+a.p*b.t⟩

def product (a : Node) : ℚ := (a.p : ℚ)/a.q
def prefix (a : Node) : ℚ := (a.t : ℚ)/a.q

theorem merge_positive (a b : Node) (ha : 0 < a.q) (hb : 0 < b.q) :
    0 < (merge a b).q := mul_pos ha hb

theorem merge_product (a b : Node) (ha : 0 < a.q) (hb : 0 < b.q) :
    product (merge a b) = product a * product b := by
  have ha' : (a.q:ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt ha)
  have hb' : (b.q:ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hb)
  simp only [product,merge,Int.cast_mul]
  field_simp

theorem merge_prefix (a b : Node) (ha : 0 < a.q) (hb : 0 < b.q) :
    prefix (merge a b) = prefix a + product a * prefix b := by
  have ha' : (a.q:ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt ha)
  have hb' : (b.q:ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hb)
  simp only [product,prefix,merge,Int.cast_mul,Int.cast_add]
  field_simp <;> ring

-- Relative prefix semantics of a list of term ratios. The pair is a
-- monoid; tree regrouping preserves both coordinates.
def series : List ℚ → ℚ × ℚ
  | [] => (1,0)
  | r::rs => (r*(series rs).1,r+r*(series rs).2)

theorem series_append (xs ys : List ℚ) :
    series (xs++ys) = ((series xs).1*(series ys).1,
      (series xs).2+(series xs).1*(series ys).2) := by
  induction xs with
  | nil => simp [series]
  | cons x xs ih =>
    simp only [List.cons_append,series,ih]
    apply Prod.ext <;> ring

inductive Tree where
  | nil
  | term (p q : ℤ)
  | join (l r : Tree)

def evaluate : Tree → Node
  | .nil => empty
  | .term p q => leaf p q
  | .join l r => merge (evaluate l) (evaluate r)

def ratios : Tree → List ℚ
  | .nil => []
  | .term p q => [(p:ℚ)/q]
  | .join l r => ratios l ++ ratios r

def Valid : Tree → Prop
  | .nil => True
  | .term _ q => 0 < q
  | .join l r => Valid l ∧ Valid r

theorem evaluate_positive (t : Tree) (h : Valid t) : 0 < (evaluate t).q := by
  induction t with
  | nil => decide
  | term p q => exact h
  | join l r il ir => exact merge_positive _ _ (il h.1) (ir h.2)

theorem evaluate_series (t : Tree) (h : Valid t) :
    (product (evaluate t),prefix (evaluate t)) = series (ratios t) := by
  induction t with
  | nil => norm_num [evaluate,empty,product,prefix,series,ratios]
  | term p q => simp [evaluate,leaf,product,prefix,series,ratios]
  | join l r il ir =>
    have hl := evaluate_positive l h.1
    have hr := evaluate_positive r h.2
    have el := il h.1
    have er := ir h.2
    simp only [evaluate,ratios,series_append,merge_product _ _ hl hr,
      merge_prefix _ _ hl hr]
    rw [← el,← er]

-- The concrete Paper 9 ratio: first term 1/q, then the
-- ratio of consecutive alternating arctangent summands.
def termRatio (q : ℕ) (k : ℕ) : ℤ × ℤ :=
  match k with
  | 0 => (1,q)
  | k+1 => (-(2*(k:ℤ)+1),(2*(k:ℤ)+3)*(q:ℤ)^2)

def ratioValue (q k : ℕ) : ℚ :=
  ((termRatio q k).1:ℚ)/(termRatio q k).2

def atanTerm (q k : ℕ) : ℚ :=
  (-1:ℚ)^k / ((2*(k:ℚ)+1)*(q:ℚ)^(2*k+1))

theorem termRatio_positive (q k : ℕ) (hq : 0 < q) :
    0 < (termRatio q k).2 := by
  cases k <;> simp [termRatio] <;> positivity

theorem ratio_first (q : ℕ) : ratioValue q 0 = atanTerm q 0 := by
  simp [ratioValue,termRatio,atanTerm]

theorem ratio_step (q k : ℕ) (hq : 0 < q) :
    atanTerm q k * ratioValue q (k+1) = atanTerm q (k+1) := by
  have hq' : (q:ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hq)
  have h1 : (2*(k:ℚ)+1) ≠ 0 := by positivity
  have h2 : (2*(k:ℚ)+3) ≠ 0 := by positivity
  simp only [atanTerm,ratioValue,termRatio,Int.cast_neg,Int.cast_add,
    Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,Int.cast_pow,Nat.cast_succ]
  rw [show 2*(k+1)+1 = (2*k+1)+2 by omega,pow_add,pow_succ (-1:ℚ)]
  field_simp <;> ring

def ratioList (q n : ℕ) : List ℚ := (List.range n).map (ratioValue q)

-- All prefixes are paid from the same product coordinate, not
-- supplied separately by a caller. This is independent of grouping.
theorem series_snoc (xs : List ℚ) (r : ℚ) :
    series (xs++[r]) = ((series xs).1*r,(series xs).2+(series xs).1*r) := by
  rw [series_append]
  simp [series]

theorem atan_series_prefix (q n : ℕ) (hq : 0 < q) :
    (series (ratioList q (n+1))).1 = atanTerm q n ∧
    (series (ratioList q (n+1))).2 =
      ∑ k ∈ Finset.range (n+1), atanTerm q k := by
  induction n with
  | zero => simp [ratioList,series,ratio_first]
  | succ n ih =>
    have hs : ratioList q (n+1+1) =
        ratioList q (n+1) ++ [ratioValue q (n+1)] := by
      simp [ratioList,List.range_succ]
    rw [hs,series_snoc,Finset.sum_range_succ,ih.1,ih.2,ratio_step q n hq]
    exact ⟨rfl,rfl⟩

theorem actual_split_prefix (q n : ℕ) (hq : 0 < q) (t : Tree)
    (hv : Valid t) (hr : ratios t = ratioList q n) :
    prefix (evaluate t) = ∑ k ∈ Finset.range n, atanTerm q k := by
  have hs := congrArg Prod.snd (evaluate_series t hv)
  rw [hr] at hs
  cases n with
  | zero => simpa [ratioList,series] using hs
  | succ n => exact hs.trans (atan_series_prefix q n hq).2

#print axioms evaluate_series
#print axioms ratio_step
#print axioms actual_split_prefix
end DASHI.ShorMachinIntegerSplitExact
