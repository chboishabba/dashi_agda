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

-- A constructive balanced tree using the literal list of integer
-- ratios. Fuel only controls grouping; even the fallback preserves
-- every leaf. Thus finite-prefix correctness is not conditional on
-- a termination or a supplied leaf-order certificate.
def serialTree : List (ℤ × ℤ) → Tree
  | [] => .nil
  | x::xs => .join (.term x.1 x.2) (serialTree xs)

def balancedTree : ℕ → List (ℤ × ℤ) → Tree
  | 0, xs => serialTree xs
  | _+1, [] => .nil
  | _+1, [x] => .term x.1 x.2
  | f+1, x::y::xs =>
    let all := x::y::xs
    .join (balancedTree f (all.take (all.length/2)))
      (balancedTree f (all.drop (all.length/2)))

theorem serialTree_ratios (xs : List (ℤ × ℤ)) :
    ratios (serialTree xs) = xs.map (fun x => (x.1:ℚ)/x.2) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [serialTree,ratios,ih]

theorem serialTree_valid (xs : List (ℤ × ℤ))
    (h : ∀ x ∈ xs, 0 < x.2) : Valid (serialTree xs) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    exact ⟨h x (by simp),ih (fun y hy => h y (by simp [hy]))⟩

theorem balancedTree_ratios (f : ℕ) (xs : List (ℤ × ℤ)) :
    ratios (balancedTree f xs) = xs.map (fun x => (x.1:ℚ)/x.2) := by
  induction f generalizing xs with
  | zero => exact serialTree_ratios xs
  | succ f ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      cases xs with
      | nil => rfl
      | cons y xs =>
        let all := x::y::xs
        change ratios (balancedTree f (all.take (all.length/2))) ++
          ratios (balancedTree f (all.drop (all.length/2))) = _
        rw [ih,ih,← List.map_append,List.take_append_drop]

theorem balancedTree_valid (f : ℕ) (xs : List (ℤ × ℤ))
    (h : ∀ x ∈ xs, 0 < x.2) : Valid (balancedTree f xs) := by
  induction f generalizing xs with
  | zero => exact serialTree_valid xs h
  | succ f ih =>
    cases xs with
    | nil => trivial
    | cons x xs =>
      cases xs with
      | nil => exact h x (by simp)
      | cons y xs =>
        let all := x::y::xs
        change Valid (balancedTree f (all.take (all.length/2))) ∧
          Valid (balancedTree f (all.drop (all.length/2)))
        constructor
        · apply ih
          intro z hz
          exact h z (List.mem_of_mem_take hz)
        · apply ih
          intro z hz
          exact h z (List.mem_of_mem_drop hz)

def machinTree (q n : ℕ) : Tree :=
  balancedTree n ((List.range n).map (termRatio q))

def splitAtan (q n : ℕ) : ℚ := prefix (evaluate (machinTree q n))

theorem splitAtan_exact (q n : ℕ) (hq : 0 < q) :
    splitAtan q n = ∑ k ∈ Finset.range n, atanTerm q k := by
  apply actual_split_prefix q n hq
  · unfold machinTree
    apply balancedTree_valid
    intro x hx
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hx
    exact termRatio_positive q k hq
  · unfold machinTree
    rw [balancedTree_ratios,List.map_map]
    rfl

-- Resource invariant on the literal stored integer merge nodes.
-- The denominator budget is per ratio leaf; the proof tracks
-- numerator magnitude and prefix magnitude through every merge.
def Bounded (d : ℤ) (n : ℕ) (a : Node) : Prop :=
  0 < a.q ∧ a.q ≤ d^n ∧ |a.p| ≤ a.q ∧ |a.t| ≤ (n:ℤ)*a.q

theorem bounded_empty (d : ℤ) : Bounded d 0 empty := by
  norm_num [Bounded,empty]

theorem bounded_leaf (d p q : ℤ) (hq : 0 < q)
    (hd : q ≤ d) (hp : |p| ≤ q) : Bounded d 1 (leaf p q) := by
  simpa [Bounded,leaf] using And.intro hq (And.intro hd (And.intro hp hp))

theorem bounded_merge (d : ℤ) (n m : ℕ) (a b : Node)
    (hd : 0 ≤ d) (ha : Bounded d n a) (hb : Bounded d m b) :
    Bounded d (n+m) (merge a b) := by
  rcases ha with ⟨haq,hda,hpa,hta⟩
  rcases hb with ⟨hbq,hdb,hpb,htb⟩
  refine ⟨mul_pos haq hbq,?_,?_,?_⟩
  · change a.q*b.q ≤ d^(n+m)
    rw [pow_add]
    exact mul_le_mul hda hdb hbq.le (pow_nonneg hd _)
  · change |a.p*b.p| ≤ a.q*b.q
    rw [abs_mul]
    exact mul_le_mul hpa hpb (abs_nonneg _) haq.le
  · change |a.t*b.q+a.p*b.t| ≤ ((n+m:ℕ):ℤ)*(a.q*b.q)
    calc
      |a.t*b.q+a.p*b.t| ≤ |a.t*b.q|+|a.p*b.t| := abs_add_le _ _
      _ = |a.t|*b.q+|a.p|*|b.t| := by
        rw [abs_mul,abs_mul,abs_of_pos hbq]
      _ ≤ ((n:ℤ)*a.q)*b.q + a.q*((m:ℤ)*b.q) :=
        add_le_add (mul_le_mul_of_nonneg_right hta hbq.le)
          (mul_le_mul hpa htb (abs_nonneg _) haq.le)
      _ = ((n+m:ℕ):ℤ)*(a.q*b.q) := by push_cast; ring

def leafCount : Tree → ℕ
  | .nil => 0
  | .term _ _ => 1
  | .join l r => leafCount l + leafCount r

def BoundedLeaves (d : ℤ) : Tree → Prop
  | .nil => True
  | .term p q => 0 < q ∧ q ≤ d ∧ |p| ≤ q
  | .join l r => BoundedLeaves d l ∧ BoundedLeaves d r

theorem evaluate_bounded (d : ℤ) (hd : 0 ≤ d) (t : Tree)
    (h : BoundedLeaves d t) : Bounded d (leafCount t) (evaluate t) := by
  induction t with
  | nil => exact bounded_empty d
  | term p q => exact bounded_leaf d p q h.1 h.2.1 h.2.2
  | join l r il ir =>
    exact bounded_merge d _ _ _ _ hd (il h.1) (ir h.2)

-- Instantiate the resource envelope on every actual Machin ratio
-- leaf, for any positive argument q, not just the two fixed examples.
def ratioBudget (q n : ℕ) : ℤ := (2*(n:ℤ)+1)*(q:ℤ)^2

theorem ratio_leaf_bound (q n k : ℕ) (hq : 0 < q) (hk : k < n) :
    0 < (termRatio q k).2 ∧
    (termRatio q k).2 ≤ ratioBudget q n ∧
    |(termRatio q k).1| ≤ (termRatio q k).2 := by
  have hq' : (1:ℤ) ≤ q := by exact_mod_cast hq
  have hq2 : (q:ℤ) ≤ (q:ℤ)^2 := by nlinarith
  have hn : (0:ℤ) ≤ n := by positivity
  cases k with
  | zero =>
    simp only [termRatio,abs_one]
    refine ⟨by positivity,?_,hq'⟩
    unfold ratioBudget
    nlinarith [mul_nonneg (show 0 ≤ 2*(n:ℤ) by positivity)
      (sq_nonneg (q:ℤ))]
  | succ k =>
    have hk' : (k:ℤ)+1 ≤ n := by exact_mod_cast (show k+1 ≤ n by omega)
    simp only [termRatio,abs_neg]
    rw [abs_of_nonneg (by positivity : 0 ≤ 2*(k:ℤ)+1)]
    refine ⟨by positivity,?_,?_⟩
    · unfold ratioBudget
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    · have hmul := mul_le_mul_of_nonneg_left
        (show (1:ℤ) ≤ (q:ℤ)^2 by nlinarith) (show 0 ≤ 2*(k:ℤ)+3 by positivity)
      linarith

theorem serialTree_bounded (d : ℤ) (xs : List (ℤ × ℤ))
    (h : ∀ x ∈ xs, 0 < x.2 ∧ x.2 ≤ d ∧ |x.1| ≤ x.2) :
    BoundedLeaves d (serialTree xs) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    exact ⟨h x (by simp),ih (fun y hy => h y (by simp [hy]))⟩

theorem balancedTree_bounded (d : ℤ) (f : ℕ) (xs : List (ℤ × ℤ))
    (h : ∀ x ∈ xs, 0 < x.2 ∧ x.2 ≤ d ∧ |x.1| ≤ x.2) :
    BoundedLeaves d (balancedTree f xs) := by
  induction f generalizing xs with
  | zero => exact serialTree_bounded d xs h
  | succ f ih =>
    cases xs with
    | nil => trivial
    | cons x xs =>
      cases xs with
      | nil => exact h x (by simp)
      | cons y xs =>
        let all := x::y::xs
        change BoundedLeaves d (balancedTree f (all.take (all.length/2))) ∧
          BoundedLeaves d (balancedTree f (all.drop (all.length/2)))
        exact ⟨ih _ (fun z hz => h z (List.mem_of_mem_take hz)),
          ih _ (fun z hz => h z (List.mem_of_mem_drop hz))⟩

theorem ratios_length (t : Tree) : (ratios t).length = leafCount t := by
  induction t with
  | nil => rfl
  | term => rfl
  | join l r il ir => simp [ratios,leafCount,il,ir]

theorem machinTree_count (q n : ℕ) : leafCount (machinTree q n) = n := by
  rw [← ratios_length]
  unfold machinTree
  rw [balancedTree_ratios]
  simp

theorem machinTree_resource (q n : ℕ) (hq : 0 < q) :
    Bounded (ratioBudget q n) n (evaluate (machinTree q n)) := by
  have h : BoundedLeaves (ratioBudget q n) (machinTree q n) := by
    unfold machinTree
    apply balancedTree_bounded
    intro x hx
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hx
    exact ratio_leaf_bound q n k hq (List.mem_range.mp hk)
  have hb := evaluate_bounded (ratioBudget q n) (by unfold ratioBudget; positivity) _ h
  simpa only [machinTree_count] using hb

#print axioms machinTree_resource
#print axioms evaluate_bounded
#print axioms splitAtan_exact
#print axioms evaluate_series
#print axioms ratio_step
#print axioms actual_split_prefix
end DASHI.ShorMachinIntegerSplitExact
