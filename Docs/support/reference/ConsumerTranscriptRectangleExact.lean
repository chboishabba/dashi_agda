import Mathlib

/-! Shared finite deterministic communication geometry. Classical
protocol-tree rectangle and fooling-set method (communication complexity).
An explicit local-query tree is the execution model. Local query
computation, tape-machine-to-tree compilation and physical clocks are
NOT paid by counting the binary messages here. -/
namespace DASHI.ConsumerTranscriptRectangleExact

inductive Protocol (A B : Type*) where
  | leaf (out : Bool)
  | left (query : A → Bool) (lo hi : Protocol A B)
  | right (query : B → Bool) (lo hi : Protocol A B)

namespace Protocol
variable {A B : Type*}

def path : Protocol A B → A → B → List Bool
  | .leaf _, _, _ => []
  | .left q lo hi, a, b =>
    if q a then true :: path hi a b else false :: path lo a b
  | .right q lo hi, a, b =>
    if q b then true :: path hi a b else false :: path lo a b

def answer : Protocol A B → A → B → Bool
  | .leaf out, _, _ => out
  | .left q lo hi, a, b => if q a then answer hi a b else answer lo a b
  | .right q lo hi, a, b => if q b then answer hi a b else answer lo a b

def decode : Protocol A B → List Bool → Option Bool
  | .leaf out, [] => some out
  | .leaf _, _ :: _ => none
  | .left _ lo hi, bit :: rest => if bit then decode hi rest else decode lo rest
  | .right _ lo hi, bit :: rest => if bit then decode hi rest else decode lo rest
  | .left _ _ _, [] => none
  | .right _ _ _, [] => none

theorem decode_path (p : Protocol A B) (a : A) (b : B) :
    p.decode (p.path a b) = some (p.answer a b) := by
  induction p with
  | leaf out => rfl
  | left q lo hi il ih =>
    cases h : q a <;> simp [path,answer,decode,h,il,ih]
  | right q lo hi il ih =>
    cases h : q b <;> simp [path,answer,decode,h,il,ih]

-- Actual replay across a local query tree: the branch on the left
-- depends ONLY on the left coordinate and vice versa.
theorem rectangle (p : Protocol A B) (a a' : A) (b b' : B)
    (h : p.path a b = p.path a' b') :
    p.path a b' = p.path a b ∧ p.path a' b = p.path a b := by
  induction p with
  | leaf out => exact ⟨rfl,rfl⟩
  | left q lo hi il ih =>
    cases ha : q a <;> cases hb : q a' <;>
      simp [path,ha,hb] at h ⊢
    · exact il h
    · exact ih h
  | right q lo hi il ih =>
    cases ha : q b <;> cases hb : q b' <;>
      simp [path,ha,hb] at h ⊢
    · exact il h
    · exact ih h

theorem equal_path_answer (p : Protocol A B) (a a' : A) (b b' : B)
    (h : p.path a b = p.path a' b') :
    p.answer a b = p.answer a' b' := by
  have he := congrArg p.decode h
  simpa only [decode_path, Option.some.injEq] using he

def depth : Protocol A B → ℕ
  | .leaf _ => 0
  | .left _ lo hi => 1 + max (depth lo) (depth hi)
  | .right _ lo hi => 1 + max (depth lo) (depth hi)

def leaves : Protocol A B → ℕ
  | .leaf _ => 1
  | .left _ lo hi => leaves lo + leaves hi
  | .right _ lo hi => leaves lo + leaves hi

def paths : Protocol A B → Finset (List Bool)
  | .leaf _ => {[]}
  | .left _ lo hi => (paths lo).image (List.cons false) ∪ (paths hi).image (List.cons true)
  | .right _ lo hi => (paths lo).image (List.cons false) ∪ (paths hi).image (List.cons true)

theorem path_mem (p : Protocol A B) (a : A) (b : B) :
    p.path a b ∈ p.paths := by
  induction p with
  | leaf out => simp [paths,path]
  | left q lo hi il ih =>
    cases h : q a
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨lo.path a b,il,by simp [path,h]⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨hi.path a b,ih,by simp [path,h]⟩)
  | right q lo hi il ih =>
    cases h : q b
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨lo.path a b,il,by simp [path,h]⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨hi.path a b,ih,by simp [path,h]⟩)

theorem paths_card (p : Protocol A B) : p.paths.card ≤ p.leaves := by
  induction p with
  | leaf out => simp [paths,leaves]
  | left q lo hi il ih =>
    change (_ ∪ _ : Finset (List Bool)).card ≤ lo.leaves + hi.leaves
    exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add (Finset.card_image_le.trans il) (Finset.card_image_le.trans ih))
  | right q lo hi il ih =>
    change (_ ∪ _ : Finset (List Bool)).card ≤ lo.leaves + hi.leaves
    exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add (Finset.card_image_le.trans il) (Finset.card_image_le.trans ih))

theorem leaves_bound (p : Protocol A B) : p.leaves ≤ 2^p.depth := by
  induction p with
  | leaf out => simp [leaves,depth]
  | left q lo hi il ih =>
    have hl : lo.leaves ≤ 2^(max lo.depth hi.depth) :=
      il.trans (pow_le_pow_right' (by norm_num) (le_max_left _ _))
    have hh : hi.leaves ≤ 2^(max lo.depth hi.depth) :=
      ih.trans (pow_le_pow_right' (by norm_num) (le_max_right _ _))
    simp only [leaves,depth,pow_add,pow_one]
    omega
  | right q lo hi il ih =>
    have hl : lo.leaves ≤ 2^(max lo.depth hi.depth) :=
      il.trans (pow_le_pow_right' (by norm_num) (le_max_left _ _))
    have hh : hi.leaves ≤ 2^(max lo.depth hi.depth) :=
      ih.trans (pow_le_pow_right' (by norm_num) (le_max_right _ _))
    simp only [leaves,depth,pow_add,pow_one]
    omega

-- A positive fooling family is a set of original accepted pairs;
-- any distinct pair has at least one rejected cross combination.
-- Equal transcript would replay both cross combinations as accepted.
theorem fooling_injective {I : Type*} (p : Protocol A B)
    (f : A → B → Bool) (correct : ∀ a b, p.answer a b = f a b)
    (a : I → A) (b : I → B)
    (positive : ∀ i, f (a i) (b i) = true)
    (cross : ∀ i j, i ≠ j →
      f (a i) (b j) = false ∨ f (a j) (b i) = false) :
    Function.Injective (fun i => p.path (a i) (b i)) := by
  intro i j he
  by_contra hn
  obtain ⟨hl,hr⟩ := p.rectangle (a i) (a j) (b i) (b j) he
  have ha : p.answer (a i) (b i) = true := (correct _ _).trans (positive i)
  have h1 := (p.equal_path_answer (a i) (a i) (b j) (b i) hl).trans ha
  have h2 := (p.equal_path_answer (a j) (a i) (b i) (b i) hr).trans ha
  rw [correct] at h1 h2
  rcases cross i j hn with hc | hc
  · rw [hc] at h1; contradiction
  · rw [hc] at h2; contradiction

theorem fooling_capacity {I : Type*} [Fintype I] (p : Protocol A B)
    (f : A → B → Bool) (correct : ∀ a b, p.answer a b = f a b)
    (a : I → A) (b : I → B)
    (positive : ∀ i, f (a i) (b i) = true)
    (cross : ∀ i j, i ≠ j →
      f (a i) (b j) = false ∨ f (a j) (b i) = false) :
    Fintype.card I ≤ 2^p.depth := by
  let code : I → {t // t ∈ p.paths} :=
    fun i => ⟨p.path (a i) (b i), p.path_mem (a i) (b i)⟩
  have hc : Function.Injective code := by
    intro i j he
    exact fooling_injective p f correct a b positive cross (congrArg Subtype.val he)
  have h := Fintype.card_le_of_injective code hc
  rw [Fintype.card_coe] at h
  exact h.trans (p.paths_card.trans p.leaves_bound)

end Protocol

#print axioms Protocol.rectangle
#print axioms Protocol.fooling_capacity


namespace Protocol
variable {A B : Type*}

-- Cut the actual tree at the claimed message budget. The discarded
-- tail returns false, but any run already terminating within the cap
-- has unchanged transcript and answer. This excludes unreachable deep
-- branches from falsely inflating the worst-case lower bound.
def truncate : ℕ → Protocol A B → Protocol A B
  | _, .leaf out => .leaf out
  | 0, .left _ _ _ => .leaf false
  | 0, .right _ _ _ => .leaf false
  | n+1, .left q lo hi => .left q (truncate n lo) (truncate n hi)
  | n+1, .right q lo hi => .right q (truncate n lo) (truncate n hi)

theorem truncate_depth (fuel : ℕ) (p : Protocol A B) :
    (truncate fuel p).depth ≤ fuel := by
  induction fuel generalizing p with
  | zero => cases p <;> simp [truncate,depth]
  | succ n ih =>
    cases p with
    | leaf out => simp [truncate,depth]
    | left q lo hi =>
      have hl := ih lo
      have hh := ih hi
      have hm := max_le hl hh
      simp only [truncate,depth]
      omega
    | right q lo hi =>
      have hl := ih lo
      have hh := ih hi
      have hm := max_le hl hh
      simp only [truncate,depth]
      omega

theorem truncate_exact (fuel : ℕ) (p : Protocol A B) (a : A) (b : B)
    (h : (p.path a b).length ≤ fuel) :
    (truncate fuel p).path a b = p.path a b ∧
      (truncate fuel p).answer a b = p.answer a b := by
  induction fuel generalizing p with
  | zero =>
    cases p with
    | leaf out => exact ⟨rfl,rfl⟩
    | left q lo hi => cases hq : q a <;> simp [path,hq] at h
    | right q lo hi => cases hq : q b <;> simp [path,hq] at h
  | succ n ih =>
    cases p with
    | leaf out => exact ⟨rfl,rfl⟩
    | left q lo hi =>
      cases hq : q a
      · have h' : (lo.path a b).length ≤ n := by simpa [path,hq] using h
        simpa [truncate,path,answer,hq] using ih lo h'
      · have h' : (hi.path a b).length ≤ n := by simpa [path,hq] using h
        simpa [truncate,path,answer,hq] using ih hi h'
    | right q lo hi =>
      cases hq : q b
      · have h' : (lo.path a b).length ≤ n := by simpa [path,hq] using h
        simpa [truncate,path,answer,hq] using ih lo h'
      · have h' : (hi.path a b).length ≤ n := by simpa [path,hq] using h
        simpa [truncate,path,answer,hq] using ih hi h'

theorem actual_clock_capacity {I : Type*} [Fintype I] (p : Protocol A B)
    (fuel : ℕ) (bounded : ∀ a b, (p.path a b).length ≤ fuel)
    (f : A → B → Bool) (correct : ∀ a b, p.answer a b = f a b)
    (a : I → A) (b : I → B)
    (positive : ∀ i, f (a i) (b i) = true)
    (cross : ∀ i j, i ≠ j →
      f (a i) (b j) = false ∨ f (a j) (b i) = false) :
    Fintype.card I ≤ 2^fuel := by
  have hc : ∀ u v, (truncate fuel p).answer u v = f u v :=
    fun u v => (truncate_exact fuel p u v (bounded u v)).2.trans (correct u v)
  exact (fooling_capacity (truncate fuel p) f hc a b positive cross).trans
    (pow_le_pow_right' (by norm_num) (truncate_depth fuel p))

end Protocol

#print axioms Protocol.actual_clock_capacity



namespace Protocol
variable {A B : Type*}

-- Distributional receiver: even when there is no global message cap,
-- at most 2^fuel members of a fooling family can finish within fuel.
-- Under the uniform law on I this bounds the short-run probability;
-- it does not add worst cases of different input laws.
def shortMembers {I : Type*} [Fintype I] (p : Protocol A B)
    (a : I → A) (b : I → B) (fuel : ℕ) : Finset I :=
  Finset.univ.filter (fun i => (p.path (a i) (b i)).length ≤ fuel)

theorem short_capacity {I : Type*} [Fintype I] (p : Protocol A B)
    (fuel : ℕ) (f : A → B → Bool) (correct : ∀ a b, p.answer a b = f a b)
    (a : I → A) (b : I → B)
    (positive : ∀ i, f (a i) (b i) = true)
    (cross : ∀ i j, i ≠ j →
      f (a i) (b j) = false ∨ f (a j) (b i) = false) :
    (shortMembers p a b fuel).card ≤ 2^fuel := by
  classical
  let q := truncate fuel p
  let S := shortMembers p a b fuel
  let code : {i // i ∈ S} → {t // t ∈ q.paths} :=
    fun i => ⟨q.path (a i.val) (b i.val), q.path_mem _ _⟩
  have exactPath (i : {i // i ∈ S}) :
      q.path (a i.val) (b i.val) = p.path (a i.val) (b i.val) := by
    have hi : (p.path (a i.val) (b i.val)).length ≤ fuel :=
      (Finset.mem_filter.mp i.property).2
    exact (truncate_exact fuel p _ _ hi).1
  have inj : Function.Injective code := by
    intro i j h
    apply Subtype.ext
    apply fooling_injective p f correct a b positive cross
    have hc : q.path (a i.val) (b i.val) = q.path (a j.val) (b j.val) :=
      congrArg Subtype.val h
    rw [← exactPath i, ← exactPath j]
    exact hc
  have hcard : S.card ≤ q.paths.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective code inj
  exact hcard.trans (q.paths_card.trans (q.leaves_bound.trans
    (pow_le_pow_right' (by norm_num) (truncate_depth fuel p))))

end Protocol

#print axioms Protocol.short_capacity

end DASHI.ConsumerTranscriptRectangleExact
