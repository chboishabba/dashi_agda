import AdaptiveCutDemandExact
import Mathlib

/-! Section109: weighted compatible-receipt capacity. Arbitrary donor
laws are permitted: only a genuine incompatible cross splice in the
full original language is a separation. No entropy or clock theorem
is inferred from a selected ensemble being different. -/
namespace DASHI.WeightedSpliceCapacityExact
open scoped BigOperators

section Capacity
variable {X Z R : Type*} [DecidableEq X]

/-- Any two words of one compatible receipt class are nonconflicting.
The exact original execution splice law must be provided. -/
theorem sameReceiptCompatible
    (E : Finset X) (side : X → Z) (receipt : X → R)
    (mix : X → X → X) (low : X → Prop)
    (reopen : ∀ a ∈ E, ∀ b ∈ E, side a = side b →
      receipt a = receipt b → low (mix a b))
    (a b : X) (ha : a ∈ E) (hb : b ∈ E)
    (hs : side a = side b) (hr : receipt a = receipt b) :
    low (mix a b) ∧ low (mix b a) :=
  ⟨reopen a ha b hb hs hr,reopen b hb a ha hs.symm hr.symm⟩

/-- An explicit incompatibility-neighbourhood upper bound on the
mass of the original receipt class. The law need not be uniform. -/
theorem receiptMassLeNeighbour
    (E C N : Finset X) (weight : X → ℝ)
    (nonneg : ∀ x, 0 ≤ weight x)
    (anchor : X) (side : X → Z) (receipt : X → R)
    (mix : X → X → X) (low : X → Prop)
    (ha : anchor ∈ E)
    (reopen : ∀ a ∈ E, ∀ b ∈ E, side a = side b →
      receipt a = receipt b → low (mix a b))
    (classLaw : ∀ x ∈ C, x ∈ E ∧ side x = side anchor ∧
      receipt x = receipt anchor)
    (neighbourLaw : ∀ x ∈ E, side x = side anchor →
      low (mix anchor x) → low (mix x anchor) → x ∈ N) :
    (∑ x ∈ C, weight x) ≤ ∑ x ∈ N, weight x := by
  have sub : C ⊆ N := by
    intro x hx
    obtain ⟨he,hs,hr⟩ := classLaw x hx
    obtain ⟨h1,h2⟩ := sameReceiptCompatible E side receipt mix low
      reopen anchor x ha he hs.symm hr.symm
    exact neighbourLaw x he hs h1 h2
  exact Finset.sum_le_sum_of_subset_of_nonneg sub (fun x _ _ => nonneg x)

/-- Pointwise rectangle capacity implies the corresponding cardinality
bound on a receipt class, without assuming the whole donor set is closed. -/
theorem receiptCardLeCapacity (C rect : Finset X) (cap : ℕ)
    (included : C ⊆ rect) (bound : rect.card ≤ cap) :
    C.card ≤ cap :=
  (Finset.card_le_card included).trans bound

end Capacity
#print axioms receiptMassLeNeighbour
end DASHI.WeightedSpliceCapacityExact
