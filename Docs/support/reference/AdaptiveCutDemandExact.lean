import JointDemandEnvelopeExact
import Mathlib

/-! Section108: full-language rectangles and actual common-law cut demands.
The splice producer and its original execution law are explicit. No
universal MCSP discriminator, polynomial recovery, or lower bound assumed. -/
namespace DASHI.AdaptiveCutDemandExact
open DASHI.CostedRecoveryJointDemandExact
open DASHI.JointDemandEnvelopeExact
open scoped BigOperators

section Rectangles
variable {X L R : Type*} [DecidableEq L] [DecidableEq R]

-- The local receipt fibre admits arbitrary compatible left/right donors.
-- This is the actual closure premise, not a general assertion about
-- selected accepting ensembles.
theorem rectangle_image (E : Finset X) (left : X → L) (right : X → R)
    (mix : X → X → X)
    (closed : ∀ a ∈ E, ∀ b ∈ E, mix a b ∈ E)
    (left_exact : ∀ a b, left (mix a b) = left a)
    (right_exact : ∀ a b, right (mix a b) = right b) :
    E.image (fun x => (left x, right x)) =
      (E.image left).product (E.image right) := by
  classical
  ext z
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_product.mpr
      ⟨Finset.mem_image.mpr ⟨x,hx,rfl⟩,
       Finset.mem_image.mpr ⟨x,hx,rfl⟩⟩
  · intro h
    obtain ⟨hl,hr⟩ := Finset.mem_product.mp h
    obtain ⟨a,ha,ea⟩ := Finset.mem_image.mp hl
    obtain ⟨b,hb,eb⟩ := Finset.mem_image.mp hr
    apply Finset.mem_image.mpr
    refine ⟨mix a b, closed a ha b hb, ?_⟩
    exact Prod.ext ((left_exact a b).trans ea)
      ((right_exact a b).trans eb)

end Rectangles

section SpliceDecoder
variable {X Z R Y : Type*}

-- Derive the shared consumer kernel from a genuine incompatible splice.
-- The hard producer is the separating relation on the FULL language;
-- a selected family being different is not enough.
theorem splice_sufficient (E : Finset X) (side : X → Z)
    (receipt : X → R) (required : X → Y) (mix : X → X → X)
    (low : X → Prop)
    (closed : ∀ a ∈ E, ∀ b ∈ E, side a = side b →
      receipt a = receipt b → low (mix a b))
    (separates : ∀ a ∈ E, ∀ b ∈ E, side a = side b →
      required a ≠ required b → ¬ low (mix a b)) :
    sufficient E side receipt required := by
  intro a ha b hb hs hr
  by_contra hn
  exact separates a ha b hb hs hn (closed a ha b hb hs hr)

theorem splice_decoder (E : Finset X) (side : X → Z)
    (receipt : X → R) (required : X → Y) (mix : X → X → X)
    (low : X → Prop) (defaultValue : Y)
    (closed : ∀ a ∈ E, ∀ b ∈ E, side a = side b →
      receipt a = receipt b → low (mix a b))
    (separates : ∀ a ∈ E, ∀ b ∈ E, side a = side b →
      required a ≠ required b → ¬ low (mix a b)) :
    ∃ decode : Z → R → Y, ∀ x ∈ E,
      decode (side x) (receipt x) = required x :=
  (decoder_iff_sufficient E side receipt required defaultValue).2
    (splice_sufficient E side receipt required mix low closed separates)

end SpliceDecoder

section CommonLaw
variable {X C : Type*} [Fintype X] [Fintype C]

-- Entropy/encoding payment is supplied as the local inequality.
-- The one stop bit per fixed cut and each crossing-row bit are charged.
-- Same original law at every cut; no marginal stacking.
theorem cut_budget (mu : X → ℝ) (J : C → X → ℝ)
    (clock : X → ℝ) (d : C → ℝ) (bits : ℝ)
    (hm : ∀ x, 0 ≤ mu x) (hb : 0 ≤ bits)
    (local : ∀ c, d c ≤ 1 + bits * expected mu (J c))
    (budget : ∀ x, (∑ c, J c x) ≤ clock x) :
    (∑ c, d c) ≤ (Fintype.card C : ℝ) + bits * expected mu clock := by
  calc
    (∑ c, d c) ≤ ∑ c, (1 + bits * expected mu (J c)) :=
      Finset.sum_le_sum fun c _ => local c
    _ = (Fintype.card C : ℝ) + bits * (∑ c, expected mu (J c)) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp
    _ ≤ _ := add_le_add_left
      (mul_le_mul_of_nonneg_left (joint_budget mu J clock hm budget) hb) _

end CommonLaw
#print axioms rectangle_image
#print axioms splice_decoder
#print axioms cut_budget
end DASHI.AdaptiveCutDemandExact
