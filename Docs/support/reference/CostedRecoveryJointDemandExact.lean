import Mathlib

/-!
Shared #1548 / #1559 mathematical resource weld.
Classical potential accounting, finite weighted sums and decoder-fibre
cardinality. The actual step producer, its measured cost, and the
consumer-required discriminator are explicit premises. No SAT solver,
MCSP lower bound, cryptographic recovery, or physical cost is asserted.
-/
namespace DASHI.CostedRecoveryJointDemandExact

inductive StepResult (S W : Type*) where
  | done (w : W) (cost : ℕ)
  | advance (next : S) (cost : ℕ)

def run {S W : Type*} (step : S → StepResult S W) :
    ℕ → S → Option (W × ℕ)
  | 0, _ => none
  | fuel+1, s =>
    match step s with
    | .done w c => some (w,c)
    | .advance t c => (run step fuel t).map (fun r => (r.1,c+r.2))

-- The producer is one uniform function. It is not obtained by choosing
-- an existentially inhabited child at each step. The cost must include
-- acquisition and verification as well as the actual transition.
structure PaidDescent {S W : Type*} (step : S → StepResult S W)
    (good : S → Prop) (valid : W → Prop) (potential : S → ℕ) : Prop where
  done_sound : ∀ s w c, good s → step s = .done w c →
    valid w ∧ c ≤ potential s
  advance_sound : ∀ s t c, good s → step s = .advance t c →
    good t ∧ 0 < c ∧ c + potential t ≤ potential s

theorem complete_with_fuel {S W : Type*}
    (step : S → StepResult S W) (good : S → Prop) (valid : W → Prop)
    (potential : S → ℕ) (paid : PaidDescent step good valid potential)
    (fuel : ℕ) (s : S) (hs : good s) (hf : potential s < fuel) :
    ∃ w c, run step fuel s = some (w,c) ∧ valid w ∧ c ≤ potential s := by
  induction fuel generalizing s with
  | zero => omega
  | succ fuel ih =>
    cases he : step s with
    | done w c =>
      obtain ⟨hv,hc⟩ := paid.done_sound s w c hs he
      exact ⟨w,c,by simp [run,he],hv,hc⟩
    | advance t c =>
      obtain ⟨ht,hpos,hbudget⟩ := paid.advance_sound s t c hs he
      have hf' : potential t < fuel := by omega
      obtain ⟨w,d,hr,hv,hd⟩ := ih t ht hf'
      exact ⟨w,c+d,by simp [run,he,hr],hv,by omega⟩

theorem complete_budget {S W : Type*}
    (step : S → StepResult S W) (good : S → Prop) (valid : W → Prop)
    (potential : S → ℕ) (paid : PaidDescent step good valid potential)
    (s : S) (hs : good s) :
    ∃ w c, run step (potential s+1) s = some (w,c) ∧
      valid w ∧ c ≤ potential s :=
  complete_with_fuel step good valid potential paid _ s hs (by omega)

section Demand
open scoped BigOperators
variable {X C : Type*} [Fintype X] [Fintype C]

def expected (mu : X → ℝ) (cost : X → ℝ) : ℝ := ∑ x, mu x * cost x

-- Each J c x is a charge on the SAME original execution x.
-- If cuts overlap, their charges must first be apportioned so that
-- this pointwise budget is true. No separate marginal execution may
-- be substituted for a charge on x.
theorem joint_budget (mu : X → ℝ) (J : C → X → ℝ)
    (clock : X → ℝ) (hm : ∀ x, 0 ≤ mu x)
    (budget : ∀ x, (∑ c, J c x) ≤ clock x) :
    (∑ c, expected mu (J c)) ≤ expected mu clock := by
  unfold expected
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (budget x) (hm x)

-- Different ensembles have different input measures nu c. A common
-- measure must dominate their weighted densities pointwise; without
-- this payment, separate expected lower bounds cannot be added.
theorem dominated_demands (mu : X → ℝ) (nu : C → X → ℝ)
    (alpha demand : C → ℝ) (J : C → X → ℝ) (clock : X → ℝ)
    (hm : ∀ x, 0 ≤ mu x) (ha : ∀ c, 0 ≤ alpha c)
    (hj : ∀ c x, 0 ≤ J c x)
    (density : ∀ c x, alpha c * nu c x ≤ mu x)
    (localDemand : ∀ c, demand c ≤ expected (nu c) (J c))
    (budget : ∀ x, (∑ c, J c x) ≤ clock x) :
    (∑ c, alpha c * demand c) ≤ expected mu clock := by
  calc
    (∑ c, alpha c * demand c) ≤ ∑ c, expected mu (J c) := by
      apply Finset.sum_le_sum
      intro c _
      calc
        alpha c * demand c ≤ alpha c * expected (nu c) (J c) :=
          mul_le_mul_of_nonneg_left (localDemand c) (ha c)
        _ = ∑ x, (alpha c * nu c x) * J c x := by
          unfold expected
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _
          ring
        _ ≤ expected mu (J c) :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (density c x) (hj c x)
    _ ≤ expected mu clock := joint_budget mu J clock hm budget

-- A normalized common distribution turns expected cost into a
-- lower bound on worst-case cost, without changing execution model.
theorem expected_le_clock (mu : X → ℝ) (clock : X → ℝ) (B : ℝ)
    (hm : ∀ x, 0 ≤ mu x) (hn : (∑ x, mu x) = 1)
    (hB : ∀ x, clock x ≤ B) : expected mu clock ≤ B := by
  calc
    expected mu clock ≤ ∑ x, mu x * B :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hB x) (hm x)
    _ = B := by rw [← Finset.sum_mul, hn, one_mul]

end Demand

section Decoder
variable {X Z T Y : Type*} [DecidableEq T] [DecidableEq Y]

-- Local side information is fixed on the fibre. Only distinguishable
-- values of the consumer-required output count, not all inputs or all
-- recorded history. The decoder equality is the missing semantic
-- premise for any proposed MCSP discriminator.
theorem decoder_fibre_capacity (E : Finset X)
    (sideInfo : X → Z) (transcript : X → T) (required : X → Y)
    (decode : Z → T → Y) (z : Z)
    (side : ∀ x ∈ E, sideInfo x = z)
    (correct : ∀ x ∈ E, decode (sideInfo x) (transcript x) = required x) :
    (E.image required).card ≤ (E.image transcript).card := by
  have hsub : E.image required ⊆ (E.image transcript).image (decode z) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_image.mpr ⟨transcript x,Finset.mem_image.mpr ⟨x,hx,rfl⟩,?_⟩
    simpa only [side x hx] using correct x hx
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

end Decoder

#print axioms complete_budget
#print axioms joint_budget
#print axioms dominated_demands
#print axioms decoder_fibre_capacity
end DASHI.CostedRecoveryJointDemandExact
