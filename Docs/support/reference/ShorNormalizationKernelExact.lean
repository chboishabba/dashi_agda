import Mathlib

/-! Physical normalization geometry over any intermediate field of C.
The carrier is the formal pair algebra, not automatically a field.
This generic result contains no task-specific algorithm. -/
namespace DASHI.ShorNormalizationKernelExact
noncomputable section

variable (K : IntermediateField ℚ ℂ)

def eval (alpha : ℂ) (x : K × K) : ℂ :=
  (x.1 : ℂ) + alpha * (x.2 : ℂ)

def pairAdd (x y : K × K) : K × K := (x.1+y.1,x.2+y.2)
def pairMul (beta : K) (x y : K × K) : K × K :=
  (x.1*y.1+beta*x.2*y.2,x.1*y.2+x.2*y.1)

theorem eval_add (alpha : ℂ) (x y : K × K) :
    eval K alpha (pairAdd K x y) = eval K alpha x + eval K alpha y := by
  simp [eval,pairAdd] <;> ring

theorem eval_mul (alpha : ℂ) (beta : K) (h : alpha^2 = (beta : ℂ))
    (x y : K × K) :
    eval K alpha (pairMul K beta x y) = eval K alpha x * eval K alpha y := by
  simp [eval,pairMul]
  rw [← h]
  ring

theorem zero_outside (alpha : ℂ) (h : alpha ∉ K) (x : K × K)
    (hx : eval K alpha x = 0) : x = (0,0) := by
  have hb : x.2 = 0 := by
    by_contra hn
    have hn' : (x.2 : ℂ) ≠ 0 := by
      intro hz
      apply hn
      exact Subtype.ext hz
    have he : alpha = -(x.1 : ℂ)/(x.2 : ℂ) := by
      apply (eq_div_iff hn').2
      unfold eval at hx
      linear_combination hx
    apply h
    rw [he]
    exact K.div_mem (K.neg_mem x.1.property) x.2.property
  have ha : x.1 = 0 := by
    apply Subtype.ext
    simpa [eval,hb] using hx
  exact Prod.ext ha hb

theorem injective_outside (alpha : ℂ) (h : alpha ∉ K) :
    Function.Injective (eval K alpha) := by
  intro x y he
  have hz : eval K alpha (x.1-y.1,x.2-y.2) = 0 := by
    simp [eval] at he ⊢
    linear_combination he
  have hp := zero_outside K alpha h _ hz
  exact Prod.ext (sub_eq_zero.mp (congrArg Prod.fst hp))
    (sub_eq_zero.mp (congrArg Prod.snd hp))

def collapse (a : K) (x : K × K) : K := x.1 + a*x.2

theorem eval_inside (a : K) (x : K × K) :
    eval K (a : ℂ) x = (collapse K a x : ℂ) := by
  simp [eval,collapse]

theorem inside_eq_iff (a : K) (x y : K × K) :
    eval K (a : ℂ) x = eval K (a : ℂ) y ↔ collapse K a x = collapse K a y := by
  rw [eval_inside,eval_inside]
  exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩

theorem inside_kernel (a : K) (x : K × K) :
    eval K (a : ℂ) x = 0 ↔ x.1 = -a*x.2 := by
  have h : eval K (a : ℂ) (0,0) = 0 := by simp [eval]
  rw [← h,inside_eq_iff]
  simp only [collapse,mul_zero,add_zero]
  constructor <;> intro he <;> linear_combination he

theorem collapse_section (a : K) (z : K) : collapse K a (z,0) = z := by
  simp [collapse]

-- Equality of the physical evaluations is the actual quotient
-- relation, independently of whether alpha lies in the base.
def physicalSetoid (alpha : ℂ) : Setoid (K × K) :=
  Setoid.ker (eval K alpha)

def physicalEval (alpha : ℂ) : Quotient (physicalSetoid K alpha) → ℂ :=
  Quotient.lift (eval K alpha) (fun _ _ h => h)

theorem physicalEval_injective (alpha : ℂ) :
    Function.Injective (physicalEval K alpha) := by
  intro x y
  induction x using Quotient.inductionOn with
  | _ x =>
    induction y using Quotient.inductionOn with
    | _ y =>
      intro h
      exact Quotient.sound h

#print axioms injective_outside
#print axioms inside_kernel
#print axioms physicalEval_injective
end
end DASHI.ShorNormalizationKernelExact
