import Mathlib.Analysis.Fourier.ZMod
import Mathlib

/-!
Johl Brown / DASHI: Fourier completeness on the actual four ramified
Smith pairs of the E8 refinement quotient. Classical finite abelian
duality/DFT and Mathlib (David Loeffler, CircleAddChar and ZMod DFT)
retain attribution. No new pi or primitive-root definition.
Compare T5E8RectangularPeriodExact, T5E8UnimodularDualExact and
GeometricFourierFinitePeriodQuotientExact (PR #1576).
Source-written; exact-head Lean elaboration remains a separate gate.
-/
namespace DASHI.T5E8RectangularFourier
noncomputable section
open scoped BigOperators

abbrev Rect (M N : ℕ) := Fin 4 → ZMod M × ZMod N
abbrev PairLattice := Fin 4 → ℤ × ℤ

variable {M N : ℕ} [NeZero M] [NeZero N]

/-- Literal four-pair product of the existing canonical scalar character. -/
def phase (k x : Rect M N) : ℂ :=
  ∏ i : Fin 4, ZMod.stdAddChar ((k i).1 * (x i).1) *
    ZMod.stdAddChar ((k i).2 * (x i).2)

theorem phase_zero (k : Rect M N) : phase k 0 = 1 := by
  simp [phase, AddChar.map_zero_eq_one]

theorem phase_add (k x y : Rect M N) :
    phase k (x+y) = phase k x * phase k y := by
  classical
  unfold phase
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, mul_add,
    AddChar.map_add_eq_mul]
  ring

theorem phase_symm (k x : Rect M N) : phase k x = phase x k := by
  unfold phase
  apply Finset.prod_congr rfl
  intro i hi
  rw [mul_comm (k i).1 (x i).1, mul_comm (k i).2 (x i).2]

def character (k : Rect M N) : AddChar (Rect M N) ℂ where
  toFun := phase k
  map_zero_eq_one' := phase_zero k
  map_add_eq_mul' := phase_add k

theorem phase_sub (k x y : Rect M N) :
    phase k (x-y) = phase k x * phase k (-y) := by
  rw [sub_eq_add_neg, phase_add]

def probe (i : Fin 4) (p : ZMod M × ZMod N) : Rect M N :=
  fun j => if j = i then p else 0

theorem phase_probe (k : Rect M N) (i : Fin 4) (p : ZMod M × ZMod N) :
    phase k (probe i p) =
    ZMod.stdAddChar ((k i).1 * p.1) * ZMod.stdAddChar ((k i).2 * p.2) := by
  classical
  unfold phase
  rw [Finset.prod_eq_single i]
  · simp [probe]
  · intro j hj hji
    simp [probe, hji, AddChar.map_zero_eq_one]
  · simp

/-- Eight actual coordinate probes force the entire dual label. -/
theorem character_injective : Function.Injective (character (M := M) (N := N)) := by
  intro k l h
  funext i
  have hx := DFunLike.congr_fun h (probe i ((1 : ZMod M), (0 : ZMod N)))
  have hy := DFunLike.congr_fun h (probe i ((0 : ZMod M), (1 : ZMod N)))
  change phase k _ = phase l _ at hx hy
  rw [phase_probe, phase_probe] at hx hy
  simp only [Prod.fst_mk, Prod.snd_mk, mul_one, mul_zero,
    AddChar.map_zero_eq_one, one_mul, mul_one] at hx hy
  exact Prod.ext (ZMod.injective_stdAddChar hx) (ZMod.injective_stdAddChar hy)

theorem character_zero : character (0 : Rect M N) = 0 := by
  apply AddChar.ext
  intro x
  change phase 0 x = 1
  rw [phase_symm, phase_zero]

theorem character_eq_zero (k : Rect M N) : character k = 0 ↔ k = 0 := by
  constructor
  · intro h
    exact character_injective (h.trans character_zero.symm)
  · rintro rfl
    exact character_zero

theorem sum_phase (k : Rect M N) :
    (∑ x : Rect M N, phase k x) =
    if k = 0 then (Fintype.card (Rect M N) : ℂ) else 0 := by
  classical
  change (∑ x, character k x) = _
  rw [AddChar.sum_eq_ite, character_eq_zero]

theorem orthogonal (x y : Rect M N) :
    (∑ k : Rect M N, phase k x * phase k (-y)) =
    if x = y then (Fintype.card (Rect M N) : ℂ) else 0 := by
  classical
  calc
    _ = ∑ k : Rect M N, phase (x-y) k := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [phase_symm (x-y) k, phase_sub]
    _ = _ := by rw [sum_phase, sub_eq_zero]

def forward (f : Rect M N → ℂ) (k : Rect M N) : ℂ :=
  ∑ x : Rect M N, phase k (-x) * f x

def inverse (g : Rect M N → ℂ) (x : Rect M N) : ℂ :=
  (Fintype.card (Rect M N) : ℂ)⁻¹ *
    ∑ k : Rect M N, phase k x * g k

theorem card_ne : (Fintype.card (Rect M N) : ℂ) ≠ 0 := by
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

theorem inverse_forward (f : Rect M N → ℂ) : inverse (forward f) = f := by
  classical
  funext x
  unfold inverse forward
  calc
    _ = (Fintype.card (Rect M N) : ℂ)⁻¹ *
        ∑ k : Rect M N, ∑ y : Rect M N,
          (phase k x * phase k (-y)) * f y := by
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y hy
      ring
    _ = (Fintype.card (Rect M N) : ℂ)⁻¹ *
        ∑ y : Rect M N, (∑ k : Rect M N, phase k x * phase k (-y)) * f y := by
      rw [Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro y hy
      rw [Finset.sum_mul]
    _ = f x := by
      simp only [orthogonal, ite_mul, zero_mul]
      rw [Finset.sum_ite_eq]
      simp [card_ne, ← mul_assoc]

theorem forward_injective : Function.Injective (forward (M := M) (N := N)) :=
  Function.LeftInverse.injective inverse_forward

theorem forward_inverse (g : Rect M N → ℂ) : forward (inverse g) = g := by
  classical
  funext k
  unfold forward inverse
  calc
    _ = (Fintype.card (Rect M N) : ℂ)⁻¹ *
      ∑ x : Rect M N, ∑ l : Rect M N,
        (phase k (-x) * phase l x) * g l := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro l hl
      ring
    _ = (Fintype.card (Rect M N) : ℂ)⁻¹ *
      ∑ l : Rect M N, (∑ x : Rect M N, phase x l * phase x (-k)) * g l := by
      rw [Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro l hl
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x hx
      have hh : phase k (-x) = phase x (-k) := by
        change character k (-x) = character x (-k)
        rw [AddChar.map_neg_eq_inv, AddChar.map_neg_eq_inv]
        change (phase k x)⁻¹ = (phase x k)⁻¹
        rw [phase_symm]
      rw [hh, phase_symm l x]
      ring
    _ = g k := by
      simp only [orthogonal, ite_mul, zero_mul]
      rw [Finset.sum_ite_eq']
      simp [card_ne, ← mul_assoc]

/-- Not merely a selected family of characters: every complex-valued
additive character is one of these exact coordinate labels. -/
theorem character_surjective : Function.Surjective (character (M := M) (N := N)) := by
  classical
  intro ψ
  by_contra h
  have hz : forward (fun x => ψ x) = 0 := by
    funext k
    unfold forward
    change (∑ x : Rect M N, character k (-x) * ψ x) = 0
    have hn : ψ - character k ≠ 0 := by
      intro he
      exact h ⟨k, (sub_eq_zero.mp he).symm⟩
    rw [← (AddChar.sum_eq_zero_iff_ne_zero).2 hn]
    apply Finset.sum_congr rfl
    intro x hx
    rw [AddChar.sub_apply, mul_comm]
  have hh := congrFun (inverse_forward (fun x => ψ x)) 0
  rw [hz] at hh
  simpa [inverse, AddChar.map_zero_eq_one] using hh

def dualEquiv : Rect M N ≃ AddChar (Rect M N) ℂ :=
  Equiv.ofBijective character ⟨character_injective, character_surjective⟩

def fourierEquiv : (Rect M N → ℂ) ≃ (Rect M N → ℂ) where
  toFun := forward
  invFun := inverse
  left_inv := inverse_forward
  right_inv := forward_inverse

/-- Original rectangular periods: four copies of 3^j by 3^j or
3^j by 3^(j+1), as constructed in T5E8RectangularPeriodExact. -/
def periodX (j : ℕ) : ℕ := 3^j
def periodY (j : ℕ) (odd : Bool) : ℕ := if odd then 3^(j+1) else 3^j

instance (j : ℕ) : NeZero (periodX j) := ⟨by unfold periodX; positivity⟩
instance (j : ℕ) (odd : Bool) : NeZero (periodY j odd) := ⟨by cases odd <;> simp [periodY]⟩

abbrev Depth (j : ℕ) (odd : Bool) := Rect (periodX j) (periodY j odd)

theorem depth_card (j : ℕ) (odd : Bool) :
    Fintype.card (Depth j odd) = 81^(2*j + if odd then 1 else 0) := by
  calc
    _ = (periodX j * periodY j odd)^4 := by
      simp [Depth, Rect, Fintype.card_pi, Fintype.card_prod, ZMod.card]
    _ = _ := by
      cases odd <;> simp only [periodX, periodY, Bool.false_eq_true, if_false, if_true, Nat.add_zero]
      · rw [← pow_add, ← pow_mul, show (81 : ℕ) = 3^4 by decide, ← pow_mul]
        congr 1 <;> omega
      · rw [← pow_add, ← pow_mul, show (81 : ℕ) = 3^4 by decide, ← pow_mul]
        congr 1 <;> omega

/-- The integer lift is the SAME four Smith pairs, no new phase chart. -/
def reduce (x : PairLattice) : Rect M N :=
  fun i => ((x i).1, (x i).2)

def lift (x : Rect M N) : PairLattice :=
  fun i => ((x i).1.val, (x i).2.val)

theorem reduce_lift (x : Rect M N) : reduce (lift x) = x := by
  funext i
  apply Prod.ext <;> simp [reduce, lift, ZMod.natCast_zmod_val]

theorem reduce_surjective : Function.Surjective (reduce (M := M) (N := N)) :=
  fun x => ⟨lift x, reduce_lift x⟩

theorem reduce_add (x y : PairLattice) :
    reduce (M := M) (N := N) (x+y) = reduce x + reduce y := by
  funext i
  apply Prod.ext <;> simp [reduce]

theorem reduce_eq_iff (x y : PairLattice) :
    reduce (M := M) (N := N) x = reduce y ↔
    ∀ i, (M : ℤ) ∣ (y i).1-(x i).1 ∧ (N : ℤ) ∣ (y i).2-(x i).2 := by
  constructor
  · intro h i
    have e := congrFun h i
    exact ⟨(ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (congrArg Prod.fst e),
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (congrArg Prod.snd e)⟩
  · intro h
    funext i
    exact Prod.ext ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr (h i).1)
      ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr (h i).2)

-- Character sufficiency is bidirectional: all actual scalar characters
-- distinguish every quotient class. Retaining a smaller observation
-- loses some consumer unless it has the same quotient kernel.
theorem quotient_detected (x y : PairLattice) :
    (∀ k : Rect M N, phase k (reduce x) = phase k (reduce y)) ↔
    reduce (M := M) (N := N) x = reduce y := by
  constructor
  · intro h
    apply character_injective
    apply AddChar.ext
    intro k
    change phase (reduce x) k = phase (reduce y) k
    rw [phase_symm (reduce x) k, phase_symm (reduce y) k]
    exact h k
  · intro h k
    rw [h]

end
end DASHI.T5E8RectangularFourier
