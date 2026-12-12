import Mathlib

/-! JMD/DASHI. Fixed linear reference minimality on the rational
81-child conditional-average fibre. Classical finite dimensional
linear algebra and polarization. Fin 81 is the enumerated four-trit
carrier; cross-language Field/Fin enumeration transport remains separate.
Source-written, no kernel acceptance claimed. -/

open scoped BigOperators
namespace DASHI.E8Reference

def Field (n : ℕ) := Fin n → ℚ

def energy (f : Field n) : ℚ :=
  (∑ i, (f i)^2) / (n : ℚ)

def reads (rows : Fin k → Fin n → ℚ) : Field n →ₗ[ℚ] Field k where
  toFun f j := ∑ i, f i * rows j i
  map_add' f g := by
    funext j
    simp [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c f := by
    funext j
    simp [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem energy_neg (f : Field n) : energy (-f) = energy f := by
  unfold energy
  simp [Pi.neg_apply]

-- An even energy observation cannot repair a linear null direction.
theorem linear_injective_of_energy_separation
    (L : Field n →ₗ[ℚ] Field k)
    (sep : ∀ f g, L f = L g → energy f = energy g → f = g) :
    Function.Injective L := by
  intro f g heq
  let h : Field n := f - g
  have hzero : L h = 0 := by
    simp [h, map_sub, heq]
  have hneg : L h = L (-h) := by
    rw [map_neg, hzero, neg_zero]
  have same : h = -h := sep h (-h) hneg (energy_neg h).symm
  have hz : h = 0 := by
    funext i
    have hi := congrFun same i
    change h i = -(h i) at hi
    change h i = 0
    linarith
  exact sub_eq_zero.mp hz

theorem coordinate_lower_bound
    (L : Field n →ₗ[ℚ] Field k)
    (sep : ∀ f g, L f = L g → energy f = energy g → f = g) :
    n ≤ k := by
  have hinj := linear_injective_of_energy_separation L sep
  let e := LinearEquiv.ofInjective L hinj
  have he : Module.finrank ℚ (Field n) =
      Module.finrank ℚ (LinearMap.range L) := e.finrank_eq
  have hle : Module.finrank ℚ (LinearMap.range L) ≤
      Module.finrank ℚ (Field k) := Submodule.finrank_le _
  have h := he.le.trans hle
  simpa [Field, Module.finrank_pi] using h

-- Row zero is the retained normalized conditional mean. The m other
-- rows are arbitrary fixed signed normalized inner-product references.
def fibreRows (refs : Fin m → Fin 81 → ℚ) : Fin (m+1) → Fin 81 → ℚ :=
  fun j i => Fin.cases (1/81) (fun k => refs k i / 81) j

def observe (refs : Fin m → Fin 81 → ℚ) :=
  reads (fibreRows refs)

theorem mean_read (refs : Fin m → Fin 81 → ℚ) (f : Field 81) :
    observe refs f 0 = (∑ i, f i * (1/81 : ℚ)) := by
  rfl

theorem reference_read (refs : Fin m → Fin 81 → ℚ)
    (f : Field 81) (j : Fin m) :
    observe refs f j.succ = (∑ i, f i * (refs j i / 81)) := by
  rfl

theorem eighty_necessary (refs : Fin m → Fin 81 → ℚ)
    (sep : ∀ f g, observe refs f = observe refs g →
      energy f = energy g → f = g) : 80 ≤ m := by
  have h : 81 ≤ m+1 := coordinate_lower_bound (observe refs) sep
  omega


-- Constructive upper bound on the same 81-coordinate carrier:
-- a mean and 80 signed differences to the first coordinate.
def anchoredMean (f : Field 81) : ℚ := (∑ i, f i) / 81
def anchoredDiff (f : Field 81) (j : Fin 80) : ℚ := f j.succ - f 0

def anchoredBase (m : ℚ) (d : Field 80) : ℚ := m - (∑ j, d j) / 81
def anchoredReopen (m : ℚ) (d : Field 80) : Field 81 :=
  Fin.cases (anchoredBase m d) (fun j => anchoredBase m d + d j)

theorem anchored_base_exact (f : Field 81) :
    anchoredBase (anchoredMean f) (anchoredDiff f) = f 0 := by
  unfold anchoredBase anchoredMean anchoredDiff
  rw [Fin.sum_univ_succ, Finset.sum_sub_distrib]
  simp
  ring

theorem anchored_reopen_exact (f : Field 81) :
    anchoredReopen (anchoredMean f) (anchoredDiff f) = f := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [anchoredReopen, anchored_base_exact]
  · simp [anchoredReopen, anchored_base_exact, anchoredDiff]
    <;> ring

theorem anchored_separates (f g : Field 81)
    (hm : anchoredMean f = anchoredMean g)
    (hd : anchoredDiff f = anchoredDiff g) : f = g := by
  rw [← anchored_reopen_exact f, hm, hd, anchored_reopen_exact g]

-- Same normalized finite energy on arbitrary positive arity.
-- The squared difference inequality is the arithmetic leaf needed by
-- the original conductor max-cutoff construction; no Field/Fin
-- enumeration or Agda tail-budget transport is asserted here.
theorem energy_difference_le {n : ℕ} (f g : Field n) :
    energy (f - g) ≤ 2 * energy f + 2 * energy g := by
  have h : (∑ i : Fin n, ((f - g) i)^2) ≤
      ∑ i : Fin n, (2 * (f i)^2 + 2 * (g i)^2) := by
    apply Finset.sum_le_sum
    intro i _
    change (f i - g i)^2 ≤ 2 * (f i)^2 + 2 * (g i)^2
    nlinarith [sq_nonneg (f i + g i)]
  unfold energy
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h
  calc
    _ ≤ ((2 * ∑ i, (f i)^2) + (2 * ∑ i, (g i)^2)) / (n : ℚ) :=
      div_le_div_of_nonneg_right h (by positivity)
    _ = _ := by ring


-- The original zero-trit address is rank 40. Pull back along a
-- literal permutation instead of identifying that address with rank 0.
def centeredPermutation : Equiv.Perm (Fin 81) := Equiv.swap 0 40

def pullback (p : Equiv.Perm (Fin n)) (f : Field n) : Field n :=
  fun i => f (p i)

theorem pullback_sum (p : Equiv.Perm (Fin n)) (f : Field n) :
    (∑ i, pullback p f i) = ∑ i, f i := by
  exact p.bijective.sum_comp f

theorem pullback_inner (p : Equiv.Perm (Fin n)) (f g : Field n) :
    (∑ i, pullback p f i * pullback p g i) = ∑ i, f i * g i := by
  exact p.bijective.sum_comp (fun i => f i * g i)

theorem pullback_energy (p : Equiv.Perm (Fin n)) (f : Field n) :
    energy (pullback p f) = energy f := by
  unfold energy
  rw [show (∑ i, (pullback p f i)^2) = ∑ i, (f i)^2 from
    p.bijective.sum_comp (fun i => (f i)^2)]

theorem centered_zero : centeredPermutation 0 = (40 : Fin 81) := by
  simp [centeredPermutation]

def centeredDiff (f : Field 81) (j : Fin 80) : ℚ :=
  f (centeredPermutation j.succ) - f 40

def centeredReopen (m : ℚ) (d : Field 80) : Field 81 :=
  pullback centeredPermutation.symm (anchoredReopen m d)

theorem centered_reopen_exact (f : Field 81) :
    centeredReopen (anchoredMean f) (centeredDiff f) = f := by
  have hm : anchoredMean (pullback centeredPermutation f) = anchoredMean f := by
    unfold anchoredMean
    rw [pullback_sum]
  have hd : anchoredDiff (pullback centeredPermutation f) = centeredDiff f := by
    funext j
    simp [anchoredDiff, centeredDiff, pullback, centered_zero]
  unfold centeredReopen
  rw [← hm, ← hd, anchored_reopen_exact]
  funext i
  simp [pullback]

theorem centered_separates (f g : Field 81)
    (hm : anchoredMean f = anchoredMean g)
    (hd : centeredDiff f = centeredDiff g) : f = g := by
  rw [← centered_reopen_exact f, hm, hd, centered_reopen_exact g]

end DASHI.E8Reference
