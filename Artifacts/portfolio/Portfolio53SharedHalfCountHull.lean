import Mathlib

/-! Finite scalar consequences of the shared-half insertion and capped
count hull. Source-written only; neither a Wilson theorem nor C1. -/
namespace DASHI.Portfolio53

-- For high purity the unique dominant population p has s <= p <= sqrt s.
theorem dominantWeightCap (p s : ℝ) (hs : 0 < s)
    (hp : s ≤ p) (hp2 : p^2 ≤ s) :
    p^2 / s - p ≤ 1 - Real.sqrt s := by
  have hr := Real.sq_sqrt (le_of_lt hs)
  have hrn := Real.sqrt_nonneg s
  have hpr : p ≤ Real.sqrt s := by
    by_contra! h
    have hh := mul_pos (sub_pos.mpr h)
      (show 0 < p + Real.sqrt s by linarith)
    nlinarith
  have hnonneg := mul_nonneg (sub_nonneg.mpr hpr)
    (show 0 ≤ Real.sqrt s + p - s by linarith)
  have hdiv : p^2 / s ≤ 1 - Real.sqrt s + p :=
    (div_le_iff₀ hs).2 (by nlinarith)
  linarith

-- Inward-rounded integer contrast bounds. Fix child zero's count j.
theorem fixedChildMass (m j l0 u0 l1 u1 l2 u2 : ℤ) :
    (j ≤ m ∧ l0 ≤ 3*j-m ∧ 3*j-m ≤ u0 ∧
      l1 ≤ 2*m-3*j ∧ 2*m-3*j ≤ u1 ∧ l2 ≤ -m ∧ -m ≤ u2) ↔
    (max j (max (3*j-u0) (max ((l1+3*j+1)/2) (-u2))) ≤ m ∧
      m ≤ min (3*j-l0) (min ((u1+3*j)/2) (-l2))) := by
  omega

-- A hull need not be filled. Only outward inclusion is consumed here.
theorem mergeHullSound (m1 m2 L1 U1 L2 U2 L U : ℤ)
    (h1 : L1 ≤ m1 ∧ m1 ≤ U1) (h2 : L2 ≤ m2 ∧ m2 ≤ U2)
    (hl : L ≤ L1+L2) (hu : U1+U2 ≤ U) :
    L ≤ m1+m2 ∧ m1+m2 ≤ U := by omega

theorem disjointHullExcludes (m L U ml mu : ℤ)
    (h : L ≤ m ∧ m ≤ U) (p : ml ≤ m ∧ m ≤ mu)
    (disjoint : U < ml ∨ mu < L) : False := by omega

end DASHI.Portfolio53
