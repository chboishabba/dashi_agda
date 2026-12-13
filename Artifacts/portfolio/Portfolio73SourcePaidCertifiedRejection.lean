import Mathlib

/- Portfolio 73: source-written scalar receivers.
   The original source matching, spectral measure, and Gevrey admission
   remain analytical source obligations. No kernel replay claimed. -/
namespace Portfolio73

theorem active_quadratic {R : Type*} [CommRing R] (c d : R) :
    (c+d)^2-c^2-d^2 = 2*c*d := by ring

theorem scalar_primal_dual_gap (k y : ℝ) :
    k^2-(2*y*k-y^2) = (k-y)^2 := by ring

theorem regret_bound (actual best lower upper : ℝ)
    (ha : lower ≤ actual) (hb : best ≤ upper) :
    best-actual ≤ upper-lower := by linarith

theorem retained_block_capacity (m n b : ℕ) (hb : b ≤ m) :
    (m-b)+n+b = m+n := by omega

theorem band_occupation_complement (v r : ℝ) :
    1-v^2*r = (1-v^2)+v^2*(1-r) := by ring

end Portfolio73
