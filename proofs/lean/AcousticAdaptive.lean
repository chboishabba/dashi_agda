import Mathlib

/-! JMD/DASHI: incremental acoustic observations and conditioned NNLS.
    Classical finite additivity, variational inequalities and Neumann
    inverse bounds retain attribution. Source written, kernel pending. -/
open scoped BigOperators
namespace DASHI.AcousticAdaptive

-- The disjoint rank-slice acquisition must not double count a term.
theorem disjoint_projection {ι : Type*} [DecidableEq ι]
    (s t : Finset ι) (w : ι → ℝ) (h : Disjoint s t) :
    (∑ i ∈ s ∪ t, w i) = (∑ i ∈ s, w i) + (∑ i ∈ t, w i) := by
  exact Finset.sum_union h

-- Revisions of the SAME physical/model observation intersect.
theorem revision_intersection (x l u l' u' : ℝ)
    (h : l ≤ x ∧ x ≤ u) (h' : l' ≤ x ∧ x ≤ u') :
    max l l' ≤ x ∧ x ≤ min u u' :=
  ⟨max_le h.1 h'.1, le_min h.2 h'.2⟩

-- Radial optimality of NNLS yields squared predicted norm <= data dot
-- prediction. Its Cauchy bound removes any dependence on source identity.
theorem radial_norm_bound (p y : ℝ) (hp : 0 ≤ p) (hy : 0 ≤ y)
    (h : p*p ≤ p*y) : p ≤ y := by
  by_contra hn
  have hd : 0 < p-y := sub_pos.mpr (lt_of_not_ge hn)
  have hp' : 0 < p := lt_of_le_of_lt hy (lt_of_not_ge hn)
  nlinarith [mul_pos hp' hd]

-- Actual finite residual/normal-cone split used by the Rust receiver.
-- x>=0 and n>=0 with x*n=0 imply n*(x-y)<=0 for any feasible y.
theorem complement_direction (x y n : ℝ)
    (hy : 0 ≤ y) (hn : 0 ≤ n) (hc : n*x=0) :
    n*(x-y) ≤ 0 := by
  nlinarith [mul_nonneg hn hy]

-- Strong monotonicity compared with optimality of x*.
-- 'curvature' is d^T G d, 'residual' is (r+zmid-z)^T d.
-- hnormal and hopt are the two feasible normal-cone inequalities.
theorem vi_comparison (curvature residual normal optimum : ℝ)
    (he : curvature = residual+normal-optimum)
    (hnormal : normal ≤ 0) (hopt : 0 ≤ optimum) :
    curvature ≤ residual := by linarith

-- Complete scalar terminal estimate once the finite quadratic-form
-- lower bound and Cauchy-Schwarz residual estimate have been supplied.
theorem conditioned_radius (lam d r e : ℝ)
    (hlam : 0 < lam) (hd : 0 ≤ d) (hr : 0 ≤ r) (he : 0 ≤ e)
    (h : lam*d*d ≤ (r+e)*d) :
    d ≤ (r+e)/lam := by
  apply (le_div_iff₀ hlam).2
  by_contra hn
  have hgt : r+e < d*lam := lt_of_not_ge hn
  have hd' : 0 < d := by
    by_contra hnd
    have hz : d=0 := le_antisymm (le_of_not_gt hnd) hd
    rw [hz] at hgt
    linarith
  nlinarith [mul_pos (sub_pos.mpr hgt) hd']

-- Scalar form of the checked inverse norm argument. For a symmetric
-- positive definite G, an eigenvector of its least eigenvalue has
-- ||v||∞ <= ||H||∞ * lambda * ||v||∞ + rho * ||v||∞
-- using H*G and its residual. Equivalently the runtime uses G*H,
-- the right inverse / Neumann bound on G^-1.
theorem inverse_residual_lower (lam hn rho v : ℝ)
    (hh : 0 < hn) (hv : 0 < v)
    (h : v ≤ hn*lam*v+rho*v) :
    (1-rho)/hn ≤ lam := by
  apply (div_le_iff₀ hh).2
  by_contra hn'
  have hgt : lam*hn < 1-rho := lt_of_not_ge hn'
  have hp := mul_pos (sub_pos.mpr hgt) hv
  nlinarith

-- All cost-minimizing states must survive the lower-vs-upper rule.
theorem rank_retention {ι : Type*} (L C U : ι → ℝ) (i j : ι)
    (hL : ∀ k, L k ≤ C k) (hU : ∀ k, C k ≤ U k)
    (hmin : ∀ k, C i ≤ C k) : L i ≤ U j :=
  (hL i).trans ((hmin j).trans (hU j))

end DASHI.AcousticAdaptive
