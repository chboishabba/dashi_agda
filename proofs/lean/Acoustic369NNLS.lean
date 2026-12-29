import Mathlib

/-! JMD/DASHI: acoustic 369 and classical NNLS algebra.
    Phase cycling, real FFT packing, Lawson-Hanson and Mauch-Dixon
    retain prior-art attribution. Kernel acceptance pending. -/
open scoped BigOperators
namespace DASHI.Acoustic369

theorem antipodal_recovery (a b : ℂ) :
    ((a+b)-(-a+b))/2 = a ∧ ((a+b)+(-a+b))/2 = b := by
  constructor <;> ring

theorem block_reconstruct (c0 c1 c2 d0 d1 d2 : ℂ) :
    let row := d0+d1+d2
    let col0 := c0+d0
    let col1 := c1+d1
    let col2 := c2+d2
    let d0' := row-d1-d2
    d0'=d0 ∧ col0-d0'=c0 ∧ col1-d1=c1 ∧ col2-d2=c2 := by
  dsimp
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

-- Two independent kernel parameters per 2x3 compatible residue block.
theorem block_kernel (c0 c1 c2 d0 d1 d2 : ℂ)
    (hrow : d0+d1+d2=0) (h0 : c0+d0=0)
    (h1 : c1+d1=0) (h2 : c2+d2=0) :
    d0= -d1-d2 ∧ c0=d1+d2 ∧ c1= -d1 ∧ c2= -d2 := by
  constructor
  · linear_combination hrow
  constructor
  · linear_combination h0-hrow
  constructor
  · linear_combination h1
  · linear_combination h2

-- E and O are even and odd transforms. The reflected conjugate
-- equals E-iO for real time-domain input.
theorem real_pack_recover (E O w : ℂ) :
    let a := E+Complex.I*O
    let b := E-Complex.I*O
    (a+b-Complex.I*w*(a-b))/2=E+w*O := by
  dsimp
  linear_combination (-(w*O)) * Complex.I_sq

theorem coordinate_min (g d x y : ℝ) (hd : 0 < d)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hg : 0 ≤ g+d*x) (hc : x*(g+d*x)=0) :
    g*x+d*x^2/2 ≤ g*y+d*y^2/2 := by
  have h := mul_nonneg hy hg
  nlinarith [mul_nonneg (le_of_lt hd) (sq_nonneg (y-x))]

theorem dual_square (y ax u : ℝ) :
    (y-ax)^2/2 - (y*u-u^2/2) =
    (y-ax-u)^2/2 - ax*u := by ring

theorem dual_weak {m n : ℕ} (A : Fin m → Fin n → ℝ)
    (y u : Fin m → ℝ) (x : Fin n → ℝ)
    (hx : ∀ j, 0 ≤ x j)
    (hu : ∀ j, (∑ i, A i j*u i) ≤ 0) :
    (∑ i, (y i*u i-(u i)^2/2)) ≤
      ∑ i, (y i-(∑ j, A i j*x j))^2/2 := by
  have hcross : (∑ i, (∑ j, A i j*x j)*u i) =
      ∑ j, (∑ i, A i j*u i)*x j := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hnon : (∑ j, (∑ i, A i j*u i)*x j) ≤ 0 := by
    exact Finset.sum_nonpos (fun j _ => mul_nonpos_of_nonpos_of_nonneg (hu j) (hx j))
  have hs : 0 ≤ ∑ i, (y i-(∑ j, A i j*x j)-u i)^2/2 := by
    exact Finset.sum_nonneg (fun i _ => by positivity)
  have heq : (∑ i, (y i-(∑ j, A i j*x j))^2/2) -
      (∑ i, (y i*u i-(u i)^2/2)) =
      (∑ i, (y i-(∑ j, A i j*x j)-u i)^2/2) -
      (∑ i, (∑ j, A i j*x j)*u i) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact dual_square _ _ _
  linarith

theorem shift_feasible (dot mass t : ℝ) (hm : 0 < mass)
    (ht : dot/mass ≤ t) : dot-t*mass ≤ 0 := by
  have h := (div_le_iff₀ hm).1 ht
  linarith

-- Mauch-Dixon equation (3), with zero-based partial index.
def partial (s : ℝ) (h : ℕ) : ℝ := s^h

theorem partial_succ (s : ℝ) (h : ℕ) :
    partial s (h+1)=partial s h*s := by simp [partial, pow_succ]

theorem partial_nonnegative (s : ℝ) (hs : 0 ≤ s) (h : ℕ) :
    0 ≤ partial s h := pow_nonneg hs _

-- Controlled real power readings, k = sqrt(3) for C3.
theorem ternary_power_readback (S r i k : ℝ) (hk : k ≠ 0) :
    let p0 := S+2*r
    let p1 := S-r-k*i
    let p2 := S-r+k*i
    (p0+p1+p2)/3=S ∧ (2*p0-p1-p2)/6=r ∧ (p2-p1)/(2*k)=i := by
  dsimp
  constructor
  · ring
  constructor
  · ring
  · apply (div_eq_iff (mul_ne_zero (by norm_num) hk)).2
    ring

theorem interference_discriminant (ar ai br bi : ℝ) :
    let S := ar^2+ai^2+br^2+bi^2
    let qr := ar*br+ai*bi
    let qi := ai*br-ar*bi
    S^2-4*(qr^2+qi^2)=(ar^2+ai^2-br^2-bi^2)^2 := by
  dsimp
  ring

-- q=||y||^2, z=<A^Ty,x>, g=<Gx,x>, c=<A^T1,x>.
theorem projected_gap (q z g t c m sy : ℝ) :
    let r2 := q-2*z+g
    let dual := q-z-t*sy-(r2-2*t*(sy-c)+m*t^2)/2
    r2/2-dual=g-z+t*c+m*t^2/2 := by
  dsimp
  ring

end DASHI.Acoustic369
