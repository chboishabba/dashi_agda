import T5E8TableIWindowWeld
import Mathlib

/-!
Johl Brown / DASHI: injective physical projection, dense internal stars
and three-way certificate semantics on the actual Table-I source chart.
Classical cut-and-project geometry, Elser/Sloane, E8 and Farkas retain
credit. No claim that every lattice star avoids the window boundary.
Source-written; no Lean kernel receipt.
-/
namespace DASHI.T5E8ModelSetCompleteness
open DASHI.T5E8VoronoiRootCompleteness
open DASHI.T5E8LiteralWindow
open DASHI.T5E8TableIWindowWeld
open scoped BigOperators
noncomputable section

def KZ (x : Z8) : Z8 :=
  ![x 0+x 4+x 5+x 6+x 7,
    x 1-x 4+x 5+x 6-x 7,
    x 2-x 4-x 5+x 6+x 7,
    x 3-x 4+x 5-x 6+x 7,
    x 0-x 1-x 2-x 3-x 4,
    x 0+x 1-x 2+x 3-x 5,
    x 0+x 1+x 2-x 3-x 6,
    x 0-x 1+x 2+x 3-x 7]

theorem K_real (x : Z8) : K (real x) = real (KZ x) := by
  funext i
  fin_cases i <;> simp [K,KZ,real] <;> push_cast <;> ring

theorem s_irrational : Irrational s := by
  unfold s
  exact Nat.prime_five.irrational_sqrt

theorem no_integral_eigenvector (t : ℝ) (ht : Irrational t)
    (x : Z8) (h : K (real x) = t • real x) : x = 0 := by
  rw [K_real] at h
  funext i
  change x i = 0
  by_contra hn
  have hne : (x i : ℝ) ≠ 0 := by exact_mod_cast hn
  have e : (KZ x i : ℝ) = t * (x i : ℝ) := by
    simpa [real] using congrFun h i
  apply ht
  refine ⟨(KZ x i : ℚ) / (x i : ℚ), ?_⟩
  push_cast
  exact (div_eq_iff hne).mpr e

theorem physical_sub (x y : R8) : physical (x-y) = physical x-physical y := by
  rw [physical,K_sub]
  funext i
  simp [physical]
  ring

theorem internal_sub (x y : R8) : internal (x-y) = internal x-internal y := by
  rw [internal,K_sub]
  funext i
  simp [internal]
  ring

theorem physical_injective_integral (x y : Z8)
    (h : physical (real x) = physical (real y)) : x = y := by
  let d := x-y
  have e : real d = real x-real y := by
    funext i; simp [d,real]
  have hp : physical (real d) = 0 := by
    rw [e,physical_sub,h,sub_self]
  have hi : internal (real d) = real d := by
    have r := recombine (real d)
    rw [hp,zero_add] at r
    exact r
  have k : K (real d) = (-s) • real d := by
    have k := K_internal (real d)
    rw [hi] at k
    exact k
  have z := no_integral_eigenvector (-s) (s_irrational.neg) d k
  exact sub_eq_zero.mp z

theorem internal_injective_integral (x y : Z8)
    (h : internal (real x) = internal (real y)) : x = y := by
  let d := x-y
  have e : real d = real x-real y := by
    funext i; simp [d,real]
  have hi : internal (real d) = 0 := by
    rw [e,internal_sub,h,sub_self]
  have hp : physical (real d) = real d := by
    have r := recombine (real d)
    rw [hi,add_zero] at r
    exact r
  have k : K (real d) = s • real d := by
    have k := K_physical (real d)
    rw [hp] at k
    exact k
  exact sub_eq_zero.mp (no_integral_eigenvector s s_irrational d k)

theorem original_physical_injective (x y : Z8)
    (h : physical (real (chart x)) = physical (real (chart y))) : x = y := by
  have e := physical_injective_integral (chart x) (chart y) h
  simpa [unchart_chart] using congrArg unchart e

def lambda : ℝ := (1-s)/2

theorem lambda_nonzero : lambda ≠ 0 := by
  have h : 1 < s := by nlinarith [s_pos,s_sq]
  unfold lambda
  linarith

theorem lambda_contracts : |lambda| < 1 := by
  have h : 1 < s := by nlinarith [s_pos,s_sq]
  have h' : s < 3 := by nlinarith [s_pos,s_sq]
  unfold lambda
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

def iterateGolden : ℕ → Z8 → Z8
  | 0,x => x
  | n+1,x => golden (iterateGolden n x)

theorem star_iterate (n : ℕ) (x : Z8) :
    internal (real (chart (iterateGolden n x))) =
      lambda^n • internal (real (chart x)) := by
  induction n with
  | zero => simp [iterateGolden]
  | succ n ih =>
    rw [iterateGolden,← chart_real,← golden_real,chart_inflation,chart_real,internal_inflate,ih]
    funext i
    simp [lambda,pow_succ]
    ring

-- Uniform bound on the literal projector, in coordinate sup norm.
theorem internal_small (v : R8) (hv : ∀ i, |v i| ≤ 4) :
    ∀ i, |internal v i| ≤ 12 := by
  have hs : 1 ≤ s := by nlinarith [s_pos,s_sq]
  have hsinv : |1/s| ≤ 1 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ 1/s)]
    exact (div_le_iff₀ s_pos).mpr (by simpa using hs)
  have hb : ∀ i, |K v i| ≤ 20 := by
    intro i
    have h0 := abs_le.mp (hv 0)
    have h1 := abs_le.mp (hv 1)
    have h2 := abs_le.mp (hv 2)
    have h3 := abs_le.mp (hv 3)
    have h4 := abs_le.mp (hv 4)
    have h5 := abs_le.mp (hv 5)
    have h6 := abs_le.mp (hv 6)
    have h7 := abs_le.mp (hv 7)
    fin_cases i <;> simp [K] <;> apply abs_le.mpr <;> constructor <;> linarith
  intro i
  have he : |(1/s) * K v i| ≤ 20 := by
    rw [abs_mul]
    calc
      _ ≤ 1*20 := mul_le_mul hsinv (hb i) (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  change |(1/2 : ℝ) * (v i-(1/s)*K v i)| ≤ 12
  rw [abs_mul,show |(1/2 : ℝ)| = 1/2 by norm_num]
  have ht := abs_sub_le (v i) ((1/s)*K v i)
  linarith [hv i,he]

/-- Arbitrarily fine internal stars, using the original integral golden
automorphism and rounded points of the actual doubled source lattice.
This is stronger than finite shell density, and no random orbit is used. -/
theorem internal_stars_dense_coordinate (y : R8) (hy : internal y = y)
    (epsilon : ℝ) (he : 0 < epsilon) :
    ∃ x : Z8, ∀ i, |internal (real (chart x)) i-y i| < epsilon := by
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (show 0 < epsilon/12 by positivity) lambda_contracts
  let t : R8 := (lambda^n)⁻¹ • y
  let r : Z8 := fun i => 4*⌊t i/4⌋
  have hr : Lattice r := by
    constructor
    · intro i
      change (4*⌊t i/4⌋)%2 = (4*⌊t 0/4⌋)%2
      omega
    · rw [show (∑ i, r i) = 4 * ∑ i, ⌊t i/4⌋ by simp [r,Finset.mul_sum]]
      exact dvd_mul_right 4 _
  obtain ⟨x,hx⟩ := (chart_image r).mp hr
  have herr : ∀ i, |(real r-t) i| ≤ 4 := by
    intro i
    have l := Int.floor_le (t i/4)
    have u := Int.lt_floor_add_one (t i/4)
    change |(4*⌊t i/4⌋ : ℤ) - t i| ≤ 4
    push_cast
    apply abs_le.mpr
    constructor <;> linarith
  have hb := internal_small (real r-t) herr
  have ht : internal t = t := by
    simp [t,internal_smul,hy]
  have nz := pow_ne_zero n lambda_nonzero
  have scaleT : lambda^n • t = y := by
    funext i
    simp [t,nz]
  refine ⟨iterateGolden n x,?_⟩
  intro i
  rw [star_iterate,hx,← scaleT]
  have e : (lambda^n • internal (real r)) i - (lambda^n • t) i =
      lambda^n * internal (real r-t) i := by
    rw [internal_sub,ht]
    simp
    ring
  rw [e,abs_mul,abs_pow]
  calc
    _ ≤ |lambda|^n*12 := mul_le_mul_of_nonneg_left (hb i) (by positivity)
    _ < epsilon := by linarith

-- Exact boundary certificate: any outward radial perturbation violates
-- the existing sparse Farkas receiver. No assertion of a generic shift.
theorem boundary_radial_exclusion {n : ℕ} (y : R8) (r : Fin n → Z8)
    (a : Fin n → ℝ) (roots : ∀ j, Root (r j)) (nn : ∀ j, 0 ≤ a j)
    (mass : 0 < ∑ j, a j)
    (ann : K (∑ j, a j • real (r j)) = (-s) • (∑ j, a j • real (r j)))
    (support : dot y (∑ j, a j • real (r j)) = 4*(∑ j, a j))
    (delta : ℝ) (hd : 0 < delta) :
    ¬ Window ((1+delta) • y) := by
  apply farkas_reject _ r a roots nn ann
  rw [dot_smul_left,support]
  nlinarith

end
end DASHI.T5E8ModelSetCompleteness
