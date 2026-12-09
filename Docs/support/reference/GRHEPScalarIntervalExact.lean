import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-! Johl Brown / DASHI. Endpoint arithmetic for the EXISTING EP Lemma 30
directed scalar certificate. This is a small real-interval view, not a
second analytic theorem or a trusted numerical oracle. Mathlib authors
of Real.exp_bound, Real.exp_nat_mul, log/exp order isomorphism and pi
bounds retained (Apache-2.0); prior DASHI ShorRationalEnclosureAlgebraExact
uses center/radius bounds and a rational Bracket for sqrt. Here the
literal endpoints of the EP scalar checker are needed. All proof
terms are source-written, not kernel-elaborated. -/

noncomputable section
namespace Dashi.GRHEPScalarIntervalExact

def IB (x l u : ℝ) : Prop := l ≤ x ∧ x ≤ u

theorem ib_point (x : ℝ) : IB x x x := ⟨le_rfl,le_rfl⟩

theorem ib_add {x y a b c d l u : ℝ} (hx : IB x a b) (hy : IB y c d)
    (hl : l≤a+c) (hu : b+d≤u) : IB (x+y) l u :=
  ⟨hl.trans (add_le_add hx.1 hy.1),(add_le_add hx.2 hy.2).trans hu⟩

theorem ib_sub {x y a b c d l u : ℝ} (hx : IB x a b) (hy : IB y c d)
    (hl : l≤a-d) (hu : b-c≤u) : IB (x-y) l u :=
  ⟨hl.trans (sub_le_sub hx.1 hy.2),(sub_le_sub hx.2 hy.1).trans hu⟩

private theorem fixed_mul_box {x y c d l u : ℝ} (hy : IB y c d)
    (hlc : l≤x*c) (hld : l≤x*d) (huc : x*c≤u) (hud : x*d≤u) :
    IB (x*y) l u := by
  by_cases h : 0≤x
  · exact ⟨hlc.trans (mul_le_mul_of_nonneg_left hy.1 h),
      (mul_le_mul_of_nonneg_left hy.2 h).trans hud⟩
  · have hn : x≤0 := le_of_lt (lt_of_not_ge h)
    exact ⟨hld.trans (mul_le_mul_of_nonpos_left hy.2 hn),
      (mul_le_mul_of_nonpos_left hy.1 hn).trans huc⟩

theorem ib_mul {x y a b c d l u : ℝ} (hx : IB x a b) (hy : IB y c d)
    (hlac : l≤a*c) (hlad : l≤a*d) (hlbc : l≤b*c) (hlbd : l≤b*d)
    (huac : a*c≤u) (huad : a*d≤u) (hubc : b*c≤u) (hubd : b*d≤u) :
    IB (x*y) l u := by
  have ha := fixed_mul_box hy hlac hlad huac huad
  have hb := fixed_mul_box hy hlbc hlbd hubc hubd
  by_cases h : 0≤y
  · exact ⟨ha.1.trans (mul_le_mul_of_nonneg_right hx.1 h),
      (mul_le_mul_of_nonneg_right hx.2 h).trans hb.2⟩
  · have hn : y≤0 := le_of_lt (lt_of_not_ge h)
    exact ⟨hb.1.trans (mul_le_mul_of_nonpos_right hx.2 hn),
      (mul_le_mul_of_nonpos_right hx.1 hn).trans ha.2⟩

theorem ib_inv {x a b l u : ℝ} (hx : IB x a b) (ha : 0<a)
    (hl : l≤b⁻¹) (hu : a⁻¹≤u) : IB x⁻¹ l u := by
  have hx0 := ha.trans_le hx.1
  exact ⟨hl.trans (inv_anti₀ hx0 hx.2),(inv_anti₀ ha hx.1).trans hu⟩

theorem ib_div {x y a b c d i j l u : ℝ} (hx : IB x a b) (hy : IB y c d)
    (hc : 0<c) (hi : i≤d⁻¹) (hj : c⁻¹≤j)
    (hlac : l≤a*i) (hlad : l≤a*j) (hlbc : l≤b*i) (hlbd : l≤b*j)
    (huac : a*i≤u) (huad : a*j≤u) (hubc : b*i≤u) (hubd : b*j≤u) :
    IB (x/y) l u := by
  rw [div_eq_mul_inv]
  exact ib_mul hx (ib_inv hy hc hi hj) hlac hlad hlbc hlbd huac huad hubc hubd

theorem ib_sq {x a b l u : ℝ} (hx : IB x a b) (ha : 0≤a)
    (hl : l≤a^2) (hu : b^2≤u) : IB (x^2) l u :=
  ⟨hl.trans (pow_le_pow_left₀ ha hx.1 2),
    (pow_le_pow_left₀ (ha.trans hx.1) hx.2 2).trans hu⟩

-- Signed interval squaring, including the actual negative log(b).
theorem ib_sq_any {x a b l u : ℝ} (hx : IB x a b)
    (hlac : l≤a*a) (hlad : l≤a*b) (hlbc : l≤b*a) (hlbd : l≤b*b)
    (huac : a*a≤u) (huad : a*b≤u) (hubc : b*a≤u) (hubd : b*b≤u) :
    IB (x^2) l u := by
  rw [pow_two]
  exact ib_mul hx hx hlac hlad hlbc hlbd huac huad hubc hubd

theorem ib_exp {x a b l u : ℝ} (hx : IB x a b)
    (hl : l≤Real.exp a) (hu : Real.exp b≤u) : IB (Real.exp x) l u :=
  ⟨hl.trans (Real.exp_le_exp.mpr hx.1),(Real.exp_le_exp.mpr hx.2).trans hu⟩

-- Invert the same *certified* exp bounds; do not calculate real logarithms
-- inside the trusted evaluator. This also handles log arguments < 1.
theorem ib_log {x a b l u : ℝ} (hx : IB x a b) (ha : 0<a)
    (hl : Real.exp l≤a) (hu : b≤Real.exp u) : IB (Real.log x) l u := by
  have hx0 : 0<x := ha.trans_le hx.1
  exact ⟨(Real.le_log_iff_exp_le hx0).2 (hl.trans hx.1),
    (Real.log_le_iff_le_exp hx0).2 (hx.2.trans hu)⟩

-- Exact Taylor enclosure at a small signed rational. All numerical
-- premises of each instance are closed rational norm_num goals.
def expSum16 (x : ℝ) : ℝ := ∑ m ∈ Finset.range 16, x^m/m.factorial

def expErr16 (x : ℝ) : ℝ := |x|^16*((17:ℝ)/((Nat.factorial 16:ℝ)*16))

theorem exp_point32 {x p q l u : ℝ} (hx : |x/32|≤1) (hp : 0≤p)
    (hlp : p≤expSum16 (x/32)-expErr16 (x/32))
    (hqu : expSum16 (x/32)+expErr16 (x/32)≤q)
    (hl : l≤p^32) (hu : q^32≤u) : IB (Real.exp x) l u := by
  have H := Real.exp_bound (x:=x/32) hx (n:=16) (by norm_num)
  have H' : |Real.exp (x/32)-expSum16 (x/32)|≤expErr16 (x/32) := by
    simpa [expSum16,expErr16] using H
  have hh := abs_le.mp H'
  have h1 : p≤Real.exp (x/32) := by linarith [hh.1,hlp]
  have h2 : Real.exp (x/32)≤q := by linarith [hh.2,hqu]
  have he : Real.exp x=(Real.exp (x/32))^32 := by
    rw [← Real.exp_nat_mul (x/32) 32]
    congr 1
    norm_num <;> ring
  rw [he]
  exact ⟨hl.trans (pow_le_pow_left₀ hp h1 32),
    (pow_le_pow_left₀ (Real.exp_pos _).le h2 32).trans hu⟩

theorem ib_pi : IB Real.pi 3.141592653589 3.141592653590 := by
  exact ⟨by linarith [Real.pi_gt_d20],by linarith [Real.pi_lt_d20]⟩

end Dashi.GRHEPScalarIntervalExact
