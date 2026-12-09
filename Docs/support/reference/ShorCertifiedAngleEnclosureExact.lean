import ShorRationalEnclosureAlgebraExact
import ShorMachinIntegerSplitExact
import ShorEnclosedMassCutExact
import ShorCanonicalComplexCharacterExact
import Mathlib.Analysis.Real.Pi.Leibniz
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Exponential

/-! Generic certified numerical enclosure of exp(i*t) for real angles.
Use a deliberately simple Leibniz baseline for pi; not an efficiency
claim. All finite centers and error radii are rational computations.
The convergence and error theorems are mathematical Lean proof bodies.
-/
namespace DASHI.ShorCertifiedAngleEnclosureExact
open DASHI.ShorRationalEnclosureAlgebraExact
open scoped BigOperators
open Finset Filter

def piLower (k : ℕ) : ℚ :=
  4 * ∑ j ∈ range (2*k), (-1 : ℚ)^j / (2*j+1 : ℕ)

def piError (k : ℕ) : ℚ := 4 / (4*k+1 : ℕ)
def piBall (k : ℕ) : Ball := ⟨piLower k,piError k⟩

theorem piBall_sound (k : ℕ) : Contains (piBall k) Real.pi := by
  let f : ℕ → ℝ := fun j => 1 / (2*j+1 : ℕ)
  have hmono : Antitone f := by
    intro a b hab
    unfold f
    apply one_div_le_one_div_of_le
    · positivity
    · exact_mod_cast (show 2*a+1 ≤ 2*b+1 by omega)
  have hlim : Tendsto (fun n => ∑ j ∈ range n, (-1 : ℝ)^j * f j)
      atTop (nhds (Real.pi/4)) := by
    simpa only [f, mul_one_div, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      using Real.tendsto_sum_pi_div_four
  have hlo := hmono.alternating_series_le_tendsto hlim k
  have hhi := hmono.tendsto_le_alternating_series hlim k
  rw [sum_range_succ] at hhi
  have he : (-1 : ℝ)^(2*k) = 1 := by simp
  rw [he,one_mul] at hhi
  unfold Contains piBall piLower piError
  push_cast
  simp only [f, mul_one_div, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hlo hhi
  have hterm : (2 * (2 * (k : ℝ)) + 1) = 4 * (k : ℝ) + 1 := by ring
  rw [hterm] at hhi
  apply abs_le.mpr
  constructor <;> linarith [hlo,hhi,show 0 ≤ (4 : ℝ)/(4*(k : ℝ)+1) by positivity]

-- Existing Paper 9 Machin finite-sum geometry. The analytic identity
-- and convergence are owned by the pinned Mathlib revision, not by
-- a numerical fit to pi. This proves the interval used by the donor;
-- equality with its integer merge implementation is a separate weld.
def atanMag (x : ℝ) (i : ℕ) : ℝ := x^(2*i+1)/(2*i+1 : ℕ)

def atanPrefix (x : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, (-1 : ℝ)^i * atanMag x i

theorem atanMag_antitone (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    Antitone (atanMag x) := by
  intro i j hij
  have hp : x^(2*j+1) ≤ x^(2*i+1) :=
    pow_le_pow_right_of_le_one hx hx1 (by omega)
  have hd : (2*i+1 : ℕ) ≤ 2*j+1 := by omega
  unfold atanMag
  calc
    x^(2*j+1)/(2*j+1 : ℕ) ≤ x^(2*i+1)/(2*j+1 : ℕ) :=
      div_le_div_of_nonneg_right hp (by positivity)
    _ ≤ x^(2*i+1)/(2*i+1 : ℕ) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact_mod_cast hd

theorem atan_even_bounds (x : ℝ) (hx : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    atanPrefix x (2*n) ≤ Real.arctan x ∧
      Real.arctan x ≤ atanPrefix x (2*n)+atanMag x (2*n) := by
  have hn : ‖x‖ < 1 := by simpa [Real.norm_eq_abs,abs_of_nonneg hx] using hx1
  have ht : Tendsto (atanPrefix x) atTop (nhds (Real.arctan x)) := by
    have h := (Real.hasSum_arctan hn).tendsto_sum_nat
    simpa [atanPrefix,atanMag,mul_div_assoc] using h
  have hm := atanMag_antitone x hx hx1.le
  refine ⟨hm.alternating_series_le_tendsto ht n,?_⟩
  have hu := hm.tendsto_le_alternating_series ht n
  simpa [atanPrefix,Finset.sum_range_succ,show (-1:ℝ)^(2*n)=1 by simp] using hu

def machinLower (n : ℕ) : ℝ :=
  16*atanPrefix (1/5) (2*n) -
    4*(atanPrefix (1/239) (2*n)+atanMag (1/239) (2*n))

def machinUpper (n : ℕ) : ℝ :=
  16*(atanPrefix (1/5) (2*n)+atanMag (1/5) (2*n)) -
    4*atanPrefix (1/239) (2*n)

theorem machin_interval_sound (n : ℕ) :
    machinLower n ≤ Real.pi ∧ Real.pi ≤ machinUpper n := by
  have h5 := atan_even_bounds (1/5) (by norm_num) (by norm_num) n
  have h239 := atan_even_bounds (1/239) (by norm_num) (by norm_num) n
  have hpi := Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  unfold machinLower machinUpper
  simp only [one_div] at h5 h239 ⊢
  constructor <;> linarith [h5.1,h5.2,h239.1,h239.2,hpi]

theorem machin_interval_width (n : ℕ) :
    machinUpper n-machinLower n =
      16*atanMag (1/5) (2*n)+4*atanMag (1/239) (2*n) := by
  unfold machinUpper machinLower
  ring

#print axioms machin_interval_sound
#print axioms machin_interval_width

-- The literal integer producer now feeds the same real interval.
-- Both rational endpoints use exactly the same even prefix and next
-- term as Paper 9's atan_bounds/enclosure implementation.
open DASHI.ShorMachinIntegerSplitExact

def splitLower (n : ℕ) : ℚ :=
  16*splitAtan 5 (2*n)-4*(splitAtan 239 (2*n)+atanTerm 239 (2*n))

def splitUpper (n : ℕ) : ℚ :=
  16*(splitAtan 5 (2*n)+atanTerm 5 (2*n))-4*splitAtan 239 (2*n)

theorem atanTerm_cast (q k : ℕ) (hq : 0 < q) :
    (atanTerm q k : ℝ) = (-1:ℝ)^k * atanMag (1/(q:ℝ)) k := by
  have hn : (q:ℝ) ≠ 0 := by positivity
  unfold atanTerm atanMag
  push_cast
  rw [div_pow,one_pow]
  field_simp <;> ring

theorem splitAtan_cast (q n : ℕ) (hq : 0 < q) :
    (splitAtan q n : ℝ) = atanPrefix (1/(q:ℝ)) n := by
  rw [splitAtan_exact q n hq]
  push_cast
  unfold atanPrefix
  apply Finset.sum_congr rfl
  intro i _
  exact atanTerm_cast q i hq

theorem split_interval_exact (n : ℕ) :
    (splitLower n : ℝ) = machinLower n ∧
    (splitUpper n : ℝ) = machinUpper n := by
  have evenTerm (q : ℕ) (hq : 0 < q) :
      (atanTerm q (2*n):ℝ) = atanMag (1/(q:ℝ)) (2*n) := by
    rw [atanTerm_cast q (2*n) hq,show (-1:ℝ)^(2*n)=1 by simp,one_mul]
  constructor
  · unfold splitLower machinLower
    push_cast
    rw [splitAtan_cast 5 _ (by decide),splitAtan_cast 239 _ (by decide),
      evenTerm 239 (by decide)]
    norm_num
  · unfold splitUpper machinUpper
    push_cast
    rw [splitAtan_cast 5 _ (by decide),splitAtan_cast 239 _ (by decide),
      evenTerm 5 (by decide)]
    norm_num

theorem split_interval_sound (n : ℕ) :
    (splitLower n : ℝ) ≤ Real.pi ∧ Real.pi ≤ (splitUpper n : ℝ) := by
  rw [(split_interval_exact n).1,(split_interval_exact n).2]
  exact machin_interval_sound n

-- Exact outward rounding receiver; the actual Python center
-- is a dyadic floor of the midpoint. No nearest rounding or
-- transcendental evaluation is trusted at this boundary.
def outwardBall (lo hi center : ℚ) : Ball :=
  ⟨center,max (center-lo) (hi-center)⟩

theorem outwardBall_sound (lo hi center : ℚ) (x : ℝ)
    (hl : (lo:ℝ) ≤ x) (hu : x ≤ (hi:ℝ)) :
    Contains (outwardBall lo hi center) x := by
  unfold Contains outwardBall
  push_cast
  apply abs_le.mpr
  constructor
  · linarith [le_max_left ((center:ℝ)-lo) ((hi:ℝ)-center)]
  · linarith [le_max_right ((center:ℝ)-lo) ((hi:ℝ)-center)]

theorem outwardBall_radius (lo hi center eta : ℚ)
    (h : |center-(lo+hi)/2| ≤ eta) :
    (outwardBall lo hi center).radius ≤ (hi-lo)/2+eta := by
  unfold outwardBall
  apply max_le
  · linarith [(abs_le.mp h).2]
  · linarith [(abs_le.mp h).1]

def dyadicMidpoint (lo hi : ℚ) (bits : ℕ) : ℚ :=
  (⌊((lo+hi)/2)*2^bits⌋ : ℤ) / (2:ℚ)^bits

theorem dyadicMidpoint_error (lo hi : ℚ) (bits : ℕ) :
    |dyadicMidpoint lo hi bits-(lo+hi)/2| ≤ 1/(2:ℚ)^bits := by
  let s : ℚ := (2:ℚ)^bits
  have hs : 0 < s := by dsimp [s]; positivity
  let y : ℚ := ((lo+hi)/2)*s
  have h₁ : (⌊y⌋ : ℚ) ≤ y := Int.floor_le y
  have h₂ : y < (⌊y⌋ : ℚ)+1 := Int.lt_floor_add_one y
  change |(⌊y⌋:ℚ)/s-(lo+hi)/2| ≤ 1/s
  have hy : y/s = (lo+hi)/2 := by
    dsimp [y]
    field_simp
  have hle : (⌊y⌋:ℚ)/s ≤ y/s :=
    (div_le_div_iff_of_pos_right hs).2 h₁
  have hlt : y/s < ((⌊y⌋:ℚ)+1)/s :=
    (div_lt_div_iff_of_pos_right hs).2 h₂
  rw [hy] at hle hlt
  rw [add_div] at hlt
  have hpos : 0 ≤ (1:ℚ)/s := by positivity
  apply abs_le.mpr
  constructor <;> linarith

def splitPiBall (n bits : ℕ) : Ball :=
  outwardBall (splitLower n) (splitUpper n)
    (dyadicMidpoint (splitLower n) (splitUpper n) bits)

theorem splitPiBall_sound (n bits : ℕ) :
    Contains (splitPiBall n bits) Real.pi :=
  outwardBall_sound _ _ _ _ (split_interval_sound n).1 (split_interval_sound n).2

theorem splitPiBall_radius (n bits : ℕ) :
    (splitPiBall n bits).radius ≤
      (splitUpper n-splitLower n)/2+1/(2:ℚ)^bits :=
  outwardBall_radius _ _ _ _ (dyadicMidpoint_error _ _ _)

#print axioms split_interval_sound
#print axioms splitPiBall_sound
#print axioms splitPiBall_radius

-- Gaussian rational pairs for finite Taylor polynomials.
abbrev GQ := ℚ × ℚ

def gmul (a b : GQ) : GQ :=
  (a.1*b.1-a.2*b.2,a.1*b.2+a.2*b.1)

def gpow (a : GQ) : ℕ → GQ
  | 0 => (1,0)
  | n+1 => gmul (gpow a n) a

def gval (a : GQ) : ℂ := ⟨(a.1 : ℝ),(a.2 : ℝ)⟩

theorem gval_mul (a b : GQ) : gval (gmul a b) = gval a * gval b := by
  apply Complex.ext <;> simp [gval,gmul,Complex.mul_re,Complex.mul_im]

theorem gval_pow (a : GQ) (n : ℕ) : gval (gpow a n) = gval a ^ n := by
  induction n with
  | zero => apply Complex.ext <;> norm_num [gpow,gval]
  | succ n ih => simp [gpow,gval_mul,ih,pow_succ]

def taylor (t : ℚ) (m : ℕ) : GQ :=
  (∑ j ∈ range m, (gpow (0,t) j).1 / j.factorial,
   ∑ j ∈ range m, (gpow (0,t) j).2 / j.factorial)

theorem taylor_eval (t : ℚ) (m : ℕ) :
    gval (taylor t m) = ∑ j ∈ range m, ((t : ℂ)*Complex.I)^j / j.factorial := by
  have he : gval (0,t) = (t : ℂ)*Complex.I := by
    apply Complex.ext <;> simp [gval,Complex.mul_re,Complex.mul_im]
  have hterm (j : ℕ) :
      gval ((gpow (0,t) j).1 / j.factorial,
        (gpow (0,t) j).2 / j.factorial) =
      ((t : ℂ)*Complex.I)^j / j.factorial := by
    rw [← he, ← gval_pow]
    apply Complex.ext <;> simp [gval,Complex.div_natCast]
  apply Complex.ext
  · simp only [gval,taylor, Rat.cast_sum,Complex.re_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg Complex.re (hterm j)
  · simp only [gval,taylor,Rat.cast_sum,Complex.im_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg Complex.im (hterm j)

def tailError (t : ℚ) (m : ℕ) : ℚ := 2 * |t|^m / m.factorial

def angleRect (a : Ball) (m : ℕ) : Rect :=
  let c := taylor a.center m
  let e := a.radius + tailError a.center m
  ⟨⟨c.1,e⟩,⟨c.2,e⟩⟩

-- The Taylor tail guard is a decidable rational inequality. The
-- Lipschitz angle term is charged independently of truncation.
theorem angleRect_sound (a : Ball) (m : ℕ) (t : ℝ)
    (ha : Contains a t) (guard : |a.center| / (m+1 : ℕ) ≤ 1/2) :
    (angleRect a m).sound (Complex.exp ((t : ℂ)*Complex.I)) := by
  have hnorm : ‖(a.center : ℂ)*Complex.I‖ = |(a.center : ℝ)| := by
    simp [norm_mul,Complex.norm_ratCast]
  have hg : ‖(a.center : ℂ)*Complex.I‖ / (m.succ : ℝ) ≤ 1/2 := by
    rw [hnorm]
    exact_mod_cast guard
  have he := Complex.exp_bound' (n := m) hg
  rw [← taylor_eval, hnorm] at he
  have ht : ‖Complex.exp ((a.center : ℂ)*Complex.I) -
      gval (taylor a.center m)‖ ≤ (tailError a.center m : ℝ) := by
    unfold tailError
    push_cast
    convert he using 1 <;> ring
  have hre := (Complex.abs_re_le_norm _).trans ht
  have him := (Complex.abs_im_le_norm _).trans ht
  simp only [Complex.sub_re,Complex.sub_im,gval] at hre him
  have hcos := Real.abs_cos_sub_cos_le t (a.center : ℝ)
  have hsin := Real.abs_sin_sub_sin_le t (a.center : ℝ)
  unfold Rect.sound angleRect Contains
  push_cast
  rw [Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
  have hcr : |Real.cos (a.center : ℝ) - ((taylor a.center m).1 : ℝ)| ≤
      (tailError a.center m : ℝ) := by
    simpa only [← Complex.ofReal_ratCast,Complex.exp_ofReal_mul_I_re] using hre
  have hci : |Real.sin (a.center : ℝ) - ((taylor a.center m).2 : ℝ)| ≤
      (tailError a.center m : ℝ) := by
    simpa only [← Complex.ofReal_ratCast,Complex.exp_ofReal_mul_I_im] using him
  constructor
  · calc
      |Real.cos t - ((taylor a.center m).1 : ℝ)| ≤
          |Real.cos t - Real.cos (a.center : ℝ)| +
          |Real.cos (a.center : ℝ) - ((taylor a.center m).1 : ℝ)| := by
        convert abs_add_le (Real.cos t - Real.cos (a.center : ℝ))
          (Real.cos (a.center : ℝ) - ((taylor a.center m).1 : ℝ)) using 1 <;> ring
      _ ≤ (a.radius : ℝ)+(tailError a.center m : ℝ) :=
        add_le_add (hcos.trans ha) hcr
  · calc
      |Real.sin t - ((taylor a.center m).2 : ℝ)| ≤
          |Real.sin t - Real.sin (a.center : ℝ)| +
          |Real.sin (a.center : ℝ) - ((taylor a.center m).2 : ℝ)| := by
        convert abs_add_le (Real.sin t - Real.sin (a.center : ℝ))
          (Real.sin (a.center : ℝ) - ((taylor a.center m).2 : ℝ)) using 1 <;> ring
      _ ≤ (a.radius : ℝ)+(tailError a.center m : ℝ) :=
        add_le_add (hsin.trans ha) hci

-- The executable uses a signed angle representative and scales the
-- same certified pi ball. A scalar point has zero radius, so the
-- angle radius is exactly |scale| times the acquired pi radius.
def splitAngle (n bits : ℕ) (scale : ℚ) : Ball :=
  times (point scale) (splitPiBall n bits)

theorem splitAngle_sound (n bits : ℕ) (scale : ℚ) :
    Contains (splitAngle n bits scale) ((scale:ℝ)*Real.pi) :=
  times_sound (point_sound scale) (splitPiBall_sound n bits)

theorem splitAngle_radius (n bits : ℕ) (scale : ℚ) :
    (splitAngle n bits scale).radius = |scale|*(splitPiBall n bits).radius := by
  simp [splitAngle,times,point]

def splitAngleRect (n bits m : ℕ) (scale : ℚ) : Option Rect :=
  if |(splitAngle n bits scale).center|/(m+1:ℕ) ≤ 1/2 then
    some (angleRect (splitAngle n bits scale) m)
  else none

theorem splitAngleRect_sound (n bits m : ℕ) (scale : ℚ) (r : Rect)
    (h : splitAngleRect n bits m scale = some r) :
    r.sound (Complex.exp ((((scale:ℝ)*Real.pi:ℝ):ℂ)*Complex.I)) := by
  -- The parentheses in the desired exponential retain i times angle.
  unfold splitAngleRect at h
  split_ifs at h with hg
  · cases h
    exact angleRect_sound _ _ _ (splitAngle_sound n bits scale) hg
  · contradiction

-- Public n-th root of unity, positive orientation. Rational input
-- guard/refusal is explicit, rather than a claimed arbitrary precision
-- oracle. This is a numerical baseline, not a gate synthesis.
def rootAngle (n k : ℕ) : Ball := times (point (2/(n : ℚ))) (piBall k)

theorem rootAngle_sound (n k : ℕ) :
    Contains (rootAngle n k) (2*Real.pi/(n : ℝ)) := by
  have h := times_sound (point_sound (2/(n : ℚ))) (piBall_sound k)
  convert h using 1
  push_cast
  ring

def rootRect (n k m : ℕ) : Option Rect :=
  if n = 0 ∨ ¬ |(rootAngle n k).center| / (m+1 : ℕ) ≤ 1/2 then none
  else some (angleRect (rootAngle n k) m)

theorem rootRect_sound (n k m : ℕ) (r : Rect) (h : rootRect n k m = some r) :
    r.sound (Complex.exp (((2*Real.pi/(n : ℝ) : ℝ) : ℂ)*Complex.I)) := by
  unfold rootRect at h
  split_ifs at h with hg
  · contradiction
  · have hguard : |(rootAngle n k).center| / (m+1 : ℕ) ≤ 1/2 := by
      push_neg at hg
      exact hg.2
    cases h
    exact angleRect_sound _ _ _ (rootAngle_sound n k) hguard

#print axioms piBall_sound
#print axioms angleRect_sound
#print axioms rootRect_sound


open DASHI.ShorCanonicalComplexCharacterExact
open DASHI.ShorEnclosedMassCutExact

-- Match the original positive primitive root, not just some solution
-- of the cyclotomic equation or a root with unspecified orientation.
theorem actual_root_sound (N : ℕ+) (k m : ℕ) (r : Rect)
    (h : rootRect (N : ℕ) k m = some r) : r.sound (root N) := by
  have he := rootRect_sound (N : ℕ) k m r h
  unfold root
  convert he using 1 <;> push_cast <;> ring

-- Canonical root now consumes the actual finite split and rounded pi
-- producer. The old Leibniz root receiver stays as a baseline.
theorem actual_split_root_sound (N : ℕ+) (n bits m : ℕ) (r : Rect)
    (h : splitAngleRect n bits m (2/(N:ℚ)) = some r) :
    r.sound (root N) := by
  have he := splitAngleRect_sound n bits m (2/(N:ℚ)) r h
  unfold root
  convert he using 1 <;> push_cast <;> ring

#print axioms splitAngle_sound
#print axioms splitAngleRect_sound
#print axioms actual_split_root_sound

def alphaBracket (n k : ℕ) : Bracket :=
  sqrtRefine (1/(n : ℚ)) k ⟨0,1⟩

def alphaBall (n k : ℕ) : Ball := bracketBall (alphaBracket n k)

theorem alphaBall_sound (n k : ℕ) (hn : 0 < n) :
    Contains (alphaBall n k) (Real.sqrt (1/(n : ℝ))) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hr : (0:ℚ) ≤ 1/(n : ℚ) := by positivity
  have hs : SqrtSound (1/(n : ℚ)) ⟨0,1⟩ := by
    change (0:ℝ) ≤ 0 ∧ (0:ℝ) ≤ Real.sqrt (((1/(n : ℚ)) : ℚ) : ℝ) ∧
      Real.sqrt (((1/(n : ℚ)) : ℚ) : ℝ) ≤ 1
    simp only [Rat.cast_div,Rat.cast_one,Rat.cast_natCast]
    refine ⟨le_rfl,Real.sqrt_nonneg _,?_⟩
    calc
      Real.sqrt (1/(n : ℝ)) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt
        ((div_le_iff₀ hn').2 (by simpa using hn1))
      _ = 1 := Real.sqrt_one
  have hb := sqrtBall_sound _ _ (sqrtRefine_sound _ hr _ hs k)
  simpa [alphaBall,alphaBracket] using hb

theorem alphaBracket_width (n k : ℕ) :
    (alphaBracket n k).hi-(alphaBracket n k).lo = 1/2^k := by
  simpa [alphaBracket] using sqrtRefine_width (1/(n : ℚ)) ⟨0,1⟩ k

theorem actual_alpha_sound (N : ℕ+) (k : ℕ) :
    (Rect.mk (alphaBall (N : ℕ) k) (point 0)).sound (alpha N) := by
  have h := alphaBall_sound (N : ℕ) k N.pos
  have he : alpha N = (Real.sqrt (1/(N : ℝ)) : ℂ) := by
    simp [alpha,one_div,Real.sqrt_inv]
  rw [he]
  exact ⟨by simpa using h, by simp [Contains,point]⟩

#print axioms actual_root_sound
#print axioms actual_alpha_sound
#print axioms alphaBracket_width



-- Generic paid numerical refinement after an admitted Taylor index.
-- This is a scalar arithmetic error bound, not a bit-cost theorem.
theorem tailError_step (t : ℚ) (m : ℕ) :
    tailError t (m+1) = tailError t m * (|t| / (m+1 : ℕ)) := by
  unfold tailError
  rw [pow_succ,Nat.factorial_succ,Nat.cast_mul]
  have hf : (m.factorial : ℚ) ≠ 0 := by positivity
  have hm : ((m+1 : ℕ) : ℚ) ≠ 0 := by positivity
  field_simp [hf,hm] <;> ring

theorem guard_monotone (t : ℚ) (m n : ℕ) (hmn : m ≤ n)
    (guard : |t| / (m+1 : ℕ) ≤ 1/2) :
    |t| / (n+1 : ℕ) ≤ 1/2 := by
  have hm : 0 < ((m+1 : ℕ) : ℚ) := by positivity
  have hn : 0 < ((n+1 : ℕ) : ℚ) := by positivity
  have hmn' : ((m+1 : ℕ) : ℚ) ≤ ((n+1 : ℕ) : ℚ) := by exact_mod_cast (Nat.succ_le_succ hmn)
  apply (div_le_iff₀ hn).2
  exact ((div_le_iff₀ hm).1 guard).trans
    (mul_le_mul_of_nonneg_left hmn' (by norm_num))

theorem tailError_refine (t : ℚ) (m k : ℕ)
    (guard : |t| / (m+1 : ℕ) ≤ 1/2) :
    tailError t (m+k) ≤ tailError t m / 2^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hg := guard_monotone t m (m+k) (by omega) guard
    have hp : 0 ≤ tailError t (m+k) := by unfold tailError; positivity
    calc
      tailError t (m+(k+1)) = tailError t (m+k) *
          (|t| / (m+k+1 : ℕ)) := by
        rw [← Nat.add_assoc,tailError_step]
      _ ≤ tailError t (m+k) * (1/2) := mul_le_mul_of_nonneg_left hg hp
      _ ≤ (tailError t m / 2^k) * (1/2) :=
        mul_le_mul_of_nonneg_right ih (by norm_num)
      _ = tailError t m / 2^(k+1) := by
        rw [pow_succ,← div_div]
        ring

-- Same angle input, larger index: the existing root acquisition
-- guard remains admitted. Numerical angle uncertainty is separate.
theorem root_guard_refine (n k m j : ℕ) (hn : n ≠ 0)
    (guard : |(rootAngle n k).center| / (m+1 : ℕ) ≤ 1/2) :
    rootRect n k (m+j) = some (angleRect (rootAngle n k) (m+j)) := by
  have hg := guard_monotone _ m (m+j) (by omega) guard
  simp [rootRect,hn,hg]

-- Reverse the global observation budget into a single bound on each
-- root-power enclosure. A coefficient list's l1 mass is an explicit
-- acquisition quantity, not a uniform constant independent of input.
theorem radius_sum_bound {I : Type*} (is : Finset I)
    (coeff rad : I → ℝ) (eta : ℝ)
    (h : ∀ i ∈ is, rad i ≤ eta) :
    (∑ i ∈ is, |coeff i|*rad i) ≤
      eta * ∑ i ∈ is, |coeff i| := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  calc
    |coeff i|*rad i ≤ |coeff i|*eta :=
      mul_le_mul_of_nonneg_left (h i hi) (abs_nonneg _)
    _ = eta*|coeff i| := mul_comm _ _

theorem allocated_radius (S k eps R : ℝ)
    (hk : 0 < k) (hS : 0 ≤ S)
    (hR : R ≤ 3*S/k) (pay : 6*S ≤ eps*k) :
    2*R ≤ eps := by
  have h : 6*S/k ≤ eps := (div_le_iff₀ hk).2 pay
  calc
    2*R ≤ 2*(3*S/k) := mul_le_mul_of_nonneg_left hR (by norm_num)
    _ = 6*S/k := by ring
    _ ≤ eps := h

-- Refusal budget allocation: the two terms are each paid, rather
-- than presuming a zero-refusal numerical receiver.
theorem allocated_refusal (Q D : ℕ) (eps delta : ℝ)
    (hD : 0 < (D:ℝ))
    (he : 4*((Q:ℝ)+1)*eps ≤ delta)
    (hg : 4*((Q:ℝ)+1)/D ≤ delta) :
    2*((Q:ℝ)+1)*(eps+1/D) ≤ delta := by
  have eq : 2*((Q:ℝ)+1)*(eps+1/D) =
      (4*((Q:ℝ)+1)*eps+4*((Q:ℝ)+1)/D)/2 := by ring
  rw [eq]
  linarith

#print axioms radius_sum_bound
#print axioms allocated_radius
#print axioms allocated_refusal

#print axioms tailError_refine
#print axioms root_guard_refine



-- Whole-system R2: positive branch from an actual represented square
-- and a sound enclosure. This alternative does not need to import
-- the separate TauCeti toolchain for each admitted finite receipt.
open DASHI.ShorDenseRootInterpretationExact
open DASHI.ShorPolynomialReceiptWeldExact
open Polynomial

-- The actual Python observer uses the representative in [-M/2,M/2],
-- not repeated rectangular multiplication of the primitive root.
def signedIndex (M j : ℕ) : ℤ :=
  let r := j % M
  if 2*r ≤ M then (r:ℤ) else (r:ℤ)-(M:ℤ)

def signedScale (M j : ℕ) : ℚ := 2*(signedIndex M j:ℚ)/(M:ℚ)

theorem signedScale_bound (M : ℕ+) (j : ℕ) :
    |signedScale M j| ≤ 1 := by
  have hm : (0:ℚ) < (M:ℕ) := by positivity
  have hr := Nat.mod_lt j M.pos
  unfold signedScale signedIndex
  split_ifs with h
  · push_cast
    rw [abs_div,abs_of_pos hm,abs_of_nonneg (by positivity)]
    apply (div_le_iff₀ hm).2
    simpa using (show (2:ℚ)*(j%(M:ℕ):ℚ) ≤ (M:ℕ) by exact_mod_cast h)
  · push_cast
    have hr' : (j%(M:ℕ):ℚ) ≤ (M:ℕ) := by exact_mod_cast hr.le
    have h' : ((M:ℕ):ℚ) < 2*(j%(M:ℕ):ℚ) := by
      exact_mod_cast (by omega : (M:ℕ) < 2*(j%(M:ℕ)))
    rw [abs_div,abs_of_pos hm,abs_of_nonpos (by linarith)]
    apply (div_le_iff₀ hm).2
    linarith

theorem signedScale_root (M : ℕ+) (j : ℕ) :
    Complex.exp ((signedScale M j : ℂ)*(Real.pi:ℂ)*Complex.I) =
      root M ^ j := by
  have hm : (M:ℂ) ≠ 0 := by positivity
  let r := j%(M:ℕ)
  have hpow : root M ^ j = root M ^ r :=
    pow_eq_pow_mod j (rootPrimitive M).pow_eq_one
  rw [hpow]
  unfold signedScale signedIndex
  split_ifs with h
  · unfold root
    rw [← Complex.exp_natCast_mul]
    congr 1
    push_cast
    dsimp [r]
    field_simp <;> ring
  · have he : (2*((r:ℂ)-(M:ℂ))/(M:ℂ))*(Real.pi:ℂ)*Complex.I =
        (r:ℂ)*(2*(Real.pi:ℂ)*Complex.I/(M:ℂ))-
          2*(Real.pi:ℂ)*Complex.I := by
      field_simp <;> ring
    push_cast
    rw [he,sub_eq_add_neg,Complex.exp_add,Complex.exp_neg,
      Complex.exp_two_pi_mul_I,inv_one,mul_one]
    unfold root
    rw [← Complex.exp_natCast_mul]

-- The same real projection, with direct independent root-power
-- balls and l1 weighting instead of interval Horner inflation.
def realPowerBall (M : ℕ+) (n bits m j : ℕ) : Ball :=
  (angleRect (splitAngle n bits (signedScale M j)) m).re

theorem realPowerBall_sound (M : ℕ+) (n bits m j : ℕ)
    (guard : |(splitAngle n bits (signedScale M j)).center|/(m+1:ℕ) ≤ 1/2) :
    Contains (realPowerBall M n bits m j) ((root M)^j).re := by
  have h := angleRect_sound (splitAngle n bits (signedScale M j)) m _
    (splitAngle_sound n bits (signedScale M j)) guard
  have he : Complex.exp ((((signedScale M j : ℝ)*Real.pi : ℝ):ℂ)*Complex.I) =
      root M ^ j := by
    simpa only [Complex.ofReal_mul,Complex.ofReal_ratCast] using signedScale_root M j
  rw [he] at h
  exact h.1

def projectReal (B : ℕ → Ball) : List ℚ → Ball
  | [] => point 0
  | a::as => plus (times (point a) (B as.length)) (projectReal B as)

theorem projectReal_sound (z : ℂ) (B : ℕ → Ball)
    (h : ∀ j, Contains (B j) (z^j).re) (as : List ℚ) :
    Contains (projectReal B as) (complexEval z as).re := by
  induction as with
  | nil => simp [projectReal,complexEval,Contains,point]
  | cons a as ih =>
    have ha := times_sound (point_sound a) (h as.length)
    have hs := plus_sound ha ih
    simpa [projectReal,complexEval,Complex.add_re,Complex.mul_re] using hs

def coefficientL1 : List ℚ → ℚ
  | [] => 0
  | a::as => |a|+coefficientL1 as

theorem projectReal_radius (B : ℕ → Ball) (eta : ℚ)
    (h : ∀ j, (B j).radius ≤ eta) (as : List ℚ) :
    (projectReal B as).radius ≤ coefficientL1 as*eta := by
  induction as with
  | nil => simp [projectReal,point,coefficientL1]
  | cons a as ih =>
    simp only [projectReal,coefficientL1,plus,times,point,
      mul_zero,zero_mul,add_zero,zero_add]
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (h _) (abs_nonneg _)) ih

theorem actual_real_projection (M : ℕ+) (n bits m : ℕ) (as : List ℚ)
    (guard : ∀ j, |(splitAngle n bits (signedScale M j)).center|/(m+1:ℕ) ≤ 1/2) :
    Contains (projectReal (realPowerBall M n bits m) as) (complexEval (root M) as).re :=
  projectReal_sound _ _ (fun j => realPowerBall_sound M n bits m j (guard j)) as

#print axioms signedScale_root
#print axioms projectReal_sound
#print axioms projectReal_radius
#print axioms actual_real_projection

-- The real Taylor coordinate is exactly the finite cosine series
-- used by the executable, with no discarded odd-order real term.
def cosinePrefix (t : ℚ) : ℕ → ℚ
  | 0 => 0
  | k+1 => cosinePrefix t k + (-1:ℚ)^k*t^(2*k)/(2*k).factorial

theorem gaussian_even_odd (t : ℚ) (k : ℕ) :
    gpow (0,t) (2*k) = ((-1:ℚ)^k*t^(2*k),0) ∧
    gpow (0,t) (2*k+1) = (0,(-1:ℚ)^k*t^(2*k+1)) := by
  induction k with
  | zero => norm_num [gpow,gmul]
  | succ k ih =>
    have he : 2*(k+1)=2*k+1+1 := by omega
    constructor
    · rw [he,gpow,ih.2]
      simp [gmul,pow_succ,show 2*(k+1)=2*k+1+1 by omega]
      ring
    · have hn : gpow (0,t) (2*(k+1)) =
          ((-1:ℚ)^(k+1)*t^(2*(k+1)),0) := by
        rw [he,gpow,ih.2]
        simp [gmul,pow_succ,show 2*(k+1)=2*k+1+1 by omega]
        ring
      rw [gpow,hn]
      simp [gmul,pow_succ]

theorem taylor_real_even (t : ℚ) (k : ℕ) :
    (taylor t (2*k)).1 = cosinePrefix t k := by
  induction k with
  | zero => simp [taylor,cosinePrefix]
  | succ k ih =>
    change (∑ j ∈ range (2*(k+1)), (gpow (0,t) j).1 / j.factorial) = _
    rw [show 2*(k+1)=2*k+1+1 by omega,Finset.sum_range_succ,
      Finset.sum_range_succ,(gaussian_even_odd t k).1,
      (gaussian_even_odd t k).2]
    change (taylor t (2*k)).1 + _ + _ = _
    rw [ih]
    simp [cosinePrefix]

-- Quantitative uniform tail on the symmetric chart. The base
-- comparison is exact rational arithmetic; further steps use the
-- existing recurrence, not a numerical fit to factorial growth.
theorem symmetric_tail_bound (t : ℚ) (b : ℕ) (ht : |t| ≤ 4) :
    tailError t (32+2*b) ≤ 1/(2:ℚ)^(2*b) := by
  have hg : |t|/(32+1:ℕ) ≤ (1/2:ℚ) := by
    norm_num
    linarith
  have hbase : tailError t 32 ≤ 1 := by
    unfold tailError
    calc
      2*|t|^32/(32:ℕ).factorial ≤ 2*(4:ℚ)^32/(32:ℕ).factorial := by
        gcongr
      _ ≤ 1 := by norm_num [Nat.factorial]
  exact (tailError_refine t 32 (2*b) hg).trans
    (div_le_div_of_nonneg_right hbase (by positivity))

theorem symmetric_guard (t : ℚ) (b : ℕ) (ht : |t| ≤ 4) :
    |t|/(32+2*b+1:ℕ) ≤ (1/2:ℚ) := by
  apply (div_le_iff₀ (by positivity : (0:ℚ)<(32+2*b+1:ℕ))).2
  push_cast
  have hb : (0:ℚ) ≤ b := by positivity
  linarith

-- A scalar multiple of the acquired pi center is never larger in
-- magnitude than that center on the symmetric representative.
theorem symmetric_center_bound (M : ℕ+) (n bits j : ℕ)
    (hp : |(splitPiBall n bits).center| ≤ 4) :
    |(splitAngle n bits (signedScale M j)).center| ≤ 4 := by
  change |signedScale M j*(splitPiBall n bits).center| ≤ 4
  rw [abs_mul]
  calc
    _ ≤ 1*|(splitPiBall n bits).center| :=
      mul_le_mul_of_nonneg_right (signedScale_bound M j) (abs_nonneg _)
    _ ≤ 4 := by simpa using hp

theorem actual_real_power_budget (M : ℕ+) (n bits b j : ℕ)
    (hp : |(splitPiBall n bits).center| ≤ 4) :
    Contains (realPowerBall M n bits (32+2*b) j) ((root M)^j).re ∧
    (realPowerBall M n bits (32+2*b) j).radius ≤
      (splitPiBall n bits).radius+1/(2:ℚ)^(2*b) := by
  have ht := symmetric_center_bound M n bits j hp
  refine ⟨realPowerBall_sound M n bits (32+2*b) j
    (symmetric_guard _ b ht),?_⟩
  change (splitAngle n bits (signedScale M j)).radius +
    tailError (splitAngle n bits (signedScale M j)).center (32+2*b) ≤ _
  rw [splitAngle_radius]
  have hr : 0 ≤ (splitPiBall n bits).radius := by
    exact_mod_cast (abs_nonneg _).trans (splitPiBall_sound n bits)
  exact add_le_add (by simpa using mul_le_mul_of_nonneg_right
    (signedScale_bound M j) hr) (symmetric_tail_bound _ b ht)

-- The concrete even-prefix Machin width. Use the actual denominator
-- of each term, then relax only by positive denominator inequalities.
theorem split_width_bound (b : ℕ) :
    splitUpper b-splitLower b ≤ 4/(25:ℚ)^(2*b) := by
  have hwidth : splitUpper b-splitLower b =
      16*atanTerm 5 (2*b)+4*atanTerm 239 (2*b) := by
    unfold splitUpper splitLower
    ring
  rw [hwidth]
  have h5 : atanTerm 5 (2*b) ≤ (1/5:ℚ)/(25:ℚ)^(2*b) := by
    unfold atanTerm
    rw [show (-1:ℚ)^(2*b)=1 by simp,pow_succ,pow_mul]
    norm_num
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have hb : (0:ℚ) ≤ b := by positivity
    push_cast
    nlinarith [show (0:ℚ) ≤ (25:ℚ)^(2*b) by positivity,
      mul_nonneg hb (show (0:ℚ) ≤ (25:ℚ)^(2*b) by positivity)]
  have h239 : atanTerm 239 (2*b) ≤ (1/239:ℚ)/(25:ℚ)^(2*b) := by
    unfold atanTerm
    rw [show (-1:ℚ)^(2*b)=1 by simp,pow_succ,pow_mul]
    norm_num
    have hp : (25:ℚ)^(2*b) ≤ (57121:ℚ)^(2*b) := by
      gcongr <;> norm_num
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    push_cast
    nlinarith [mul_nonneg (show (0:ℚ) ≤ b by positivity)
      (show (0:ℚ) ≤ (57121:ℚ)^(2*b) by positivity)]
  calc
    _ ≤ 16*((1/5:ℚ)/25^(2*b))+4*((1/239:ℚ)/25^(2*b)) := by linarith
    _ ≤ 4/(25:ℚ)^(2*b) := by
      rw [mul_div_assoc,mul_div_assoc,← add_div]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

-- Match pi_terms(k)=2*b and bits=max(24,b+8), where b is
-- the positive bit length. The bound is uniform in the conductor.
def precisionBits (b : ℕ) : ℕ := max 24 (b+8)

theorem split_center_bound (b : ℕ) (hb : 1 ≤ b) :
    |(splitPiBall b (precisionBits b)).center| ≤ 4 := by
  have hw := split_width_bound b
  have hp : (625:ℚ) ≤ (25:ℚ)^(2*b) := by
    calc
      (625:ℚ) = (25:ℚ)^2 := by norm_num
      _ ≤ _ := by gcongr <;> omega
  have hw' : splitUpper b-splitLower b ≤ (4/625:ℚ) :=
    hw.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp)
  have hs := split_interval_sound b
  have hc := dyadicMidpoint_error (splitLower b) (splitUpper b) (precisionBits b)
  have hbits : (256:ℚ) ≤ (2:ℚ)^(precisionBits b) := by
    calc
      (256:ℚ) = (2:ℚ)^8 := by norm_num
      _ ≤ _ := by gcongr; unfold precisionBits; omega
  have hcr := hc.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hbits)
  have hwidth : ((splitUpper b:ℝ)-(splitLower b:ℝ)) ≤ 4/625 := by exact_mod_cast hw'
  have hcenter : |((dyadicMidpoint (splitLower b) (splitUpper b) (precisionBits b):ℚ):ℝ)-
      ((splitLower b:ℝ)+(splitUpper b:ℝ))/2| ≤ 1/256 := by exact_mod_cast hcr
  have hpi1 := Real.pi_gt_three
  have hpi2 := Real.pi_lt_d2
  change |dyadicMidpoint (splitLower b) (splitUpper b) (precisionBits b)| ≤ 4
  apply abs_le.mpr
  have hbound : -(4:ℝ) ≤ (dyadicMidpoint (splitLower b) (splitUpper b) (precisionBits b):ℝ) ∧
      (dyadicMidpoint (splitLower b) (splitUpper b) (precisionBits b):ℝ) ≤ 4 := by
    constructor <;> linarith [hs.1,hs.2,(abs_le.mp hcenter).1,(abs_le.mp hcenter).2]
  exact ⟨by exact_mod_cast hbound.1,by exact_mod_cast hbound.2⟩

theorem split_level_radius (b : ℕ) :
    (splitPiBall b (precisionBits b)).radius ≤ 3/(2:ℚ)^b := by
  have hp : (2:ℚ)^b ≤ (25:ℚ)^(2*b) := by
    rw [pow_mul]
    gcongr <;> norm_num
  have hbits : (2:ℚ)^b ≤ (2:ℚ)^(precisionBits b) := by
    gcongr
    unfold precisionBits
    omega
  have h1 := div_le_div_of_nonneg_left (show (0:ℚ) ≤ 4 by norm_num) (by positivity) hp
  have h2 := div_le_div_of_nonneg_left (show (0:ℚ) ≤ 1 by norm_num) (by positivity) hbits
  have hw := split_width_bound b
  have hr := splitPiBall_radius b (precisionBits b)
  linarith

-- A convenient uniform bound, slightly more conservative than the
-- executable's 3/k allocation. All integer b>=1 are covered.
theorem uniform_power_budget (M : ℕ+) (b j : ℕ) (hb : 1 ≤ b) :
    Contains (realPowerBall M b (precisionBits b) (32+2*b) j) ((root M)^j).re ∧
    (realPowerBall M b (precisionBits b) (32+2*b) j).radius ≤ 4/(2:ℚ)^b := by
  have h := actual_real_power_budget M b (precisionBits b) b j (split_center_bound b hb)
  have hp : (2:ℚ)^b ≤ (2:ℚ)^(2*b) := by gcongr <;> omega
  have ht := div_le_div_of_nonneg_left (show (0:ℚ) ≤ 1 by norm_num) (by positivity) hp
  exact ⟨h.1,by linarith [h.2,split_level_radius b]⟩

#print axioms split_width_bound
#print axioms uniform_power_budget
#print axioms taylor_real_even
#print axioms symmetric_tail_bound
#print axioms actual_real_power_budget

theorem positive_square_normalization (N : ℕ+) (z : ℂ)
    (hsq : z^2 = 1 / (N : ℂ)) (hp : 0 < z.re) : z = alpha N := by
  have ha : 0 < (alpha N).re := by
    have he : alpha N = (Real.sqrt (1/(N : ℝ)) : ℂ) := by
      simp [alpha, one_div, Real.sqrt_inv]
    rw [he]
    exact Real.sqrt_pos.2 (by positivity)
  have he : (z-alpha N)*(z+alpha N)=0 := by
    rw [← alphaSquared N] at hsq
    linear_combination hsq
  rcases mul_eq_zero.mp he with h | h
  · exact sub_eq_zero.mp h
  · have hr := congrArg Complex.re h
    simp only [Complex.add_re, Complex.zero_re] at hr
    linarith

theorem positive_list_normalization (N M : ℕ+) (as : List ℚ)
    (hsq : (encode as ^ 2) %ₘ cyclo M = C (1/(N : ℚ)))
    (r : Rect) (hr : r.sound (root M))
    (hp : 0 < (lower (enclose r as).re : ℝ)) :
    complexEval (root M) as = alpha N := by
  have he := root_interpretation (cyclo M) (encode as ^ 2)
    (root M) (cycloRootEval M)
  rw [hsq, eval₂_C, eval₂_pow, complexEval_encode] at he
  have hball := (enclose_sound hr as).1
  rw [same_list_eval] at hball
  apply positive_square_normalization N
  · simpa using he.symm
  · exact hp.trans_le (endpoints hball).1

-- Reuse the actual reduced-list conservation receipt rather than
-- requiring a separately asserted modByMonic result or analytic sign.
theorem positive_square_receipt (N M : ℕ+) (as q : List ℚ)
    (hsq : encode as * encode as =
      encode [1/(N : ℚ)] + encode (modulusList M)*encode q)
    (r : Rect) (hr : r.sound (root M))
    (hp : 0 < (lower (enclose r as).re : ℝ)) :
    complexEval (root M) as = alpha N := by
  have he := conserved_root_eval M _ _ _ hsq
  rw [eval₂_mul, complexEval_encode, constant_root_eval] at he
  have hball := (enclose_sound hr as).1
  rw [same_list_eval] at hball
  apply positive_square_normalization N
  · simpa [pow_two] using he
  · exact hp.trans_le (endpoints hball).1

-- Native payload retains the reduced beta and its own reduction
-- quotient. Consume both conservation identities at the actual root,
-- without asking the native producer to synthesize another quotient.
theorem positive_two_square_receipts (N M : ℕ+) (as beta aq bq : List ℚ)
    (hsq : encode as * encode as =
      encode beta + encode (modulusList M)*encode aq)
    (hb : encode [1/(N : ℚ)] =
      encode beta + encode (modulusList M)*encode bq)
    (r : Rect) (hr : r.sound (root M))
    (hp : 0 < (lower (enclose r as).re : ℝ)) :
    complexEval (root M) as = alpha N := by
  have he := conserved_root_eval M _ _ _ hsq
  have hbeta := conserved_root_eval M _ _ _ hb
  rw [eval₂_mul,complexEval_encode] at he
  rw [complexEval_encode,constant_root_eval] at hbeta
  have hball := (enclose_sound hr as).1
  rw [same_list_eval] at hball
  apply positive_square_normalization N
  · simpa [pow_two] using he.trans hbeta.symm
  · exact hp.trans_le (endpoints hball).1

#print axioms positive_two_square_receipts

section WholeReceipt
open DASHI.ShorBornCumulativeWeldExact
open DASHI.ShorGridLawCouplingExact
open DASHI.ShorCertifiedIntervalObservationExact
open DASHI.ShorFiniteTicketMeasurementExact
open scoped ENNReal BigOperators
variable {Target : Type*} [Fintype Target]

-- Original two Fourier stages and the SAME row-local target chart.
-- Both reduced outputs and their polynomial quotients are retained.
-- The receipt boundary is explicit: no cross-kernel equality cast.
theorem whole_original_receipts (M N : ℕ+)
    (order : (M : ℕ) = 4*(N : ℕ))
    (a aq : List ℚ)
    (hsq : encode a * encode a =
      encode [1/(N : ℚ)] + encode (modulusList M)*encode aq)
    (r : Rect) (hr : r.sound (root M))
    (hp : 0 < (lower (enclose r a).re : ℝ))
    (p : ZMod N → Target ≃ Target)
    (input prep pq out oq : Matrix (ZMod N) Target (List ℚ))
    (prepReceipt : ∀ i j, forwardRaw a input i j =
      encode (prep i j) + encode (modulusList M)*encode (pq i j))
    (outReceipt : ∀ i j, forwardRaw a (fun k l => prep k (p k l)) i j =
      encode (out i j) + encode (modulusList M)*encode (oq i j)) :
    representedTable M N out =
      transform N (permuteTarget p (transform N (representedTable M N input))) := by
  have ha := positive_square_receipt N M a aq hsq r hr hp
  have hprep := forward_table_correspondence M N order a ha input prep pq prepReceipt
  have hout := forward_table_correspondence M N order a ha
    (fun k l => prep k (p k l)) out oq outReceipt
  rw [hout]
  have hperm : representedTable M N (fun k l => prep k (p k l)) =
      permuteTarget p (representedTable M N prep) := rfl
  rw [hperm,hprep]

-- Consume those exact same receipts at the arbitrary-event endpoint.
-- A single refusal allowance covers the entire event, not one copy
-- for each successful outcome. Positivity/precision are admitted by
-- the existing finite enclosure producer.
theorem whole_original_event (M N : ℕ+)
    (order : (M : ℕ) = 4*(N : ℕ))
    (a aq : List ℚ)
    (hsq : encode a * encode a =
      encode [1/(N : ℚ)] + encode (modulusList M)*encode aq)
    (r : Rect) (hr : r.sound (root M))
    (hp : 0 < (lower (enclose r a).re : ℝ))
    (p : ZMod N → Target ≃ Target)
    (input prep pq out oq : Matrix (ZMod N) Target (List ℚ))
    (prepReceipt : ∀ i j, forwardRaw a input i j =
      encode (prep i j) + encode (modulusList M)*encode (pq i j))
    (outReceipt : ∀ i j, forwardRaw a (fun k l => prep k (p k l)) i j =
      encode (out i j) + encode (modulusList M)*encode (oq i j))
    (eps : ℚ) (c : Cuts) (accepted : acceptRepresentedTable r out eps = some c)
    (d : ℕ) [NeZero d] (pred : ℕ → Bool) :
    let original := transform N
      (permuteTarget p (transform N (representedTable M N input)))
    let ws := weights original
    uniformUnit (gridPredicateEvent ws.length c d pred) ≤
      uniformUnit (originalPredicateEvent ws pred) ∧
    uniformUnit (originalPredicateEvent ws pred) ≤
      uniformUnit (gridPredicateEvent ws.length c d pred) +
        gridLaw ws.length c d none := by
  dsimp
  rw [← whole_original_receipts M N order a aq hsq r hr hp p
    input prep pq out oq prepReceipt outReceipt]
  obtain ⟨hm,hc⟩ := acceptRepresentedTable_sound M N r hr out eps c accepted
  exact predicate_mass_bracket _ (weights_nonnegative _ hm)
    (weights_normalized _ hm) c (eps : ℝ) hc d pred

-- Receiver for the actual native payload: both square quotients,
-- both Fourier quotients, and the original oracle permutation.
theorem whole_native_payload (M N : ℕ+)
    (order : (M : ℕ) = 4*(N : ℕ))
    (a beta aq bq : List ℚ)
    (hsq : encode a * encode a = encode beta + encode (modulusList M)*encode aq)
    (hb : encode [1/(N : ℚ)] = encode beta + encode (modulusList M)*encode bq)
    (r : Rect) (hr : r.sound (root M))
    (hp : 0 < (lower (enclose r a).re : ℝ))
    (p : ZMod N → Target ≃ Target)
    (input prep pq out oq : Matrix (ZMod N) Target (List ℚ))
    (prepReceipt : ∀ i j, forwardRaw a input i j =
      encode (prep i j) + encode (modulusList M)*encode (pq i j))
    (outReceipt : ∀ i j, forwardRaw a (fun k l => prep k (p k l)) i j =
      encode (out i j) + encode (modulusList M)*encode (oq i j)) :
    representedTable M N out =
      transform N (permuteTarget p (transform N (representedTable M N input))) := by
  have ha := positive_two_square_receipts N M a beta aq bq hsq hb r hr hp
  have hprep := forward_table_correspondence M N order a ha input prep pq prepReceipt
  have hout := forward_table_correspondence M N order a ha
    (fun k l => prep k (p k l)) out oq outReceipt
  rw [hout]
  have hperm : representedTable M N (fun k l => prep k (p k l)) =
      permuteTarget p (representedTable M N prep) := rfl
  rw [hperm,hprep]

theorem whole_native_payload_event (M N : ℕ+)
    (order : (M : ℕ) = 4*(N : ℕ))
    (a beta aq bq : List ℚ)
    (hsq : encode a * encode a = encode beta + encode (modulusList M)*encode aq)
    (hb : encode [1/(N : ℚ)] = encode beta + encode (modulusList M)*encode bq)
    (r : Rect) (hr : r.sound (root M))
    (hp : 0 < (lower (enclose r a).re : ℝ))
    (p : ZMod N → Target ≃ Target)
    (input prep pq out oq : Matrix (ZMod N) Target (List ℚ))
    (prepReceipt : ∀ i j, forwardRaw a input i j =
      encode (prep i j) + encode (modulusList M)*encode (pq i j))
    (outReceipt : ∀ i j, forwardRaw a (fun k l => prep k (p k l)) i j =
      encode (out i j) + encode (modulusList M)*encode (oq i j))
    (eps : ℚ) (c : Cuts) (accepted : acceptRepresentedTable r out eps = some c)
    (d : ℕ) [NeZero d] (pred : ℕ → Bool) :
    let original := transform N (permuteTarget p (transform N (representedTable M N input)))
    let ws := weights original
    uniformUnit (gridPredicateEvent ws.length c d pred) ≤
      uniformUnit (originalPredicateEvent ws pred) ∧
    uniformUnit (originalPredicateEvent ws pred) ≤
      uniformUnit (gridPredicateEvent ws.length c d pred) + gridLaw ws.length c d none := by
  dsimp
  rw [← whole_native_payload M N order a beta aq bq hsq hb r hr hp p
    input prep pq out oq prepReceipt outReceipt]
  obtain ⟨hm,hc⟩ := acceptRepresentedTable_sound M N r hr out eps c accepted
  exact predicate_mass_bracket _ (weights_nonnegative _ hm)
    (weights_normalized _ hm) c (eps : ℝ) hc d pred

#print axioms whole_native_payload
#print axioms whole_native_payload_event

end WholeReceipt

#print axioms positive_square_receipt
#print axioms whole_original_receipts
#print axioms whole_original_event

#print axioms positive_square_normalization
#print axioms positive_list_normalization

end DASHI.ShorCertifiedAngleEnclosureExact
