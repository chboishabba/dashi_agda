import Mathlib

/-!
Generic rational enclosure algebra for public numerical mathematics.
Exact arithmetic on centers and radii; real semantics separately proved.
No method for acquiring cryptographic data or task-specific circuit.
-/
namespace DASHI.ShorRationalEnclosureAlgebraExact

structure Ball where
  center : ℚ
  radius : ℚ

def Contains (b : Ball) (x : ℝ) : Prop :=
  |x - (b.center : ℝ)| ≤ (b.radius : ℝ)

def point (q : ℚ) : Ball := ⟨q, 0⟩
def plus (a b : Ball) : Ball := ⟨a.center + b.center, a.radius + b.radius⟩
def neg (a : Ball) : Ball := ⟨-a.center, a.radius⟩
def times (a b : Ball) : Ball :=
  ⟨a.center*b.center,
    |a.center|*b.radius + |b.center|*a.radius + a.radius*b.radius⟩

theorem point_sound (q : ℚ) : Contains (point q) (q : ℝ) := by
  simp [Contains, point]

theorem plus_sound {a b : Ball} {x y : ℝ}
    (ha : Contains a x) (hb : Contains b y) : Contains (plus a b) (x+y) := by
  unfold Contains plus at *
  push_cast
  calc
    |x+y-((a.center : ℝ)+(b.center : ℝ))| =
      |(x-(a.center : ℝ))+(y-(b.center : ℝ))| := by congr 1 <;> ring
    _ ≤ |x-(a.center : ℝ)|+|y-(b.center : ℝ)| := abs_add_le _ _
    _ ≤ (a.radius : ℝ)+(b.radius : ℝ) := add_le_add ha hb

theorem neg_sound {a : Ball} {x : ℝ} (ha : Contains a x) : Contains (neg a) (-x) := by
  unfold Contains neg at *
  push_cast
  rw [show -x - -(a.center : ℝ) = -(x-(a.center : ℝ)) by ring, abs_neg]
  exact ha

theorem times_sound {a b : Ball} {x y : ℝ}
    (ha : Contains a x) (hb : Contains b y) : Contains (times a b) (x*y) := by
  unfold Contains times at *
  push_cast
  have ar : 0 ≤ (a.radius : ℝ) := (abs_nonneg _).trans ha
  have br : 0 ≤ (b.radius : ℝ) := (abs_nonneg _).trans hb
  calc
    |x*y-(a.center : ℝ)*(b.center : ℝ)| =
        |((a.center : ℝ)*(y-(b.center : ℝ))+
          (b.center : ℝ)*(x-(a.center : ℝ)))+
          (x-(a.center : ℝ))*(y-(b.center : ℝ))| := by congr 1 <;> ring
    _ ≤ |(a.center : ℝ)*(y-(b.center : ℝ))+
           (b.center : ℝ)*(x-(a.center : ℝ))|+
         |(x-(a.center : ℝ))*(y-(b.center : ℝ))| := abs_add_le _ _
    _ ≤ (|(a.center : ℝ)*(y-(b.center : ℝ))|+
         |(b.center : ℝ)*(x-(a.center : ℝ))|)+
         |(x-(a.center : ℝ))*(y-(b.center : ℝ))| :=
      add_le_add_right (abs_add_le _ _) _
    _ ≤ |(a.center : ℝ)|*(b.radius : ℝ)+|(b.center : ℝ)|*(a.radius : ℝ)+
        (a.radius : ℝ)*(b.radius : ℝ) := by
      simp only [abs_mul]
      exact add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left hb (abs_nonneg _))
        (mul_le_mul_of_nonneg_left ha (abs_nonneg _)))
        (mul_le_mul ha hb (abs_nonneg _) ar)

structure Rect where
  re im : Ball

def Rect.sound (a : Rect) (z : ℂ) : Prop := Contains a.re z.re ∧ Contains a.im z.im
def realPoint (q : ℚ) : Rect := ⟨point q, point 0⟩
def rplus (a b : Rect) : Rect := ⟨plus a.re b.re, plus a.im b.im⟩
def rtimes (a b : Rect) : Rect :=
  ⟨plus (times a.re b.re) (neg (times a.im b.im)),
   plus (times a.re b.im) (times a.im b.re)⟩
def rstar (a : Rect) : Rect := ⟨a.re, neg a.im⟩

theorem realPoint_sound (q : ℚ) : (realPoint q).sound (q : ℂ) := by
  constructor
  · simpa [realPoint] using point_sound q
  · simpa [realPoint] using point_sound 0

theorem rplus_sound {a b : Rect} {x y : ℂ}
    (ha : a.sound x) (hb : b.sound y) : (rplus a b).sound (x+y) := by
  exact ⟨plus_sound ha.1 hb.1, plus_sound ha.2 hb.2⟩

theorem rtimes_sound {a b : Rect} {x y : ℂ}
    (ha : a.sound x) (hb : b.sound y) : (rtimes a b).sound (x*y) := by
  constructor
  · simpa [rtimes, Complex.mul_re, sub_eq_add_neg] using
      plus_sound (times_sound ha.1 hb.1) (neg_sound (times_sound ha.2 hb.2))
  · simpa [rtimes, Complex.mul_im, add_comm] using
      plus_sound (times_sound ha.1 hb.2) (times_sound ha.2 hb.1)

theorem rstar_sound {a : Rect} {z : ℂ}
    (h : a.sound z) : (rstar a).sound (star z) := by
  exact ⟨h.1, neg_sound h.2⟩

def rpow (a : Rect) : ℕ → Rect
  | 0 => realPoint 1
  | n+1 => rtimes (rpow a n) a

theorem rpow_sound {a : Rect} {z : ℂ} (h : a.sound z) (n : ℕ) :
    (rpow a n).sound (z^n) := by
  induction n with
  | zero => simpa [rpow] using realPoint_sound 1
  | succ n ih => simpa [rpow, pow_succ] using rtimes_sound ih h

def listEval (z : ℂ) : List ℚ → ℂ
  | [] => 0
  | q :: qs => (q : ℂ)*z^qs.length + listEval z qs

def enclose (a : Rect) : List ℚ → Rect
  | [] => realPoint 0
  | q :: qs => rplus (rtimes (realPoint q) (rpow a qs.length)) (enclose a qs)

theorem enclose_sound {a : Rect} {z : ℂ} (h : a.sound z) (qs : List ℚ) :
    (enclose a qs).sound (listEval z qs) := by
  induction qs with
  | nil => simpa [enclose,listEval] using realPoint_sound 0
  | cons q qs ih =>
    exact rplus_sound (rtimes_sound (realPoint_sound q) (rpow_sound h qs.length)) ih

def mass (a : Rect) : Ball := plus (times a.re a.re) (times a.im a.im)

theorem mass_sound {a : Rect} {z : ℂ} (h : a.sound z) :
    Contains (mass a) (Complex.normSq z) := by
  simpa [mass, Complex.normSq_apply] using
    plus_sound (times_sound h.1 h.1) (times_sound h.2 h.2)

-- Formal normalization pair is evaluated, not declared injective.
def pairEval (z : ℂ) (alpha : ℝ) (p q : List ℚ) : ℂ :=
  listEval z p + (alpha : ℂ)*listEval z q

def pairEnclose (a : Rect) (alpha : Ball) (p q : List ℚ) : Rect :=
  rplus (enclose a p) (rtimes ⟨alpha, point 0⟩ (enclose a q))

theorem pairEnclose_sound {a : Rect} {z : ℂ} {b : Ball} {alpha : ℝ}
    (hz : a.sound z) (ha : Contains b alpha) (p q : List ℚ) :
    (pairEnclose a b p q).sound (pairEval z alpha p q) := by
  have hreal : (Rect.mk b (point 0)).sound (alpha : ℂ) := by
    exact ⟨ha, by simp [Contains,point]⟩
  exact rplus_sound (enclose_sound hz p) (rtimes_sound hreal (enclose_sound hz q))

-- Rational bisection of a nonnegative square root. The interval
-- endpoints are computed from the supplied rational radicand.
structure Bracket where
  lo hi : ℚ

def sqrtStep (r : ℚ) (b : Bracket) : Bracket :=
  let m := (b.lo+b.hi)/2
  if m*m ≤ r then ⟨m,b.hi⟩ else ⟨b.lo,m⟩

def sqrtRefine (r : ℚ) : ℕ → Bracket → Bracket
  | 0,b => b
  | n+1,b => sqrtStep r (sqrtRefine r n b)

def SqrtSound (r : ℚ) (b : Bracket) : Prop :=
  0 ≤ (b.lo : ℝ) ∧ (b.lo : ℝ) ≤ Real.sqrt (r : ℝ) ∧
    Real.sqrt (r : ℝ) ≤ (b.hi : ℝ)

theorem sqrtStep_sound (r : ℚ) (hr : 0 ≤ r) (b : Bracket) (h : SqrtSound r b) :
    SqrtSound r (sqrtStep r b) := by
  have hr' : 0 ≤ (r : ℝ) := by exact_mod_cast hr
  have hs := Real.sq_sqrt hr'
  have hn := Real.sqrt_nonneg (r : ℝ)
  have hm : 0 ≤ ((b.lo : ℝ)+(b.hi : ℝ))/2 := by linarith [h.1,h.2.1,h.2.2]
  unfold sqrtStep
  dsimp
  split_ifs with he
  · have he' : (((b.lo : ℝ)+(b.hi : ℝ))/2)^2 ≤ (r : ℝ) := by
      have hh : (((b.lo+b.hi)/2 : ℚ) : ℝ)*(((b.lo+b.hi)/2 : ℚ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast he
      push_cast at hh
      simpa [pow_two] using hh
    unfold SqrtSound
    push_cast
    refine ⟨hm, ?_, h.2.2⟩
    by_contra! hc
    have hp := mul_pos (sub_pos.mpr hc) (show 0 < ((b.lo : ℝ)+(b.hi : ℝ))/2 + Real.sqrt (r : ℝ) by linarith)
    nlinarith
  · have he' : (r : ℝ) < (((b.lo : ℝ)+(b.hi : ℝ))/2)^2 := by
      have hh : (r : ℝ) < (((b.lo+b.hi)/2 : ℚ) : ℝ)*(((b.lo+b.hi)/2 : ℚ) : ℝ) := by exact_mod_cast lt_of_not_ge he
      push_cast at hh
      simpa [pow_two] using hh
    unfold SqrtSound
    push_cast
    refine ⟨h.1,h.2.1,?_⟩
    by_contra! hc
    have hp := mul_pos (sub_pos.mpr hc) (show 0 < Real.sqrt (r : ℝ)+((b.lo : ℝ)+(b.hi : ℝ))/2 by linarith)
    nlinarith

theorem sqrtStep_width (r : ℚ) (b : Bracket) :
    (sqrtStep r b).hi - (sqrtStep r b).lo = (b.hi-b.lo)/2 := by
  unfold sqrtStep
  dsimp
  split_ifs <;> ring

theorem sqrtRefine_sound (r : ℚ) (hr : 0 ≤ r) (b : Bracket) (h : SqrtSound r b) (n : ℕ) :
    SqrtSound r (sqrtRefine r n b) := by
  induction n with
  | zero => exact h
  | succ n ih => exact sqrtStep_sound r hr _ ih

theorem sqrtRefine_width (r : ℚ) (b : Bracket) (n : ℕ) :
    (sqrtRefine r n b).hi-(sqrtRefine r n b).lo = (b.hi-b.lo)/2^n := by
  induction n with
  | zero => simp [sqrtRefine]
  | succ n ih =>
    change (sqrtStep r (sqrtRefine r n b)).hi - (sqrtStep r (sqrtRefine r n b)).lo = _
    rw [sqrtStep_width, ih, pow_succ, div_div]

#print axioms times_sound
#print axioms pairEnclose_sound
#print axioms mass_sound
#print axioms sqrtRefine_sound
#print axioms sqrtRefine_width
end DASHI.ShorRationalEnclosureAlgebraExact
