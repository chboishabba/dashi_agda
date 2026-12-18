import T5E8TableIWindowWeld
import Mathlib.NumberTheory.Real.Irrational

/-!
Johl Brown / DASHI: literal four-coordinate reopeners and irrational
lattice separation on the original Table-I eigenplanes.
Elser/Sloane, classical E8/H4 and irrationality of sqrt(5) retain credit.
No alternate phase, metric or projection. Source-written.
-/
namespace DASHI.T5E8TableISectorExact
open DASHI.T5E8VoronoiRootCompleteness
open DASHI.T5E8LiteralWindow
noncomputable section

abbrev R4 := Fin 4 → ℝ
def top (x : R8) : R4 := ![x 0,x 1,x 2,x 3]

-- K has block form [I B; B^T -I], B B^T = 4I.
-- The exact eigenplane is a graph over the first four coordinates.
def reopen (t : ℝ) (u : R4) : R8 :=
  ![u 0,u 1,u 2,u 3,
    (u 0-u 1-u 2-u 3)/(t+1),
    (u 0+u 1-u 2+u 3)/(t+1),
    (u 0+u 1+u 2-u 3)/(t+1),
    (u 0-u 1+u 2+u 3)/(t+1)]

theorem top_reopen (t : ℝ) (u : R4) : top (reopen t u) = u := by
  funext i
  fin_cases i <;> rfl

theorem eigen_reopen (t : ℝ) (ht : t*t=5) (hn : t+1 ≠ 0) (u : R4) :
    K (reopen t u) = t • reopen t u := by
  funext i
  fin_cases i <;> simp [K,reopen] <;> field_simp [hn] <;>
    nlinarith [congrArg (fun z : ℝ => z*u 0) ht,
      congrArg (fun z : ℝ => z*u 1) ht,
      congrArg (fun z : ℝ => z*u 2) ht,
      congrArg (fun z : ℝ => z*u 3) ht]

theorem reopen_eigen (t : ℝ) (hn : t+1 ≠ 0) (x : R8)
    (h : K x = t • x) : reopen t (top x) = x := by
  funext i
  fin_cases i
  · rfl
  · rfl
  · rfl
  · rfl
  · have e := congrFun h (4 : Fin 8)
    simp [K] at e
    simp [reopen,top]
    apply (div_eq_iff hn).mpr
    linarith
  · have e := congrFun h (5 : Fin 8)
    simp [K] at e
    simp [reopen,top]
    apply (div_eq_iff hn).mpr
    linarith
  · have e := congrFun h (6 : Fin 8)
    simp [K] at e
    simp [reopen,top]
    apply (div_eq_iff hn).mpr
    linarith
  · have e := congrFun h (7 : Fin 8)
    simp [K] at e
    simp [reopen,top]
    apply (div_eq_iff hn).mpr
    linarith

theorem physical_reopen (x : R8) : reopen s (top (physical x)) = physical x :=
  reopen_eigen s (by linarith [s_pos]) _ (K_physical x)

theorem internal_reopen (x : R8) : reopen (-s) (top (internal x)) = internal x :=
  reopen_eigen (-s) (by intro h; nlinarith [s_sq]) _ (K_internal x)

-- Bidirectional four-coordinate parametrizations of the two actual
-- eigenspaces, not just a rank count from sampled points.
def plane (t : ℝ) := {x : R8 // K x = t • x}

def planeEquiv (t : ℝ) (ht : t*t=5) (hn : t+1 ≠ 0) : R4 ≃ plane t where
  toFun u := ⟨reopen t u,eigen_reopen t ht hn u⟩
  invFun x := top x.1
  left_inv := top_reopen t
  right_inv x := Subtype.ext (reopen_eigen t hn x.1 x.2)

def physicalPlane : R4 ≃ plane s :=
  planeEquiv s s_sq (by linarith [s_pos])

def internalPlane : R4 ≃ plane (-s) :=
  planeEquiv (-s) (by nlinarith [s_sq]) (by intro h; nlinarith [s_sq])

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

theorem sqrt5_irrational : Irrational s := by
  unfold s
  simpa using (show Nat.Prime 5 by decide).irrational_sqrt

/-- Neither original real eigenplane contains a nonzero integer point.
The proof uses the literal integer matrix, not a numerical eigenvalue. -/
theorem no_integral_eigen (x : Z8) (a : ℤ) (ha : a ≠ 0)
    (h : K (real x) = ((a : ℝ)*s) • real x) : x = 0 := by
  by_contra hn
  have nz : ∃ i : Fin 8, x i ≠ 0 := by
    by_contra hh
    push_neg at hh
    exact hn (funext hh)
  obtain ⟨i,hi⟩ := nz
  have e := congrFun h i
  rw [K_real] at e
  simp [real] at e
  have den : a*x i ≠ 0 := mul_ne_zero ha hi
  have denR : ((a*x i : ℤ) : ℝ) ≠ 0 := by exact_mod_cast den
  apply ((irrational_iff_ne_rational s).mp sqrt5_irrational (KZ x i) (a*x i) den)
  apply (eq_div_iff denR).mpr
  push_cast
  linarith [show (a:ℝ)*s*(x i:ℝ) = s*((a:ℝ)*(x i:ℝ)) by ring]

theorem physical_lattice_kernel (x : Z8) (h : physical (real x) = 0) : x = 0 := by
  have e : internal (real x) = real x := by
    have t := recombine (real x)
    rw [h,zero_add] at t
    exact t
  have k := K_internal (real x)
  rw [e] at k
  apply no_integral_eigen x (-1) (by decide)
  simpa using k

theorem internal_lattice_kernel (x : Z8) (h : internal (real x) = 0) : x = 0 := by
  have e : physical (real x) = real x := by
    have t := recombine (real x)
    rw [h,add_zero] at t
    exact t
  have k := K_physical (real x)
  rw [e] at k
  apply no_integral_eigen x 1 (by decide)
  simpa using k

end
end DASHI.T5E8TableISectorExact
