import Mathlib

/-!
Johl Brown / DASHI: exact complex eigenmode receiver for the ORIGINAL
integral cyclic chart. Prior art: Bayer-Fluckiger, Cyclotomic modular
lattices (2000); Elser/Sloane (1987); Thomas Krause, Standing Prime Waves
on Icosian Lattices (preprint, 12 Nov 2026). No novelty claim for the
classical trace realization or the split of primitive modes.
The Bishop-real identification is separate from this classical complex
receiver. Source-written, not Lean-kernel executed.
-/
namespace DASHI.T5E8ComplexEigen
noncomputable section
open scoped BigOperators Matrix
abbrev V := Fin 8 → ℂ

def exponent (m : Fin 8) : ℕ := (![1, 7, 11, 13, 17, 19, 23, 29] : Fin 8 → ℕ) m

def gram (i j : Fin 8) : ℤ := (!![2, -1, 0, 1, -1, 1, 0, -1; -1, 2, -1, 0, 1, -1, 1, 0; 0, -1, 2, -1, 0, 1, -1, 1; 1, 0, -1, 2, -1, 0, 1, -1; -1, 1, 0, -1, 2, -1, 0, 1; 1, -1, 1, 0, -1, 2, -1, 0; 0, 1, -1, 1, 0, -1, 2, -1; -1, 0, 1, -1, 1, 0, -1, 2] : Matrix (Fin 8) (Fin 8) ℤ) i j
def gramInv (i j : Fin 8) : ℤ := (!![2, 1, 0, -1, -1, -1, 0, 1; 1, 2, 1, 0, -1, -1, -1, 0; 0, 1, 2, 1, 0, -1, -1, -1; -1, 0, 1, 2, 1, 0, -1, -1; -1, -1, 0, 1, 2, 1, 0, -1; -1, -1, -1, 0, 1, 2, 1, 0; 0, -1, -1, -1, 0, 1, 2, 1; 1, 0, -1, -1, -1, 0, 1, 2] : Matrix (Fin 8) (Fin 8) ℤ) i j

def weightCoeff (i : Fin 8) : ℤ := (![3, -3, 0, 1, -1, 1, 2, -2] : Fin 8 → ℤ) i

def primitivePhase : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (1 / 30 : ℂ))

theorem primitivePhase_spec : IsPrimitiveRoot primitivePhase 30 := by
  simpa [primitivePhase] using
    Complex.isPrimitiveRoot_exp_of_coprime 1 30 (by norm_num) (by decide)

def phi30 (z : ℂ) : ℂ :=
  z^8 + z^7 - z^5 - z^4 - z^3 + z + 1

theorem phi30_of_primitive {z : ℂ} (h : IsPrimitiveRoot z 30) : phi30 z = 0 := by
  have h30 := h.pow_eq_one
  have h15ne : z^15 ≠ 1 := fun he => (by norm_num : ¬ 30 ∣ 15)
    ((h.pow_eq_one_iff_dvd 15).mp he)
  have h15 : z^15 + 1 = 0 := by
    have hh : (z^15 - 1) * (z^15 + 1) = 0 := by
      linear_combination h30
    exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr h15ne)
  have h5 : z^5 + 1 ≠ 0 := by
    intro he
    have hz : z^10 = 1 := by linear_combination (z^5 - 1) * he
    exact (by norm_num : ¬ 30 ∣ 10) ((h.pow_eq_one_iff_dvd 10).mp hz)
  have h3 : z^3 + 1 ≠ 0 := by
    intro he
    have hz : z^6 = 1 := by linear_combination (z^3 - 1) * he
    exact (by norm_num : ¬ 30 ∣ 6) ((h.pow_eq_one_iff_dvd 6).mp hz)
  have hh : (z^5 + 1) * (z^3 + 1) * phi30 z = 0 := by
    unfold phi30
    linear_combination (z + 1) * h15
  exact (mul_eq_zero.mp hh).resolve_left (mul_ne_zero h5 h3)

theorem primitivePhase_phi : phi30 primitivePhase = 0 :=
  phi30_of_primitive primitivePhase_spec

-- The exact companion action in the original integral cyclic coordinates.
def step (x : V) : V :=
  ![-x 7, x 0 - x 7, x 1, x 2 + x 7, x 3 + x 7,
    x 4 + x 7, x 5, x 6 - x 7]

def eval (z : ℂ) (x : V) : ℂ :=
  ∑ i : Fin 8, x i * z ^ i.val

theorem eval_step (z : ℂ) (h : phi30 z = 0) (x : V) :
    eval z (step x) = z * eval z x := by
  simp [eval, step, Fin.sum_univ_succ]
  unfold phi30 at h
  linear_combination -(x 7) * h

def stepN : ℕ → V → V
  | 0, x => x
  | n+1, x => step (stepN n x)

theorem eval_stepN (z : ℂ) (h : phi30 z = 0) (n : ℕ) (x : V) :
    eval z (stepN n x) = z^n * eval z x := by
  induction n with
  | zero => simp [stepN]
  | succ n ih =>
    rw [stepN, eval_step z h, ih, pow_succ]
    ring

def golden (x : V) : V := x + stepN 6 x + stepN 24 x

theorem eval_golden (z : ℂ) (h : phi30 z = 0) (x : V) :
    eval z (golden x) = (1 + z^6 + z^24) * eval z x := by
  unfold golden
  have addEval (u v : V) : eval z (u+v) = eval z u + eval z v := by
    simp [eval, add_mul, Finset.sum_add_distrib]
  rw [addEval, addEval, eval_stepN z h, eval_stepN z h]
  ring

def modePhase (m : Fin 8) : ℂ := primitivePhase ^ exponent m

theorem modePrimitive (m : Fin 8) : IsPrimitiveRoot (modePhase m) 30 := by
  apply (primitivePhase_spec.pow_iff_coprime (by norm_num : 0 < 30) (exponent m)).mpr
  fin_cases m <;> decide

theorem mode_step (m : Fin 8) (x : V) :
    eval (modePhase m) (step x) = modePhase m * eval (modePhase m) x :=
  eval_step _ (phi30_of_primitive (modePrimitive m)) x

-- Exact primitive-mode evaluation and metric moments. Exponents are
-- reduced modulo 30, no numerical Fourier coefficients.
def powerMode (z : ℂ) (m i : Fin 8) : ℂ := z ^ ((exponent m * i.val) % 30)
def inverseMode (z : ℂ) (m i : Fin 8) : ℂ :=
  z ^ ((30 - (exponent m * i.val) % 30) % 30)
def weight (z : ℂ) (m : Fin 8) : ℂ :=
  ∑ k : Fin 8, (weightCoeff k : ℂ) * powerMode z m k

def modeRead (z : ℂ) (x : V) (m : Fin 8) : ℂ :=
  ∑ i : Fin 8, x i * powerMode z m i

theorem power_reduce (z : ℂ) (h : z^30 = 1) (n : ℕ) :
    z^n = z^(n%30) := by
  conv_lhs => rw [← Nat.mod_add_div n 30, pow_add, pow_mul, h, one_pow, mul_one]

theorem modeRead_actual (x : V) (m : Fin 8) :
    modeRead primitivePhase x m = eval (modePhase m) x := by
  unfold modeRead eval modePhase powerMode
  apply Finset.sum_congr rfl
  intro i hi
  rw [← pow_mul]
  exact congrArg (fun w : ℂ => x i * w)
    (power_reduce primitivePhase primitivePhase_spec.pow_eq_one (exponent m * i.val)).symm

def momentEntry (z : ℂ) (i j : Fin 8) : ℂ :=
  ∑ m : Fin 8, weight z m * powerMode z m i * inverseMode z m j

private theorem moment0_0 (z : ℂ) (h : phi30 z = 0) :
    momentEntry z 0 0 = 15 * (gram 0 0 : ℂ) := by
  simp [momentEntry, weight, weightCoeff, powerMode, inverseMode, exponent,
    gram, Fin.sum_univ_succ]
  unfold phi30 at h
  linear_combination ((-6 : ℂ) * z ^ 0 + (1 : ℂ) * z ^ 1 + (-2 : ℂ) * z ^ 2 + (-2 : ℂ) * z ^ 3 + (-4 : ℂ) * z ^ 4 + (1 : ℂ) * z ^ 5 + (-7 : ℂ) * z ^ 7 + (6 : ℂ) * z ^ 8 + (-6 : ℂ) * z ^ 9 + (4 : ℂ) * z ^ 10 + (-4 : ℂ) * z ^ 11 + (4 : ℂ) * z ^ 12 + (-6 : ℂ) * z ^ 13 + (6 : ℂ) * z ^ 14 + (-1 : ℂ) * z ^ 15 + (-6 : ℂ) * z ^ 16 + (7 : ℂ) * z ^ 17 + (-4 : ℂ) * z ^ 18 + (-2 : ℂ) * z ^ 19 + (4 : ℂ) * z ^ 20 + (-5 : ℂ) * z ^ 21) * h

private theorem moment0_1 (z : ℂ) (h : phi30 z = 0) :
    momentEntry z 0 1 = 15 * (gram 0 1 : ℂ) := by
  simp [momentEntry, weight, weightCoeff, powerMode, inverseMode, exponent,
    gram, Fin.sum_univ_succ]
  unfold phi30 at h
  linear_combination ((15 : ℂ) * z ^ 0 + (-12 : ℂ) * z ^ 1 + (12 : ℂ) * z ^ 2 + (3 : ℂ) * z ^ 3 + (15 : ℂ) * z ^ 5 + (-12 : ℂ) * z ^ 6 + (15 : ℂ) * z ^ 7 + (2 : ℂ) * z ^ 9 + (1 : ℂ) * z ^ 10 + (2 : ℂ) * z ^ 11 + (3 : ℂ) * z ^ 13 + (-1 : ℂ) * z ^ 14 + (-11 : ℂ) * z ^ 15 + (16 : ℂ) * z ^ 16 + (-14 : ℂ) * z ^ 17 + (-2 : ℂ) * z ^ 18 + (7 : ℂ) * z ^ 19 + (-19 : ℂ) * z ^ 20 + (16 : ℂ) * z ^ 21 + (-11 : ℂ) * z ^ 22 + (-5 : ℂ) * z ^ 23 + (3 : ℂ) * z ^ 24 + (7 : ℂ) * z ^ 25 + (-10 : ℂ) * z ^ 26 + (7 : ℂ) * z ^ 27 + (3 : ℂ) * z ^ 28 + (-5 : ℂ) * z ^ 29 + (1 : ℂ) * z ^ 30 + (1 : ℂ) * z ^ 31 + (-4 : ℂ) * z ^ 32 + (4 : ℂ) * z ^ 33 + (-2 : ℂ) * z ^ 34 + (-2 : ℂ) * z ^ 35 + (1 : ℂ) * z ^ 36 + (1 : ℂ) * z ^ 37 + (-1 : ℂ) * z ^ 38 + (-1 : ℂ) * z ^ 41 + (1 : ℂ) * z ^ 42 + (-1 : ℂ) * z ^ 43) * h

private theorem moment0_2 (z : ℂ) (h : phi30 z = 0) :
    momentEntry z 0 2 = 15 * (gram 0 2 : ℂ) := by
  simp [momentEntry, weight, weightCoeff, powerMode, inverseMode, exponent,
    gram, Fin.sum_univ_succ]
  unfold phi30 at h
  linear_combination ((3 : ℂ) * z ^ 2 + (-3 : ℂ) * z ^ 3 + (6 : ℂ) * z ^ 4 + (-5 : ℂ) * z ^ 5 + (5 : ℂ) * z ^ 6 + (1 : ℂ) * z ^ 7 + (4 : ℂ) * z ^ 9 + (-3 : ℂ) * z ^ 10 + (7 : ℂ) * z ^ 11 + (-3 : ℂ) * z ^ 12 + (5 : ℂ) * z ^ 13 + (2 : ℂ) * z ^ 14 + (-2 : ℂ) * z ^ 15 + (9 : ℂ) * z ^ 16 + (-9 : ℂ) * z ^ 17 + (10 : ℂ) * z ^ 18 + (-8 : ℂ) * z ^ 19 + (4 : ℂ) * z ^ 20 + (-3 : ℂ) * z ^ 22 + (-4 : ℂ) * z ^ 24 + (-2 : ℂ) * z ^ 25 + (1 : ℂ) * z ^ 26 + (-2 : ℂ) * z ^ 27 + (-4 : ℂ) * z ^ 28 + (-3 : ℂ) * z ^ 31 + (4 : ℂ) * z ^ 32 + (-5 : ℂ) * z ^ 33 + (4 : ℂ) * z ^ 34 + (-3 : ℂ) * z ^ 35 + (3 : ℂ) * z ^ 36 + (-2 : ℂ) * z ^ 37 + (2 : ℂ) * z ^ 38 + (2 : ℂ) * z ^ 39 + (-3 : ℂ) * z ^ 40 + (4 : ℂ) * z ^ 41 + (-3 : ℂ) * z ^ 42 + (1 : ℂ) * z ^ 43 + (-2 : ℂ) * z ^ 45 + (2 : ℂ) * z ^ 46 + (-2 : ℂ) * z ^ 47) * h

private theorem moment0_3 (z : ℂ) (h : phi30 z = 0) :
    momentEntry z 0 3 = 15 * (gram 0 3 : ℂ) := by
  simp [momentEntry, weight, weightCoeff, powerMode, inverseMode, exponent,
    gram, Fin.sum_univ_succ]
  unfold phi30 at h
  linear_combination ((-15 : ℂ) * z ^ 0 + (15 : ℂ) * z ^ 1 + (-15 : ℂ) * z ^ 2 + (6 : ℂ) * z ^ 3 + (-6 : ℂ) * z ^ 4 + (-9 : ℂ) * z ^ 5 + (15 : ℂ) * z ^ 6 + (-15 : ℂ) * z ^ 7 + (7 : ℂ) * z ^ 8 + (-1 : ℂ) * z ^ 9 + (1 : ℂ) * z ^ 10 + (6 : ℂ) * z ^ 11 + (1 : ℂ) * z ^ 13 + (6 : ℂ) * z ^ 14 + (9 : ℂ) * z ^ 15 + (-13 : ℂ) * z ^ 16 + (19 : ℂ) * z ^ 17 + (-10 : ℂ) * z ^ 18 + (5 : ℂ) * z ^ 19 + (9 : ℂ) * z ^ 20 + (-10 : ℂ) * z ^ 21 + (4 : ℂ) * z ^ 22 + (3 : ℂ) * z ^ 23 + (-5 : ℂ) * z ^ 24 + (-1 : ℂ) * z ^ 25 + (-1 : ℂ) * z ^ 26 + (-1 : ℂ) * z ^ 27 + (-5 : ℂ) * z ^ 28 + (3 : ℂ) * z ^ 29 + (-5 : ℂ) * z ^ 30 + (-1 : ℂ) * z ^ 31 + (-1 : ℂ) * z ^ 33 + (-4 : ℂ) * z ^ 34 + (4 : ℂ) * z ^ 35 + (-4 : ℂ) * z ^ 36 + (1 : ℂ) * z ^ 39 + (1 : ℂ) * z ^ 42 + (-1 : ℂ) * z ^ 43 + (1 : ℂ) * z ^ 44) * h

private theorem moment0_4 (z : ℂ) (h : phi30 z = 0) :
    momentEntry z 0 4 = 15 * (gram 0 4 : ℂ) := by
  simp [momentEntry, weight, weightCoeff, powerMode, inverseMode, exponent,
    gram, Fin.sum_univ_succ]
  unfold phi30 at h
  linear_combination ((15 : ℂ) * z ^ 0 + (-15 : ℂ) * z ^ 1 + (18 : ℂ) * z ^ 2 + (-3 : ℂ) * z ^ 3 + (6 : ℂ) * z ^ 4 + (12 : ℂ) * z ^ 5 + (-12 : ℂ) * z ^ 6 + (19 : ℂ) * z ^ 7 + (-1 : ℂ) * z ^ 8 + (-1 : ℂ) * z ^ 9 + (5 : ℂ) * z ^ 10 + (-2 : ℂ) * z ^ 11 + (1 : ℂ) * z ^ 12 + (3 : ℂ) * z ^ 13 + (-3 : ℂ) * z ^ 14 + (-11 : ℂ) * z ^ 15 + (18 : ℂ) * z ^ 16 + (-20 : ℂ) * z ^ 17 + (6 : ℂ) * z ^ 18 + (1 : ℂ) * z ^ 19 + (-18 : ℂ) * z ^ 20 + (17 : ℂ) * z ^ 21 + (-11 : ℂ) * z ^ 22 + (-6 : ℂ) * z ^ 23 + (8 : ℂ) * z ^ 24 + (-6 : ℂ) * z ^ 25 + (4 : ℂ) * z ^ 26 + (-6 : ℂ) * z ^ 27 + (8 : ℂ) * z ^ 28 + (-6 : ℂ) * z ^ 29 + (7 : ℂ) * z ^ 30 + (-1 : ℂ) * z ^ 31 + (-3 : ℂ) * z ^ 32 + (4 : ℂ) * z ^ 33 + (1 : ℂ) * z ^ 35 + (-3 : ℂ) * z ^ 36 + (4 : ℂ) * z ^ 37 + (-3 : ℂ) * z ^ 38 + (1 : ℂ) * z ^ 40 + (-5 : ℂ) * z ^ 41 + (5 : ℂ) * z ^ 42 + (-4 : ℂ) * z ^ 43 + (-1 : ℂ) * z ^ 44 + (1 : ℂ) * z ^ 45) * h

private theorem moment0_5 (z : ℂ) (h : phi30 z = 0) :
    momentEntry z 0 5 = 15 * (gram 0 5 : ℂ) := by
  simp [momentEntry, weight, weightCoeff, powerMode, inverseMode, exponent,
    gram, Fin.sum_univ_succ]
  unfold phi30 at h
  linear_combination ((-15 : ℂ) * z ^ 0 + (15 : ℂ) * z ^ 1 + (-15 : ℂ) * z ^ 2 + (-3 : ℂ) * z ^ 5 + (3 : ℂ) * z ^ 6 + (-4 : ℂ) * z ^ 7 + (2 : ℂ) * z ^ 8 + (-2 : ℂ) * z ^ 9 + (13 : ℂ) * z ^ 10 + (-10 : ℂ) * z ^ 11 + (9 : ℂ) * z ^ 12 + (3 : ℂ) * z ^ 13 + (14 : ℂ) * z ^ 15 + (-17 : ℂ) * z ^ 16 + (20 : ℂ) * z ^ 17 + (-6 : ℂ) * z ^ 18 + (3 : ℂ) * z ^ 19 + (2 : ℂ) * z ^ 20 + (-8 : ℂ) * z ^ 21 + (6 : ℂ) * z ^ 22 + (-2 : ℂ) * z ^ 23 + (-4 : ℂ) * z ^ 24 + (2 : ℂ) * z ^ 25 + (-7 : ℂ) * z ^ 26 + (2 : ℂ) * z ^ 27 + (-4 : ℂ) * z ^ 28 + (-2 : ℂ) * z ^ 29 + (3 : ℂ) * z ^ 30 + (-5 : ℂ) * z ^ 31 + (-1 : ℂ) * z ^ 32 + (3 : ℂ) * z ^ 33 + (-6 : ℂ) * z ^ 34 + (5 : ℂ) * z ^ 35 + (-2 : ℂ) * z ^ 36 + (-1 : ℂ) * z ^ 37 + (3 : ℂ) * z ^ 39 + (-3 : ℂ) * z ^ 40 + (2 : ℂ) * z ^ 41 + (1 : ℂ) * z ^ 42 + (-2 : ℂ) * z ^ 43 + (2 : ℂ) * z ^ 44 + (-1 : ℂ) * z ^ 45) * h

private theorem moment0_6 (z : ℂ) (h : phi30 z = 0) :
    momentEntry z 0 6 = 15 * (gram 0 6 : ℂ) := by
  simp [momentEntry, weight, weightCoeff, powerMode, inverseMode, exponent,
    gram, Fin.sum_univ_succ]
  unfold phi30 at h
  linear_combination ((6 : ℂ) * z ^ 6 + (-6 : ℂ) * z ^ 7 + (6 : ℂ) * z ^ 8 + (7 : ℂ) * z ^ 11 + (-1 : ℂ) * z ^ 12 + (-1 : ℂ) * z ^ 13 + (7 : ℂ) * z ^ 14 + (-1 : ℂ) * z ^ 15 + (6 : ℂ) * z ^ 17 + (-2 : ℂ) * z ^ 18 + (7 : ℂ) * z ^ 20 + (-7 : ℂ) * z ^ 21 + (4 : ℂ) * z ^ 22 + (1 : ℂ) * z ^ 23 + (-1 : ℂ) * z ^ 24 + (-11 : ℂ) * z ^ 25 + (10 : ℂ) * z ^ 26 + (-11 : ℂ) * z ^ 27 + (-1 : ℂ) * z ^ 28 + (1 : ℂ) * z ^ 29 + (-2 : ℂ) * z ^ 30 + (-1 : ℂ) * z ^ 31 + (1 : ℂ) * z ^ 32 + (-2 : ℂ) * z ^ 34 + (-1 : ℂ) * z ^ 37 + (1 : ℂ) * z ^ 38 + (-1 : ℂ) * z ^ 39 + (-1 : ℂ) * z ^ 40 + (1 : ℂ) * z ^ 41) * h

private theorem moment0_7 (z : ℂ) (h : phi30 z = 0) :
    momentEntry z 0 7 = 15 * (gram 0 7 : ℂ) := by
  simp [momentEntry, weight, weightCoeff, powerMode, inverseMode, exponent,
    gram, Fin.sum_univ_succ]
  unfold phi30 at h
  linear_combination ((15 : ℂ) * z ^ 0 + (-12 : ℂ) * z ^ 1 + (12 : ℂ) * z ^ 2 + (3 : ℂ) * z ^ 3 + (15 : ℂ) * z ^ 5 + (-12 : ℂ) * z ^ 6 + (15 : ℂ) * z ^ 7 + (2 : ℂ) * z ^ 9 + (1 : ℂ) * z ^ 10 + (2 : ℂ) * z ^ 11 + (5 : ℂ) * z ^ 13 + (-3 : ℂ) * z ^ 14 + (-9 : ℂ) * z ^ 15 + (16 : ℂ) * z ^ 16 + (-14 : ℂ) * z ^ 17 + (-2 : ℂ) * z ^ 18 + (9 : ℂ) * z ^ 19 + (-21 : ℂ) * z ^ 20 + (18 : ℂ) * z ^ 21 + (-11 : ℂ) * z ^ 22 + (-5 : ℂ) * z ^ 23 + (3 : ℂ) * z ^ 24 + (-1 : ℂ) * z ^ 25 + (-2 : ℂ) * z ^ 26 + (-1 : ℂ) * z ^ 27 + (3 : ℂ) * z ^ 28 + (-5 : ℂ) * z ^ 29 + (1 : ℂ) * z ^ 30 + (3 : ℂ) * z ^ 31 + (-6 : ℂ) * z ^ 32 + (6 : ℂ) * z ^ 33 + (-2 : ℂ) * z ^ 34 + (-2 : ℂ) * z ^ 35 + (1 : ℂ) * z ^ 36 + (3 : ℂ) * z ^ 37 + (-3 : ℂ) * z ^ 38 + (2 : ℂ) * z ^ 39 + (-1 : ℂ) * z ^ 41 + (1 : ℂ) * z ^ 42 + (-1 : ℂ) * z ^ 43) * h

private theorem moment1_0 (z : ℂ) (h : phi30 z = 0) :
    momentEntry z 1 0 = 15 * (gram 1 0 : ℂ) := by
  simp [momentEntry, weight, weightCoeff, powerMode, inverseMode, exponent,
    gram, Fin.sum_univ_succ]
  unfold phi30 at h
  linear_combination ((15 : ℂ) * z ^ 0 + (-12 : ℂ) * z ^ 1 + (9 : ℂ) * z ^ 2 + (6 : ℂ) * z ^ 3 + (-2 : ℂ) * z ^ 4 + (13 : ℂ) * z ^ 5 + (-9 : ℂ) * z ^ 6 + (12 : ℂ) * z ^ 7 + (5 : ℂ) * z ^ 9 + (-4 : ℂ) * z ^ 10 + (6 : ℂ) * z ^ 11 + (1 : ℂ) * z ^ 12 + (-1 : ℂ) * z ^ 13 + (1 : ℂ) * z ^ 14 + (-10 : ℂ) * z ^ 15 + (11 : ℂ) * z ^ 16 + (-6 : ℂ) * z ^ 17 + (-5 : ℂ) * z ^ 18 + (5 : ℂ) * z ^ 19 + (-10 : ℂ) * z ^ 20 + (10 : ℂ) * z ^ 21 + (-9 : ℂ) * z ^ 22 + (1 : ℂ) * z ^ 23 + (-1 : ℂ) * z ^ 25 + (-2 : ℂ) * z ^ 26 + (-1 : ℂ) * z ^ 27 + (1 : ℂ) * z ^ 29 + (3 : ℂ) * z ^ 30 + (-5 : ℂ) * z ^ 31 + (5 : ℂ) * z ^ 32 + (2 : ℂ) * z ^ 33 + (-5 : ℂ) * z ^ 34 + (6 : ℂ) * z ^ 35 + (-4 : ℂ) * z ^ 36 + (2 : ℂ) * z ^ 37 + (1 : ℂ) * z ^ 38 + (-4 : ℂ) * z ^ 39 + (1 : ℂ) * z ^ 40 + (3 : ℂ) * z ^ 41 + (-4 : ℂ) * z ^ 42 + (2 : ℂ) * z ^ 43 + (-3 : ℂ) * z ^ 45 + (3 : ℂ) * z ^ 46 + (-2 : ℂ) * z ^ 47 + (-2 : ℂ) * z ^ 48 + (3 : ℂ) * z ^ 49 + (-3 : ℂ) * z ^ 50) * h

private theorem moment1_1 (z : ℂ) (h : phi30 z = 0) :
    momentEntry z 1 1 = 15 * (gram 1 1 : ℂ) := by
  simp [momentEntry, weight, weightCoeff, powerMode, inverseMode, exponent,
    gram, Fin.sum_univ_succ]
  unfold phi30 at h
  linear_combination ((-30 : ℂ) * z ^ 0 + (30 : ℂ) * z ^ 1 + (-30 : ℂ) * z ^ 2 + (-30 : ℂ) * z ^ 5 + (30 : ℂ) * z ^ 6 + (-30 : ℂ) * z ^ 7 + (30 : ℂ) * z ^ 15 + (-30 : ℂ) * z ^ 16 + (30 : ℂ) * z ^ 17 + (30 : ℂ) * z ^ 20 + (-30 : ℂ) * z ^ 21 + (30 : ℂ) * z ^ 22 + (-6 : ℂ) * z ^ 30 + (1 : ℂ) * z ^ 31 + (-2 : ℂ) * z ^ 32 + (-2 : ℂ) * z ^ 33 + (-4 : ℂ) * z ^ 34 + (1 : ℂ) * z ^ 35 + (-7 : ℂ) * z ^ 37 + (6 : ℂ) * z ^ 38 + (-6 : ℂ) * z ^ 39 + (4 : ℂ) * z ^ 40 + (-4 : ℂ) * z ^ 41 + (4 : ℂ) * z ^ 42 + (-6 : ℂ) * z ^ 43 + (6 : ℂ) * z ^ 44 + (-1 : ℂ) * z ^ 45 + (-6 : ℂ) * z ^ 46 + (7 : ℂ) * z ^ 47 + (-4 : ℂ) * z ^ 48 + (-2 : ℂ) * z ^ 49 + (4 : ℂ) * z ^ 50 + (-5 : ℂ) * z ^ 51) * h

private theorem moment1_2 (z : ℂ) (h : phi30 z = 0) :
    momentEntry z 1 2 = 15 * (gram 1 2 : ℂ) := by
  simp [momentEntry, weight, weightCoeff, powerMode, inverseMode, exponent,
    gram, Fin.sum_univ_succ]
  unfold phi30 at h
  linear_combination ((15 : ℂ) * z ^ 0 + (-15 : ℂ) * z ^ 1 + (15 : ℂ) * z ^ 2 + (15 : ℂ) * z ^ 5 + (-15 : ℂ) * z ^ 6 + (15 : ℂ) * z ^ 7 + (-15 : ℂ) * z ^ 15 + (15 : ℂ) * z ^ 16 + (-12 : ℂ) * z ^ 17 + (-5 : ℂ) * z ^ 18 + (8 : ℂ) * z ^ 19 + (-20 : ℂ) * z ^ 20 + (18 : ℂ) * z ^ 21 + (-10 : ℂ) * z ^ 22 + (-4 : ℂ) * z ^ 23 + (7 : ℂ) * z ^ 24 + (2 : ℂ) * z ^ 26 + (3 : ℂ) * z ^ 27 + (3 : ℂ) * z ^ 28 + (1 : ℂ) * z ^ 29 + (6 : ℂ) * z ^ 30 + (2 : ℂ) * z ^ 31 + (-1 : ℂ) * z ^ 32 + (7 : ℂ) * z ^ 33 + (-2 : ℂ) * z ^ 34 + (9 : ℂ) * z ^ 35 + (-9 : ℂ) * z ^ 36 + (9 : ℂ) * z ^ 37 + (-3 : ℂ) * z ^ 38 + (-2 : ℂ) * z ^ 39 + (5 : ℂ) * z ^ 40 + (-10 : ℂ) * z ^ 41 + (5 : ℂ) * z ^ 42 + (-2 : ℂ) * z ^ 43 + (-3 : ℂ) * z ^ 44 + (-3 : ℂ) * z ^ 45 + (3 : ℂ) * z ^ 46 + (-6 : ℂ) * z ^ 47 + (1 : ℂ) * z ^ 48 + (1 : ℂ) * z ^ 49 + (-10 : ℂ) * z ^ 50 + (11 : ℂ) * z ^ 51 + (-9 : ℂ) * z ^ 52 + (1 : ℂ) * z ^ 53 + (3 : ℂ) * z ^ 55 + (-1 : ℂ) * z ^ 56 + (4 : ℂ) * z ^ 58 + (-4 : ℂ) * z ^ 59 + (2 : ℂ) * z ^ 60 + (-2 : ℂ) * z ^ 62 + (2 : ℂ) * z ^ 63 + (-2 : ℂ) * z ^ 64) * h

private theorem moment1_3 (z : ℂ) (h : phi30 z = 0) :
    momentEntry z 1 3 = 15 * (gram 1 3 : ℂ) := by
  simp [momentEntry, weight, weightCoeff, powerMode, inverseMode, exponent,
    gram, Fin.sum_univ_succ]
  unfold phi30 at h
  linear_combination ((3 : ℂ) * z ^ 16 + (-3 : ℂ) * z ^ 17 + (3 : ℂ) * z ^ 18 + (4 : ℂ) * z ^ 21 + (-1 : ℂ) * z ^ 22 + (-2 : ℂ) * z ^ 23 + (6 : ℂ) * z ^ 24 + (-3 : ℂ) * z ^ 25 + (4 : ℂ) * z ^ 26 + (2 : ℂ) * z ^ 28 + (-1 : ℂ) * z ^ 29 + (5 : ℂ) * z ^ 30 + (-2 : ℂ) * z ^ 31 + (2 : ℂ) * z ^ 32 + (4 : ℂ) * z ^ 33 + (-2 : ℂ) * z ^ 34 + (-3 : ℂ) * z ^ 35 + (6 : ℂ) * z ^ 36 + (-5 : ℂ) * z ^ 37 + (5 : ℂ) * z ^ 38 + (-3 : ℂ) * z ^ 39 + (-5 : ℂ) * z ^ 40 + (7 : ℂ) * z ^ 41 + (-5 : ℂ) * z ^ 42 + (-3 : ℂ) * z ^ 43 + (5 : ℂ) * z ^ 44 + (-8 : ℂ) * z ^ 45 + (6 : ℂ) * z ^ 46 + (-3 : ℂ) * z ^ 47 + (-5 : ℂ) * z ^ 48 + (4 : ℂ) * z ^ 49 + (-1 : ℂ) * z ^ 50 + (-2 : ℂ) * z ^ 51 + (2 : ℂ) * z ^ 52 + (-1 : ℂ) * z ^ 53 + (-1 : ℂ) * z ^ 54 + (1 : ℂ) * z ^ 56 + (-3 : ℂ) * z ^ 57 + (3 : ℂ) * z ^ 58 + (-2 : ℂ) * z ^ 59 + (-1 : ℂ) * z ^ 60 + (1 : ℂ) * z ^ 61) * h

private theorem moment1_4 (z : ℂ) (h : phi30 z = 0) :
    momentEntry z 1 4 = 15 * (gram 1 4 : ℂ) := by
  simp [momentEntry, weight, weightCoeff, powerMode, inverseMode, exponent,
    gram, Fin.sum_univ_succ]
  unfold phi30 at h
  linear_combination ((-15 : ℂ) * z ^ 0 + (15 : ℂ) * z ^ 1 + (-15 : ℂ) * z ^ 2 + (-15 : ℂ) * z ^ 5 + (15 : ℂ) * z ^ 6 + (-15 : ℂ) * z ^ 7 + (3 : ℂ) * z ^ 9 + (-3 : ℂ) * z ^ 10 + (3 : ℂ) * z ^ 11 + (4 : ℂ) * z ^ 14 + (11 : ℂ) * z ^ 15 + (-14 : ℂ) * z ^ 16 + (18 : ℂ) * z ^ 17 + (-3 : ℂ) * z ^ 18 + (1 : ℂ) * z ^ 19 + (14 : ℂ) * z ^ 20 + (-12 : ℂ) * z ^ 21 + (11 : ℂ) * z ^ 22 + (4 : ℂ) * z ^ 23 + (-5 : ℂ) * z ^ 24 + (3 : ℂ) * z ^ 25 + (3 : ℂ) * z ^ 26 + (-2 : ℂ) * z ^ 27 + (-3 : ℂ) * z ^ 28 + (5 : ℂ) * z ^ 29 + (-12 : ℂ) * z ^ 30 + (10 : ℂ) * z ^ 31 + (-7 : ℂ) * z ^ 32 + (1 : ℂ) * z ^ 33 + (-4 : ℂ) * z ^ 34 + (2 : ℂ) * z ^ 36 + (-6 : ℂ) * z ^ 37 + (3 : ℂ) * z ^ 38 + (-3 : ℂ) * z ^ 39 + (5 : ℂ) * z ^ 40 + (-4 : ℂ) * z ^ 41 + (2 : ℂ) * z ^ 42 + (6 : ℂ) * z ^ 45 + (-10 : ℂ) * z ^ 46 + (9 : ℂ) * z ^ 47 + (-4 : ℂ) * z ^ 48 + (1 : ℂ) * z ^ 49 + (2 : ℂ) * z ^ 50 + (-2 : ℂ) * z ^ 51 + (2 : ℂ) * z ^ 53 + (-5 : ℂ) * z ^ 55 + (3 : ℂ) * z ^ 56 + (-2 : ℂ) * z ^ 58 + (1 : ℂ) * z ^ 59 + (-1 : ℂ) * z ^ 60 + (-1 : ℂ) * z ^ 62 + (1 : ℂ) * z ^ 63 + (-3 : ℂ) * z ^ 64 + (3 : ℂ) * z ^ 65 + (-2 : ℂ) * z ^ 66 + (-1 : ℂ) * z ^ 67 + (1 : ℂ) * z ^ 68) * h

private theorem moment1_5 (z : ℂ) (h : phi30 z = 0) :
    momentEntry z 1 5 = 15 * (gram 1 5 : ℂ) := by
  simp [momentEntry, weight, weightCoeff, powerMode, inverseMode, exponent,
    gram, Fin.sum_univ_succ]
  unfold phi30 at h
  linear_combination ((15 : ℂ) * z ^ 0 + (-15 : ℂ) * z ^ 1 + (15 : ℂ) * z ^ 2 + (15 : ℂ) * z ^ 5 + (-15 : ℂ) * z ^ 6 + (15 : ℂ) * z ^ 7 + (-15 : ℂ) * z ^ 15 + (18 : ℂ) * z ^ 16 + (-18 : ℂ) * z ^ 17 + (3 : ℂ) * z ^ 18 + (1 : ℂ) * z ^ 19 + (-16 : ℂ) * z ^ 20 + (19 : ℂ) * z ^ 21 + (-13 : ℂ) * z ^ 22 + (-2 : ℂ) * z ^ 23 + (6 : ℂ) * z ^ 24 + (-1 : ℂ) * z ^ 25 + (4 : ℂ) * z ^ 26 + (-4 : ℂ) * z ^ 27 + (7 : ℂ) * z ^ 28 + (-3 : ℂ) * z ^ 29 + (13 : ℂ) * z ^ 30 + (-9 : ℂ) * z ^ 31 + (9 : ℂ) * z ^ 32 + (1 : ℂ) * z ^ 33 + (5 : ℂ) * z ^ 34 + (5 : ℂ) * z ^ 35 + (-8 : ℂ) * z ^ 36 + (15 : ℂ) * z ^ 37 + (-5 : ℂ) * z ^ 38 + (-3 : ℂ) * z ^ 39 + (5 : ℂ) * z ^ 40 + (-8 : ℂ) * z ^ 41 + (5 : ℂ) * z ^ 42 + (-3 : ℂ) * z ^ 43 + (-5 : ℂ) * z ^ 44 + (-3 : ℂ) * z ^ 45 + (7 : ℂ) * z ^ 46 + (-10 : ℂ) * z ^ 47 + (2 : ℂ) * z ^ 48 + (1 : ℂ) * z ^ 49 + (-9 : ℂ) * z ^ 50 + (6 : ℂ) * z ^ 51 + (-5 : ℂ) * z ^ 52 + (-3 : ℂ) * z ^ 53 + (4 : ℂ) * z ^ 54 + (-4 : ℂ) * z ^ 55 + (1 : ℂ) * z ^ 56 + (-1 : ℂ) * z ^ 57 + (3 : ℂ) * z ^ 58 + (-2 : ℂ) * z ^ 59 + (2 : ℂ) * z ^ 60 + (1 : ℂ) * z ^ 61 + (-1 : ℂ) * z ^ 62 + (1 : ℂ) * z ^ 63) * h

private theorem moment1_6 (z : ℂ) (h : phi30 z = 0) :
    momentEntry z 1 6 = 15 * (gram 1 6 : ℂ) := by
  simp [momentEntry, weight, weightCoeff, powerMode, inverseMode, exponent,
    gram, Fin.sum_univ_succ]
  unfold phi30 at h
  linear_combination ((-15 : ℂ) * z ^ 0 + (15 : ℂ) * z ^ 1 + (-15 : ℂ) * z ^ 2 + (-15 : ℂ) * z ^ 5 + (15 : ℂ) * z ^ 6 + (-15 : ℂ) * z ^ 7 + (15 : ℂ) * z ^ 15 + (-15 : ℂ) * z ^ 16 + (15 : ℂ) * z ^ 17 + (15 : ℂ) * z ^ 20 + (-15 : ℂ) * z ^ 21 + (15 : ℂ) * z ^ 22 + (12 : ℂ) * z ^ 25 + (-17 : ℂ) * z ^ 26 + (17 : ℂ) * z ^ 27 + (-4 : ℂ) * z ^ 28 + (-2 : ℂ) * z ^ 29 + (3 : ℂ) * z ^ 30 + (-5 : ℂ) * z ^ 31 + (-1 : ℂ) * z ^ 32 + (3 : ℂ) * z ^ 33 + (-6 : ℂ) * z ^ 34 + (2 : ℂ) * z ^ 35 + (1 : ℂ) * z ^ 36 + (-5 : ℂ) * z ^ 37 + (2 : ℂ) * z ^ 38 + (1 : ℂ) * z ^ 39 + (-5 : ℂ) * z ^ 40 + (7 : ℂ) * z ^ 41 + (-5 : ℂ) * z ^ 42 + (1 : ℂ) * z ^ 43 + (2 : ℂ) * z ^ 44 + (-2 : ℂ) * z ^ 45 + (-2 : ℂ) * z ^ 46 + (5 : ℂ) * z ^ 47 + (-6 : ℂ) * z ^ 48 + (3 : ℂ) * z ^ 49 + (2 : ℂ) * z ^ 50 + (-8 : ℂ) * z ^ 51 + (6 : ℂ) * z ^ 52 + (-2 : ℂ) * z ^ 53 + (-4 : ℂ) * z ^ 54 + (5 : ℂ) * z ^ 55 + (-5 : ℂ) * z ^ 56) * h

private theorem moment1_7 (z : ℂ) (h : phi30 z = 0) :
    momentEntry z 1 7 = 15 * (gram 1 7 : ℂ) := by
  simp [momentEntry, weight, weightCoeff, powerMode, inverseMode, exponent,
    gram, Fin.sum_univ_succ]
  unfold phi30 at h
  linear_combination ((6 : ℂ) * z ^ 18 + (-6 : ℂ) * z ^ 19 + (6 : ℂ) * z ^ 20 + (7 : ℂ) * z ^ 23 + (-1 : ℂ) * z ^ 24 + (-5 : ℂ) * z ^ 25 + (11 : ℂ) * z ^ 26 + (-3 : ℂ) * z ^ 27 + (-3 : ℂ) * z ^ 28 + (9 : ℂ) * z ^ 29 + (-5 : ℂ) * z ^ 30 + (2 : ℂ) * z ^ 31 + (7 : ℂ) * z ^ 32 + (-12 : ℂ) * z ^ 33 + (10 : ℂ) * z ^ 34 + (-6 : ℂ) * z ^ 35 + (3 : ℂ) * z ^ 36 + (-4 : ℂ) * z ^ 37 + (-2 : ℂ) * z ^ 38 + (2 : ℂ) * z ^ 39 + (-4 : ℂ) * z ^ 40 + (2 : ℂ) * z ^ 41 + (-4 : ℂ) * z ^ 42 + (2 : ℂ) * z ^ 43 + (-2 : ℂ) * z ^ 44 + (2 : ℂ) * z ^ 45 + (-3 : ℂ) * z ^ 46 + (4 : ℂ) * z ^ 48 + (-6 : ℂ) * z ^ 49 + (7 : ℂ) * z ^ 50 + (-4 : ℂ) * z ^ 51 + (1 : ℂ) * z ^ 52 + (3 : ℂ) * z ^ 53 + (-3 : ℂ) * z ^ 54 + (-3 : ℂ) * z ^ 55 + (5 : ℂ) * z ^ 56 + (-5 : ℂ) * z ^ 57 + (-1 : ℂ) * z ^ 58 + (1 : ℂ) * z ^ 59) * h

private theorem moment2_0 (z : ℂ) (h : phi30 z = 0) :
    momentEntry z 2 0 = 15 * (gram 2 0 : ℂ) := by
  simp [momentEntry, weight, weightCoeff, powerMode, inverseMode, exponent,
    gram, Fin.sum_univ_succ]
  unfold phi30 at h
  linear_combination ((3 : ℂ) * z ^ 2 + (-6 : ℂ) * z ^ 3 + (9 : ℂ) * z ^ 4 + (-5 : ℂ) * z ^ 5 + (1 : ℂ) * z ^ 6 + (6 : ℂ) * z ^ 7 + (-3 : ℂ) * z ^ 8 + (3 : ℂ) * z ^ 9 + (2 : ℂ) * z ^ 10 + (-1 : ℂ) * z ^ 11 + (2 : ℂ) * z ^ 12 + (5 : ℂ) * z ^ 13 + (-5 : ℂ) * z ^ 14 + (5 : ℂ) * z ^ 15 + (6 : ℂ) * z ^ 16 + (-9 : ℂ) * z ^ 17 + (12 : ℂ) * z ^ 18 + (-6 : ℂ) * z ^ 19 + (1 : ℂ) * z ^ 20 + (-4 : ℂ) * z ^ 23 + (1 : ℂ) * z ^ 24 + (-5 : ℂ) * z ^ 26 + (1 : ℂ) * z ^ 28 + (-4 : ℂ) * z ^ 29 + (3 : ℂ) * z ^ 30 + (-3 : ℂ) * z ^ 31 + (1 : ℂ) * z ^ 32 + (-3 : ℂ) * z ^ 33 + (6 : ℂ) * z ^ 34 + (-3 : ℂ) * z ^ 35 + (5 : ℂ) * z ^ 37 + (-5 : ℂ) * z ^ 38 + (2 : ℂ) * z ^ 39 + (2 : ℂ) * z ^ 40 + (-4 : ℂ) * z ^ 41 + (2 : ℂ) * z ^ 42 + (-3 : ℂ) * z ^ 44 + (3 : ℂ) * z ^ 45 + (-2 : ℂ) * z ^ 46 + (-2 : ℂ) * z ^ 47 + (3 : ℂ) * z ^ 48 + (-3 : ℂ) * z ^ 49) * h

private theorem moment2_1 (z : ℂ) (h : phi30 z = 0) :
    momentEntry z 2 1 = 15 * (gram 2 1 : ℂ) := by
  simp [momentEntry, weight, weightCoeff, powerMode, inverseMode, exponent,
    gram, Fin.sum_univ_succ]
  unfold phi30 at h
  linear_combination ((15 : ℂ) * z ^ 0 + (-15 : ℂ) * z ^ 1 + (15 : ℂ) * z ^ 2 + (15 : ℂ) * z ^ 5 + (-15 : ℂ) * z ^ 6 + (15 : ℂ) * z ^ 7 + (-15 : ℂ) * z ^ 15 + (15 : ℂ) * z ^ 16 + (-12 : ℂ) * z ^ 17 + (-3 : ℂ) * z ^ 18 + (6 : ℂ) * z ^ 19 + (-18 : ℂ) * z ^ 20 + (18 : ℂ) * z ^ 21 + (-12 : ℂ) * z ^ 22 + (4 : ℂ) * z ^ 24 + (-3 : ℂ) * z ^ 25 + (6 : ℂ) * z ^ 26 + (-2 : ℂ) * z ^ 27 + (3 : ℂ) * z ^ 28 + (3 : ℂ) * z ^ 29 + (10 : ℂ) * z ^ 30 + (-4 : ℂ) * z ^ 31 + (3 : ℂ) * z ^ 32 + (10 : ℂ) * z ^ 33 + (-9 : ℂ) * z ^ 34 + (15 : ℂ) * z ^ 35 + (-11 : ℂ) * z ^ 36 + (7 : ℂ) * z ^ 37 + (-1 : ℂ) * z ^ 38 + (-3 : ℂ) * z ^ 39 + (1 : ℂ) * z ^ 40 + (-2 : ℂ) * z ^ 41 + (1 : ℂ) * z ^ 42 + (-3 : ℂ) * z ^ 43 + (-1 : ℂ) * z ^ 44 + (-5 : ℂ) * z ^ 45 + (1 : ℂ) * z ^ 46 + (-6 : ℂ) * z ^ 48 + (4 : ℂ) * z ^ 49 + (-6 : ℂ) * z ^ 50 + (5 : ℂ) * z ^ 51 + (-5 : ℂ) * z ^ 52 + (3 : ℂ) * z ^ 53 + (-2 : ℂ) * z ^ 55 + (3 : ℂ) * z ^ 56 + (-3 : ℂ) * z ^ 57 + (1 : ℂ) * z ^ 58) * h

private theorem moment2_2 (z : ℂ) (h : phi30 z = 0) :
    momentEntry z 2 2 = 15 * (gram 2 2 : ℂ) := by
  simp [momentEntry, weight, weightCoeff, powerMode, inverseMode, exponent,
    gram, Fin.sum_univ_succ]
  unfold phi30 at h
  linear_combination ((-30 : ℂ) * z ^ 0 + (30 : ℂ) * z ^ 1 + (-30 : ℂ) * z ^ 2 + (-30 : ℂ) * z ^ 5 + (30 : ℂ) * z ^ 6 + (-30 : ℂ) * z ^ 7 + (30 : ℂ) * z ^ 15 + (-30 : ℂ) * z ^ 16 + (30 : ℂ) * z ^ 17 + (30 : ℂ) * z ^ 20 + (-30 : ℂ) * z ^ 21 + (30 : ℂ) * z ^ 22 + (-6 : ℂ) * z ^ 30 + (1 : ℂ) * z ^ 31 + (-2 : ℂ) * z ^ 32 + (-2 : ℂ) * z ^ 33 + (-4 : ℂ) * z ^ 34 + (1 : ℂ) * z ^ 35 + (-7 : ℂ) * z ^ 37 + (6 : ℂ) * z ^ 38 + (-6 : ℂ) * z ^ 39 + (4 : ℂ) * z ^ 40 + (-4 : ℂ) * z ^ 41 + (4 : ℂ) * z ^ 42 + (-6 : ℂ) * z ^ 43 + (6 : ℂ) * z ^ 44 + (-1 : ℂ) * z ^ 45 + (-6 : ℂ) * z ^ 46 + (7 : ℂ) * z ^ 47 + (-4 : ℂ) * z ^ 48 + (-2 : ℂ) * z ^ 49 + (4 : ℂ) * z ^ 50 + (-5 : ℂ) * z ^ 51) * h

private theorem moment2_3 (z : ℂ) (h : phi30 z = 0) :
    momentEntry z 2 3 = 15 * (gram 2 3 : ℂ) := by
  simp [momentEntry, weight, weightCoeff, powerMode, inverseMode, exponent,
    gram, Fin.sum_univ_succ]
  unfold phi30 at h
  linear_combination ((15 : ℂ) * z ^ 0 + (-15 : ℂ) * z ^ 1 + (15 : ℂ) * z ^ 2 + (15 : ℂ) * z ^ 5 + (-15 : ℂ) * z ^ 6 + (15 : ℂ) * z ^ 7 + (3 : ℂ) * z ^ 11 + (-3 : ℂ) * z ^ 12 + (6 : ℂ) * z ^ 13 + (-3 : ℂ) * z ^ 14 + (-12 : ℂ) * z ^ 15 + (19 : ℂ) * z ^ 16 + (-19 : ℂ) * z ^ 17 + (7 : ℂ) * z ^ 18 + (-3 : ℂ) * z ^ 19 + (-12 : ℂ) * z ^ 20 + (15 : ℂ) * z ^ 21 + (-15 : ℂ) * z ^ 22 + (3 : ℂ) * z ^ 23 + (-5 : ℂ) * z ^ 24 + (7 : ℂ) * z ^ 25 + (-8 : ℂ) * z ^ 26 + (5 : ℂ) * z ^ 27 + (-2 : ℂ) * z ^ 28 + (-1 : ℂ) * z ^ 29 + (5 : ℂ) * z ^ 30 + (-5 : ℂ) * z ^ 31 + (6 : ℂ) * z ^ 32 + (-4 : ℂ) * z ^ 33 + (8 : ℂ) * z ^ 34 + (1 : ℂ) * z ^ 35 + (-3 : ℂ) * z ^ 36 + (12 : ℂ) * z ^ 37 + (-5 : ℂ) * z ^ 38 + (9 : ℂ) * z ^ 39 + (-1 : ℂ) * z ^ 40 + (1 : ℂ) * z ^ 41 + (2 : ℂ) * z ^ 42 + (3 : ℂ) * z ^ 43 + (-2 : ℂ) * z ^ 44 + (-3 : ℂ) * z ^ 45 + (6 : ℂ) * z ^ 46 + (-8 : ℂ) * z ^ 47 + (2 : ℂ) * z ^ 48 + (-1 : ℂ) * z ^ 49 + (-9 : ℂ) * z ^ 50 + (7 : ℂ) * z ^ 51 + (-7 : ℂ) * z ^ 52 + (-4 : ℂ) * z ^ 53 + (1 : ℂ) * z ^ 54 + (2 : ℂ) * z ^ 55 + (-5 : ℂ) * z ^ 56 + (4 : ℂ) * z ^ 57 + (-2 : ℂ) * z ^ 58 + (1 : ℂ) * z ^ 64 + (-1 : ℂ) * z ^ 65 + (1 : ℂ) * z ^ 66) * h

private theorem moment2_4 (z : ℂ) (h : phi30 z = 0) :
    momentEntry z 2 4 = 15 * (gram 2 4 : ℂ) := by
  simp [momentEntry, weight, weightCoeff, powerMode, inverseMode, exponent,
    gram, Fin.sum_univ_succ]
  unfold phi30 at h
  linear_combination ((3 : ℂ) * z ^ 16 + (-3 : ℂ) * z ^ 17 + (3 : ℂ) * z ^ 18 + (4 : ℂ) * z ^ 21 + (-1 : ℂ) * z ^ 22 + (-2 : ℂ) * z ^ 23 + (6 : ℂ) * z ^ 24 + (-3 : ℂ) * z ^ 25 + (4 : ℂ) * z ^ 26 + (2 : ℂ) * z ^ 28 + (-1 : ℂ) * z ^ 29 + (5 : ℂ) * z ^ 30 + (-2 : ℂ) * z ^ 31 + (2 : ℂ) * z ^ 32 + (4 : ℂ) * z ^ 33 + (-2 : ℂ) * z ^ 34 + (-3 : ℂ) * z ^ 35 + (6 : ℂ) * z ^ 36 + (-5 : ℂ) * z ^ 37 + (5 : ℂ) * z ^ 38 + (-3 : ℂ) * z ^ 39 + (-5 : ℂ) * z ^ 40 + (7 : ℂ) * z ^ 41 + (-5 : ℂ) * z ^ 42 + (-3 : ℂ) * z ^ 43 + (5 : ℂ) * z ^ 44 + (-8 : ℂ) * z ^ 45 + (6 : ℂ) * z ^ 46 + (-3 : ℂ) * z ^ 47 + (-5 : ℂ) * z ^ 48 + (4 : ℂ) * z ^ 49 + (-1 : ℂ) * z ^ 50 + (-2 : ℂ) * z ^ 51 + (2 : ℂ) * z ^ 52 + (-1 : ℂ) * z ^ 53 + (-1 : ℂ) * z ^ 54 + (1 : ℂ) * z ^ 56 + (-3 : ℂ) * z ^ 57 + (3 : ℂ) * z ^ 58 + (-2 : ℂ) * z ^ 59 + (-1 : ℂ) * z ^ 60 + (1 : ℂ) * z ^ 61) * h

private theorem moment2_5 (z : ℂ) (h : phi30 z = 0) :
    momentEntry z 2 5 = 15 * (gram 2 5 : ℂ) := by
  simp [momentEntry, weight, weightCoeff, powerMode, inverseMode, exponent,
    gram, Fin.sum_univ_succ]
  unfold phi30 at h
  linear_combination ((-15 : ℂ) * z ^ 0 + (15 : ℂ) * z ^ 1 + (-15 : ℂ) * z ^ 2 + (-15 : ℂ) * z ^ 5 + (15 : ℂ) * z ^ 6 + (-15 : ℂ) * z ^ 7 + (3 : ℂ) * z ^ 9 + (-3 : ℂ) * z ^ 10 + (3 : ℂ) * z ^ 11 + (3 : ℂ) * z ^ 14 + (12 : ℂ) * z ^ 15 + (-12 : ℂ) * z ^ 16 + (14 : ℂ) * z ^ 17 + (1 : ℂ) * z ^ 18 + (-1 : ℂ) * z ^ 19 + (15 : ℂ) * z ^ 20 + (-10 : ℂ) * z ^ 21 + (9 : ℂ) * z ^ 22 + (5 : ℂ) * z ^ 23 + (-3 : ℂ) * z ^ 24 + (2 : ℂ) * z ^ 25 + (-1 : ℂ) * z ^ 26 + (4 : ℂ) * z ^ 27 + (-8 : ℂ) * z ^ 28 + (7 : ℂ) * z ^ 29 + (-12 : ℂ) * z ^ 30 + (4 : ℂ) * z ^ 31 + (-1 : ℂ) * z ^ 32 + (-3 : ℂ) * z ^ 33 + (-2 : ℂ) * z ^ 34 + (-3 : ℂ) * z ^ 35 + (4 : ℂ) * z ^ 36 + (-5 : ℂ) * z ^ 37 + (1 : ℂ) * z ^ 38 + (4 : ℂ) * z ^ 41 + (-3 : ℂ) * z ^ 42 + (3 : ℂ) * z ^ 43 + (-2 : ℂ) * z ^ 44 + (7 : ℂ) * z ^ 45 + (-8 : ℂ) * z ^ 46 + (6 : ℂ) * z ^ 47 + (-2 : ℂ) * z ^ 48 + (-3 : ℂ) * z ^ 49 + (8 : ℂ) * z ^ 50 + (-8 : ℂ) * z ^ 51 + (4 : ℂ) * z ^ 53 + (-5 : ℂ) * z ^ 54 + (1 : ℂ) * z ^ 55 + (-1 : ℂ) * z ^ 56 + (-1 : ℂ) * z ^ 57 + (2 : ℂ) * z ^ 59 + (-3 : ℂ) * z ^ 60 + (2 : ℂ) * z ^ 61 + (-1 : ℂ) * z ^ 63 + (1 : ℂ) * z ^ 64 + (-1 : ℂ) * z ^ 65) * h

private theorem moment2_6 (z : ℂ) (h : phi30 z = 0) :
    momentEntry z 2 6 = 15 * (gram 2 6 : ℂ) := by
  simp [momentEntry, weight, weightCoeff, powerMode, inverseMode, exponent,
    gram, Fin.sum_univ_succ]
  unfold phi30 at h
  linear_combination ((15 : ℂ) * z ^ 0 + (-15 : ℂ) * z ^ 1 + (15 : ℂ) * z ^ 2 + (15 : ℂ) * z ^ 5 + (-15 : ℂ) * z ^ 6 + (15 : ℂ) * z ^ 7 + (3 : ℂ) * z ^ 14 + (-18 : ℂ) * z ^ 15 + (18 : ℂ) * z ^ 16 + (-15 : ℂ) * z ^ 17 + (4 : ℂ) * z ^ 19 + (-19 : ℂ) * z ^ 20 + (19 : ℂ) * z ^ 21 + (-12 : ℂ) * z ^ 22 + (-3 : ℂ) * z ^ 23 + (4 : ℂ) * z ^ 24 + (-1 : ℂ) * z ^ 25 + (4 : ℂ) * z ^ 26 + (-5 : ℂ) * z ^ 27 + (8 : ℂ) * z ^ 28 + (-7 : ℂ) * z ^ 29 + (16 : ℂ) * z ^ 30 + (-9 : ℂ) * z ^ 31 + (7 : ℂ) * z ^ 32 + (2 : ℂ) * z ^ 33 + (4 : ℂ) * z ^ 34 + (7 : ℂ) * z ^ 35 + (-8 : ℂ) * z ^ 36 + (14 : ℂ) * z ^ 37 + (-3 : ℂ) * z ^ 38 + (-2 : ℂ) * z ^ 39 + (6 : ℂ) * z ^ 40 + (-8 : ℂ) * z ^ 41 + (6 : ℂ) * z ^ 42 + (-2 : ℂ) * z ^ 43 + (-6 : ℂ) * z ^ 44 + (-1 : ℂ) * z ^ 45 + (7 : ℂ) * z ^ 46 + (-11 : ℂ) * z ^ 47 + (4 : ℂ) * z ^ 48 + (-1 : ℂ) * z ^ 49 + (-8 : ℂ) * z ^ 50 + (6 : ℂ) * z ^ 51 + (-5 : ℂ) * z ^ 52 + (-4 : ℂ) * z ^ 53 + (5 : ℂ) * z ^ 54 + (-5 : ℂ) * z ^ 55 + (1 : ℂ) * z ^ 56 + (-1 : ℂ) * z ^ 57 + (1 : ℂ) * z ^ 58 + (1 : ℂ) * z ^ 61 + (-1 : ℂ) * z ^ 62 + (1 : ℂ) * z ^ 63) * h

private theorem moment2_7 (z : ℂ) (h : phi30 z = 0) :
    momentEntry z 2 7 = 15 * (gram 2 7 : ℂ) := by
  simp [momentEntry, weight, weightCoeff, powerMode, inverseMode, exponent,
    gram, Fin.sum_univ_succ]
  unfold phi30 at h
  linear_combination ((-15 : ℂ) * z ^ 0 + (15 : ℂ) * z ^ 1 + (-15 : ℂ) * z ^ 2 + (-12 : ℂ) * z ^ 5 + (12 : ℂ) * z ^ 6 + (-12 : ℂ) * z ^ 7 + (3 : ℂ) * z ^ 10 + (-3 : ℂ) * z ^ 11 + (3 : ℂ) * z ^ 12 + (-1 : ℂ) * z ^ 13 + (1 : ℂ) * z ^ 14 + (14 : ℂ) * z ^ 15 + (-15 : ℂ) * z ^ 16 + (17 : ℂ) * z ^ 17 + (-3 : ℂ) * z ^ 18 + (3 : ℂ) * z ^ 19 + (11 : ℂ) * z ^ 20 + (-12 : ℂ) * z ^ 21 + (11 : ℂ) * z ^ 22 + (1 : ℂ) * z ^ 23 + (-1 : ℂ) * z ^ 24 + (6 : ℂ) * z ^ 25 + (-8 : ℂ) * z ^ 26 + (5 : ℂ) * z ^ 27 + (3 : ℂ) * z ^ 28 + (-6 : ℂ) * z ^ 29 + (1 : ℂ) * z ^ 30 + (1 : ℂ) * z ^ 31 + (-9 : ℂ) * z ^ 32 + (9 : ℂ) * z ^ 33 + (-12 : ℂ) * z ^ 34 + (6 : ℂ) * z ^ 35 + (-2 : ℂ) * z ^ 36 + (-4 : ℂ) * z ^ 37 + (4 : ℂ) * z ^ 38 + (-4 : ℂ) * z ^ 39 + (4 : ℂ) * z ^ 40 + (-2 : ℂ) * z ^ 41 + (4 : ℂ) * z ^ 42 + (-4 : ℂ) * z ^ 43 + (4 : ℂ) * z ^ 44 + (2 : ℂ) * z ^ 45 + (-8 : ℂ) * z ^ 46 + (12 : ℂ) * z ^ 47 + (-12 : ℂ) * z ^ 48 + (9 : ℂ) * z ^ 49 + (-3 : ℂ) * z ^ 50 + (-5 : ℂ) * z ^ 51 + (7 : ℂ) * z ^ 52 + (-6 : ℂ) * z ^ 53 + (3 : ℂ) * z ^ 54 + (-1 : ℂ) * z ^ 55 + (-2 : ℂ) * z ^ 56 + (-1 : ℂ) * z ^ 58 + (1 : ℂ) * z ^ 59 + (-1 : ℂ) * z ^ 60 + (-1 : ℂ) * z ^ 62 + (3 : ℂ) * z ^ 63 + (-3 : ℂ) * z ^ 64 + (2 : ℂ) * z ^ 65 + (-1 : ℂ) * z ^ 67 + (1 : ℂ) * z ^ 68 + (-1 : ℂ) * z ^ 69) * h

private theorem moment3_0 (z : ℂ) (h : phi30 z = 0) :
    momentEntry z 3 0 = 15 * (gram 3 0 : ℂ) := by
  simp [momentEntry, weight, weightCoeff, powerMode, inverseMode, exponent,
    gram, Fin.sum_univ_succ]
  unfold phi30 at h
  linear_combination ((-15 : ℂ) * z ^ 0 + (15 : ℂ) * z ^ 1 + (-15 : ℂ) * z ^ 2 + (6 : ℂ) * z ^ 3 + (-9 : ℂ) * z ^ 4 + (-6 : ℂ) * z ^ 5 + (14 : ℂ) * z ^ 6 + (-18 : ℂ) * z ^ 7 + (10 : ℂ) * z ^ 8 + (-1 : ℂ) * z ^ 9 + (-4 : ℂ) * z ^ 10 + (12 : ℂ) * z ^ 11 + (-6 : ℂ) * z ^ 12 + (3 : ℂ) * z ^ 13 + (6 : ℂ) * z ^ 14 + (4 : ℂ) * z ^ 15 + (-4 : ℂ) * z ^ 16 + (11 : ℂ) * z ^ 17 + (-4 : ℂ) * z ^ 18 + (4 : ℂ) * z ^ 19 + (6 : ℂ) * z ^ 20 + (-6 : ℂ) * z ^ 21 + (4 : ℂ) * z ^ 22 + (2 : ℂ) * z ^ 23 + (-5 : ℂ) * z ^ 24 + (2 : ℂ) * z ^ 25 + (-1 : ℂ) * z ^ 26 + (2 : ℂ) * z ^ 27 + (-5 : ℂ) * z ^ 28 + (2 : ℂ) * z ^ 29 + (-5 : ℂ) * z ^ 30 + (3 : ℂ) * z ^ 31 + (-3 : ℂ) * z ^ 32 + (-2 : ℂ) * z ^ 33 + (2 : ℂ) * z ^ 34 + (-4 : ℂ) * z ^ 35 + (5 : ℂ) * z ^ 36 + (-5 : ℂ) * z ^ 37 + (3 : ℂ) * z ^ 39 + (-6 : ℂ) * z ^ 40 + (6 : ℂ) * z ^ 41 + (-4 : ℂ) * z ^ 42 + (-1 : ℂ) * z ^ 43 + (4 : ℂ) * z ^ 44 + (-3 : ℂ) * z ^ 45 + (-1 : ℂ) * z ^ 46 + (3 : ℂ) * z ^ 47 + (-3 : ℂ) * z ^ 48) * h

private theorem moment3_1 (z : ℂ) (h : phi30 z = 0) :
    momentEntry z 3 1 = 15 * (gram 3 1 : ℂ) := by
  simp [momentEntry, weight, weightCoeff, powerMode, inverseMode, exponent,
    gram, Fin.sum_univ_succ]
  unfold phi30 at h
  linear_combination ((3 : ℂ) * z ^ 16 + (-3 : ℂ) * z ^ 17 + (2 : ℂ) * z ^ 18 + (1 : ℂ) * z ^ 19 + (-1 : ℂ) * z ^ 20 + (3 : ℂ) * z ^ 21 + (-1 : ℂ) * z ^ 23 + (4 : ℂ) * z ^ 24 + (1 : ℂ) * z ^ 25 + (1 : ℂ) * z ^ 26 + (-2 : ℂ) * z ^ 27 + (9 : ℂ) * z ^ 28 + (-6 : ℂ) * z ^ 29 + (7 : ℂ) * z ^ 30 + (-1 : ℂ) * z ^ 31 + (2 : ℂ) * z ^ 33 + (4 : ℂ) * z ^ 34 + (-3 : ℂ) * z ^ 35 + (-1 : ℂ) * z ^ 36 + (7 : ℂ) * z ^ 37 + (-5 : ℂ) * z ^ 38 + (-4 : ℂ) * z ^ 39 + (5 : ℂ) * z ^ 40 + (-9 : ℂ) * z ^ 41 + (5 : ℂ) * z ^ 42 + (-4 : ℂ) * z ^ 43 + (-5 : ℂ) * z ^ 44 + (4 : ℂ) * z ^ 45 + (-1 : ℂ) * z ^ 46 + (-3 : ℂ) * z ^ 47 + (1 : ℂ) * z ^ 48 + (2 : ℂ) * z ^ 49 + (-3 : ℂ) * z ^ 50 + (-1 : ℂ) * z ^ 51 + (4 : ℂ) * z ^ 52 + (-6 : ℂ) * z ^ 53 + (6 : ℂ) * z ^ 54 + (-2 : ℂ) * z ^ 55 + (-2 : ℂ) * z ^ 56 + (1 : ℂ) * z ^ 57 + (1 : ℂ) * z ^ 58 + (-1 : ℂ) * z ^ 59 + (-1 : ℂ) * z ^ 62 + (1 : ℂ) * z ^ 63 + (-1 : ℂ) * z ^ 64) * h

private theorem moment3_2 (z : ℂ) (h : phi30 z = 0) :
    momentEntry z 3 2 = 15 * (gram 3 2 : ℂ) := by
  simp [momentEntry, weight, weightCoeff, powerMode, inverseMode, exponent,
    gram, Fin.sum_univ_succ]
  unfold phi30 at h
  linear_combination ((15 : ℂ) * z ^ 0 + (-15 : ℂ) * z ^ 1 + (15 : ℂ) * z ^ 2 + (15 : ℂ) * z ^ 5 + (-15 : ℂ) * z ^ 6 + (15 : ℂ) * z ^ 7 + (3 : ℂ) * z ^ 11 + (-3 : ℂ) * z ^ 12 + (6 : ℂ) * z ^ 13 + (-4 : ℂ) * z ^ 14 + (-11 : ℂ) * z ^ 15 + (17 : ℂ) * z ^ 16 + (-16 : ℂ) * z ^ 17 + (5 : ℂ) * z ^ 18 + (-3 : ℂ) * z ^ 19 + (-10 : ℂ) * z ^ 20 + (14 : ℂ) * z ^ 21 + (-15 : ℂ) * z ^ 22 + (4 : ℂ) * z ^ 23 + (-4 : ℂ) * z ^ 24 + (2 : ℂ) * z ^ 25 + (-4 : ℂ) * z ^ 26 + (2 : ℂ) * z ^ 27 + (-6 : ℂ) * z ^ 28 + (4 : ℂ) * z ^ 29 + (7 : ℂ) * z ^ 30 + (-10 : ℂ) * z ^ 31 + (10 : ℂ) * z ^ 32 + (-3 : ℂ) * z ^ 33 + (5 : ℂ) * z ^ 34 + (4 : ℂ) * z ^ 35 + (-3 : ℂ) * z ^ 36 + (9 : ℂ) * z ^ 37 + (-2 : ℂ) * z ^ 38 + (8 : ℂ) * z ^ 39 + (-5 : ℂ) * z ^ 40 + (9 : ℂ) * z ^ 41 + (-2 : ℂ) * z ^ 42 + (2 : ℂ) * z ^ 43 + (1 : ℂ) * z ^ 44 + (-6 : ℂ) * z ^ 45 + (6 : ℂ) * z ^ 46 + (-5 : ℂ) * z ^ 47 + (-1 : ℂ) * z ^ 48 + (-5 : ℂ) * z ^ 50 + (2 : ℂ) * z ^ 51 + (-5 : ℂ) * z ^ 52 + (1 : ℂ) * z ^ 53 + (-3 : ℂ) * z ^ 54 + (-1 : ℂ) * z ^ 55 + (-1 : ℂ) * z ^ 56 + (-1 : ℂ) * z ^ 57 + (-1 : ℂ) * z ^ 58 + (1 : ℂ) * z ^ 59 + (-1 : ℂ) * z ^ 61 + (2 : ℂ) * z ^ 62 + (-1 : ℂ) * z ^ 64 + (2 : ℂ) * z ^ 65 + (-1 : ℂ) * z ^ 66 + (1 : ℂ) * z ^ 67 + (-1 : ℂ) * z ^ 68) * h

private theorem moment3_3 (z : ℂ) (h : phi30 z = 0) :
    momentEntry z 3 3 = 15 * (gram 3 3 : ℂ) := by
  simp [momentEntry, weight, weightCoeff, powerMode, inverseMode, exponent,
    gram, Fin.sum_univ_succ]
  unfold phi30 at h
  linear_combination ((-30 : ℂ) * z ^ 0 + (30 : ℂ) * z ^ 1 + (-30 : ℂ) * z ^ 2 + (-30 : ℂ) * z ^ 5 + (30 : ℂ) * z ^ 6 + (-30 : ℂ) * z ^ 7 + (30 : ℂ) * z ^ 15 + (-30 : ℂ) * z ^ 16 + (30 : ℂ) * z ^ 17 + (30 : ℂ) * z ^ 20 + (-30 : ℂ) * z ^ 21 + (30 : ℂ) * z ^ 22 + (-6 : ℂ) * z ^ 30 + (1 : ℂ) * z ^ 31 + (-2 : ℂ) * z ^ 32 + (-2 : ℂ) * z ^ 33 + (-4 : ℂ) * z ^ 34 + (1 : ℂ) * z ^ 35 + (-7 : ℂ) * z ^ 37 + (6 : ℂ) * z ^ 38 + (-6 : ℂ) * z ^ 39 + (4 : ℂ) * z ^ 40 + (-4 : ℂ) * z ^ 41 + (4 : ℂ) * z ^ 42 + (-6 : ℂ) * z ^ 43 + (6 : ℂ) * z ^ 44 + (-1 : ℂ) * z ^ 45 + (-6 : ℂ) * z ^ 46 + (7 : ℂ) * z ^ 47 + (-4 : ℂ) * z ^ 48 + (-2 : ℂ) * z ^ 49 + (4 : ℂ) * z ^ 50 + (-5 : ℂ) * z ^ 51) * h

private theorem moment3_4 (z : ℂ) (h : phi30 z = 0) :
    momentEntry z 3 4 = 15 * (gram 3 4 : ℂ) := by
  simp [momentEntry, weight, weightCoeff, powerMode, inverseMode, exponent,
    gram, Fin.sum_univ_succ]
  unfold phi30 at h
  linear_combination ((15 : ℂ) * z ^ 0 + (-15 : ℂ) * z ^ 1 + (15 : ℂ) * z ^ 2 + (15 : ℂ) * z ^ 5 + (-15 : ℂ) * z ^ 6 + (15 : ℂ) * z ^ 7 + (-15 : ℂ) * z ^ 15 + (15 : ℂ) * z ^ 16 + (-12 : ℂ) * z ^ 17 + (-5 : ℂ) * z ^ 18 + (8 : ℂ) * z ^ 19 + (-20 : ℂ) * z ^ 20 + (18 : ℂ) * z ^ 21 + (-10 : ℂ) * z ^ 22 + (-4 : ℂ) * z ^ 23 + (7 : ℂ) * z ^ 24 + (2 : ℂ) * z ^ 26 + (3 : ℂ) * z ^ 27 + (3 : ℂ) * z ^ 28 + (1 : ℂ) * z ^ 29 + (6 : ℂ) * z ^ 30 + (2 : ℂ) * z ^ 31 + (-1 : ℂ) * z ^ 32 + (7 : ℂ) * z ^ 33 + (-2 : ℂ) * z ^ 34 + (9 : ℂ) * z ^ 35 + (-9 : ℂ) * z ^ 36 + (9 : ℂ) * z ^ 37 + (-3 : ℂ) * z ^ 38 + (-2 : ℂ) * z ^ 39 + (5 : ℂ) * z ^ 40 + (-10 : ℂ) * z ^ 41 + (5 : ℂ) * z ^ 42 + (-2 : ℂ) * z ^ 43 + (-3 : ℂ) * z ^ 44 + (-3 : ℂ) * z ^ 45 + (3 : ℂ) * z ^ 46 + (-6 : ℂ) * z ^ 47 + (1 : ℂ) * z ^ 48 + (1 : ℂ) * z ^ 49 + (-10 : ℂ) * z ^ 50 + (11 : ℂ) * z ^ 51 + (-9 : ℂ) * z ^ 52 + (1 : ℂ) * z ^ 53 + (3 : ℂ) * z ^ 55 + (-1 : ℂ) * z ^ 56 + (4 : ℂ) * z ^ 58 + (-4 : ℂ) * z ^ 59 + (2 : ℂ) * z ^ 60 + (-2 : ℂ) * z ^ 62 + (2 : ℂ) * z ^ 63 + (-2 : ℂ) * z ^ 64) * h

private theorem moment3_5 (z : ℂ) (h : phi30 z = 0) :
    momentEntry z 3 5 = 15 * (gram 3 5 : ℂ) := by
  simp [momentEntry, weight, weightCoeff, powerMode, inverseMode, exponent,
    gram, Fin.sum_univ_succ]
  unfold phi30 at h
  linear_combination ((3 : ℂ) * z ^ 8 + (-3 : ℂ) * z ^ 9 + (3 : ℂ) * z ^ 10 + (1 : ℂ) * z ^ 11 + (-1 : ℂ) * z ^ 12 + (4 : ℂ) * z ^ 13 + (2 : ℂ) * z ^ 14 + (-2 : ℂ) * z ^ 15 + (5 : ℂ) * z ^ 16 + (2 : ℂ) * z ^ 19 + (-2 : ℂ) * z ^ 20 + (1 : ℂ) * z ^ 21 + (-2 : ℂ) * z ^ 23 + (-2 : ℂ) * z ^ 24 + (-3 : ℂ) * z ^ 25 + (3 : ℂ) * z ^ 26 + (-7 : ℂ) * z ^ 27 + (4 : ℂ) * z ^ 28 + (-10 : ℂ) * z ^ 29 + (5 : ℂ) * z ^ 30 + (-4 : ℂ) * z ^ 32 + (5 : ℂ) * z ^ 33 + (-2 : ℂ) * z ^ 34 + (2 : ℂ) * z ^ 35 + (5 : ℂ) * z ^ 36 + (-4 : ℂ) * z ^ 37 + (6 : ℂ) * z ^ 38 + (5 : ℂ) * z ^ 39 + (-3 : ℂ) * z ^ 40 + (7 : ℂ) * z ^ 41 + (-1 : ℂ) * z ^ 43 + (9 : ℂ) * z ^ 44 + (-7 : ℂ) * z ^ 45 + (5 : ℂ) * z ^ 46 + (-1 : ℂ) * z ^ 47 + (-2 : ℂ) * z ^ 48 + (2 : ℂ) * z ^ 49 + (-4 : ℂ) * z ^ 50 + (2 : ℂ) * z ^ 52 + (-7 : ℂ) * z ^ 53 + (1 : ℂ) * z ^ 54 + (-4 : ℂ) * z ^ 55 + (-5 : ℂ) * z ^ 58 + (1 : ℂ) * z ^ 59 + (-2 : ℂ) * z ^ 61 + (1 : ℂ) * z ^ 62 + (-1 : ℂ) * z ^ 63 + (2 : ℂ) * z ^ 66 + (-2 : ℂ) * z ^ 67 + (2 : ℂ) * z ^ 68 + (1 : ℂ) * z ^ 69 + (-1 : ℂ) * z ^ 70 + (1 : ℂ) * z ^ 71) * h

private theorem moment3_6 (z : ℂ) (h : phi30 z = 0) :
    momentEntry z 3 6 = 15 * (gram 3 6 : ℂ) := by
  simp [momentEntry, weight, weightCoeff, powerMode, inverseMode, exponent,
    gram, Fin.sum_univ_succ]
  unfold phi30 at h
  linear_combination ((-15 : ℂ) * z ^ 0 + (15 : ℂ) * z ^ 1 + (-15 : ℂ) * z ^ 2 + (-15 : ℂ) * z ^ 5 + (15 : ℂ) * z ^ 6 + (-15 : ℂ) * z ^ 7 + (15 : ℂ) * z ^ 15 + (-15 : ℂ) * z ^ 16 + (15 : ℂ) * z ^ 17 + (15 : ℂ) * z ^ 20 + (-9 : ℂ) * z ^ 21 + (7 : ℂ) * z ^ 22 + (7 : ℂ) * z ^ 23 + (-1 : ℂ) * z ^ 24 + (-1 : ℂ) * z ^ 25 + (7 : ℂ) * z ^ 26 + (-3 : ℂ) * z ^ 27 + (-1 : ℂ) * z ^ 28 + (8 : ℂ) * z ^ 29 + (-15 : ℂ) * z ^ 30 + (11 : ℂ) * z ^ 31 + (-6 : ℂ) * z ^ 32 + (2 : ℂ) * z ^ 33 + (-7 : ℂ) * z ^ 34 + (1 : ℂ) * z ^ 35 + (-1 : ℂ) * z ^ 36 + (-3 : ℂ) * z ^ 37 + (1 : ℂ) * z ^ 38 + (-3 : ℂ) * z ^ 39 + (4 : ℂ) * z ^ 40 + (-3 : ℂ) * z ^ 41 + (4 : ℂ) * z ^ 42 + (-3 : ℂ) * z ^ 43 + (1 : ℂ) * z ^ 44 + (6 : ℂ) * z ^ 45 + (-10 : ℂ) * z ^ 46 + (10 : ℂ) * z ^ 47 + (-7 : ℂ) * z ^ 48 + (2 : ℂ) * z ^ 49 + (3 : ℂ) * z ^ 50 + (-4 : ℂ) * z ^ 51 + (2 : ℂ) * z ^ 53 + (-1 : ℂ) * z ^ 54 + (-3 : ℂ) * z ^ 55 + (1 : ℂ) * z ^ 56 + (-1 : ℂ) * z ^ 57 + (-1 : ℂ) * z ^ 58 + (1 : ℂ) * z ^ 59 + (-2 : ℂ) * z ^ 60) * h

private theorem moment3_7 (z : ℂ) (h : phi30 z = 0) :
    momentEntry z 3 7 = 15 * (gram 3 7 : ℂ) := by
  simp [momentEntry, weight, weightCoeff, powerMode, inverseMode, exponent,
    gram, Fin.sum_univ_succ]
  unfold phi30 at h
  linear_combination ((15 : ℂ) * z ^ 0 + (-15 : ℂ) * z ^ 1 + (15 : ℂ) * z ^ 2 + (15 : ℂ) * z ^ 5 + (-15 : ℂ) * z ^ 6 + (15 : ℂ) * z ^ 7 + (-15 : ℂ) * z ^ 15 + (18 : ℂ) * z ^ 16 + (-18 : ℂ) * z ^ 17 + (3 : ℂ) * z ^ 18 + (1 : ℂ) * z ^ 19 + (-16 : ℂ) * z ^ 20 + (19 : ℂ) * z ^ 21 + (-13 : ℂ) * z ^ 22 + (-2 : ℂ) * z ^ 23 + (6 : ℂ) * z ^ 24 + (-1 : ℂ) * z ^ 25 + (4 : ℂ) * z ^ 26 + (-4 : ℂ) * z ^ 27 + (7 : ℂ) * z ^ 28 + (-3 : ℂ) * z ^ 29 + (13 : ℂ) * z ^ 30 + (-9 : ℂ) * z ^ 31 + (9 : ℂ) * z ^ 32 + (1 : ℂ) * z ^ 33 + (5 : ℂ) * z ^ 34 + (5 : ℂ) * z ^ 35 + (-8 : ℂ) * z ^ 36 + (15 : ℂ) * z ^ 37 + (-5 : ℂ) * z ^ 38 + (-3 : ℂ) * z ^ 39 + (5 : ℂ) * z ^ 40 + (-8 : ℂ) * z ^ 41 + (5 : ℂ) * z ^ 42 + (-3 : ℂ) * z ^ 43 + (-5 : ℂ) * z ^ 44 + (-3 : ℂ) * z ^ 45 + (7 : ℂ) * z ^ 46 + (-10 : ℂ) * z ^ 47 + (2 : ℂ) * z ^ 48 + (1 : ℂ) * z ^ 49 + (-9 : ℂ) * z ^ 50 + (6 : ℂ) * z ^ 51 + (-5 : ℂ) * z ^ 52 + (-3 : ℂ) * z ^ 53 + (4 : ℂ) * z ^ 54 + (-4 : ℂ) * z ^ 55 + (1 : ℂ) * z ^ 56 + (-1 : ℂ) * z ^ 57 + (3 : ℂ) * z ^ 58 + (-2 : ℂ) * z ^ 59 + (2 : ℂ) * z ^ 60 + (1 : ℂ) * z ^ 61 + (-1 : ℂ) * z ^ 62 + (1 : ℂ) * z ^ 63) * h

private theorem moment4_0 (z : ℂ) (h : phi30 z = 0) :
    momentEntry z 4 0 = 15 * (gram 4 0 : ℂ) := by
  simp [momentEntry, weight, weightCoeff, powerMode, inverseMode, exponent,
    gram, Fin.sum_univ_succ]
  unfold phi30 at h
  linear_combination ((15 : ℂ) * z ^ 0 + (-15 : ℂ) * z ^ 1 + (18 : ℂ) * z ^ 2 + (-3 : ℂ) * z ^ 3 + (5 : ℂ) * z ^ 4 + (10 : ℂ) * z ^ 5 + (-10 : ℂ) * z ^ 6 + (16 : ℂ) * z ^ 7 + (-2 : ℂ) * z ^ 8 + (5 : ℂ) * z ^ 9 + (-2 : ℂ) * z ^ 10 + (3 : ℂ) * z ^ 11 + (1 : ℂ) * z ^ 12 + (-2 : ℂ) * z ^ 13 + (5 : ℂ) * z ^ 14 + (-17 : ℂ) * z ^ 15 + (18 : ℂ) * z ^ 16 + (-16 : ℂ) * z ^ 17 + (1 : ℂ) * z ^ 18 + (1 : ℂ) * z ^ 19 + (-9 : ℂ) * z ^ 20 + (10 : ℂ) * z ^ 21 + (-9 : ℂ) * z ^ 22 + (-1 : ℂ) * z ^ 23 + (1 : ℂ) * z ^ 24 + (-3 : ℂ) * z ^ 25 + (4 : ℂ) * z ^ 26 + (-3 : ℂ) * z ^ 27 + (1 : ℂ) * z ^ 28 + (-1 : ℂ) * z ^ 29 + (9 : ℂ) * z ^ 30 + (-8 : ℂ) * z ^ 31 + (6 : ℂ) * z ^ 32 + (4 : ℂ) * z ^ 33 + (-5 : ℂ) * z ^ 34 + (5 : ℂ) * z ^ 35 + (-3 : ℂ) * z ^ 36 + (-2 : ℂ) * z ^ 37 + (5 : ℂ) * z ^ 38 + (-5 : ℂ) * z ^ 39 + (1 : ℂ) * z ^ 40 + (-2 : ℂ) * z ^ 42 + (2 : ℂ) * z ^ 43 + (-2 : ℂ) * z ^ 44 + (-2 : ℂ) * z ^ 45 + (2 : ℂ) * z ^ 46 + (-2 : ℂ) * z ^ 47 + (-1 : ℂ) * z ^ 48) * h

private theorem moment4_1 (z : ℂ) (h : phi30 z = 0) :
    momentEntry z 4 1 = 15 * (gram 4 1 : ℂ) := by
  simp [momentEntry, weight, weightCoeff, powerMode, inverseMode, exponent,
    gram, Fin.sum_univ_succ]
  unfold phi30 at h
  linear_combination ((-15 : ℂ) * z ^ 0 + (15 : ℂ) * z ^ 1 + (-15 : ℂ) * z ^ 2 + (-15 : ℂ) * z ^ 5 + (15 : ℂ) * z ^ 6 + (-15 : ℂ) * z ^ 7 + (3 : ℂ) * z ^ 9 + (-3 : ℂ) * z ^ 10 + (2 : ℂ) * z ^ 11 + (1 : ℂ) * z ^ 12 + (-1 : ℂ) * z ^ 13 + (3 : ℂ) * z ^ 14 + (12 : ℂ) * z ^ 15 + (-13 : ℂ) * z ^ 16 + (16 : ℂ) * z ^ 17 + (-1 : ℂ) * z ^ 19 + (14 : ℂ) * z ^ 20 + (-10 : ℂ) * z ^ 21 + (10 : ℂ) * z ^ 22 + (4 : ℂ) * z ^ 23 + (-4 : ℂ) * z ^ 24 + (2 : ℂ) * z ^ 25 + (3 : ℂ) * z ^ 26 + (2 : ℂ) * z ^ 27 + (-4 : ℂ) * z ^ 28 + (4 : ℂ) * z ^ 29 + (-11 : ℂ) * z ^ 30 + (12 : ℂ) * z ^ 31 + (-10 : ℂ) * z ^ 32 + (2 : ℂ) * z ^ 33 + (-4 : ℂ) * z ^ 34 + (-3 : ℂ) * z ^ 35 + (9 : ℂ) * z ^ 36 + (-15 : ℂ) * z ^ 37 + (7 : ℂ) * z ^ 38 + (-7 : ℂ) * z ^ 40 + (10 : ℂ) * z ^ 41 + (-10 : ℂ) * z ^ 42 + (3 : ℂ) * z ^ 43 + (4 : ℂ) * z ^ 44 + (-3 : ℂ) * z ^ 45 + (-3 : ℂ) * z ^ 46 + (6 : ℂ) * z ^ 47 + (-4 : ℂ) * z ^ 48 + (2 : ℂ) * z ^ 49 + (-1 : ℂ) * z ^ 50 + (1 : ℂ) * z ^ 52 + (1 : ℂ) * z ^ 53 + (-1 : ℂ) * z ^ 54 + (-1 : ℂ) * z ^ 55 + (3 : ℂ) * z ^ 56 + (-1 : ℂ) * z ^ 57 + (-1 : ℂ) * z ^ 58 + (1 : ℂ) * z ^ 59 + (-2 : ℂ) * z ^ 60 + (2 : ℂ) * z ^ 61 + (-1 : ℂ) * z ^ 62 + (-1 : ℂ) * z ^ 63 + (1 : ℂ) * z ^ 65 + (-1 : ℂ) * z ^ 66 + (-1 : ℂ) * z ^ 69 + (1 : ℂ) * z ^ 70 + (-1 : ℂ) * z ^ 71) * h

private theorem moment4_2 (z : ℂ) (h : phi30 z = 0) :
    momentEntry z 4 2 = 15 * (gram 4 2 : ℂ) := by
  simp [momentEntry, weight, weightCoeff, powerMode, inverseMode, exponent,
    gram, Fin.sum_univ_succ]
  unfold phi30 at h
  linear_combination ((3 : ℂ) * z ^ 16 + (-3 : ℂ) * z ^ 17 + (2 : ℂ) * z ^ 18 + (1 : ℂ) * z ^ 19 + (-1 : ℂ) * z ^ 20 + (3 : ℂ) * z ^ 21 + (-1 : ℂ) * z ^ 23 + (4 : ℂ) * z ^ 24 + (1 : ℂ) * z ^ 25 + (1 : ℂ) * z ^ 26 + (-2 : ℂ) * z ^ 27 + (9 : ℂ) * z ^ 28 + (-6 : ℂ) * z ^ 29 + (7 : ℂ) * z ^ 30 + (-1 : ℂ) * z ^ 31 + (2 : ℂ) * z ^ 33 + (4 : ℂ) * z ^ 34 + (-3 : ℂ) * z ^ 35 + (-1 : ℂ) * z ^ 36 + (7 : ℂ) * z ^ 37 + (-5 : ℂ) * z ^ 38 + (-4 : ℂ) * z ^ 39 + (5 : ℂ) * z ^ 40 + (-9 : ℂ) * z ^ 41 + (5 : ℂ) * z ^ 42 + (-4 : ℂ) * z ^ 43 + (-5 : ℂ) * z ^ 44 + (4 : ℂ) * z ^ 45 + (-1 : ℂ) * z ^ 46 + (-3 : ℂ) * z ^ 47 + (1 : ℂ) * z ^ 48 + (2 : ℂ) * z ^ 49 + (-3 : ℂ) * z ^ 50 + (-1 : ℂ) * z ^ 51 + (4 : ℂ) * z ^ 52 + (-6 : ℂ) * z ^ 53 + (6 : ℂ) * z ^ 54 + (-2 : ℂ) * z ^ 55 + (-2 : ℂ) * z ^ 56 + (1 : ℂ) * z ^ 57 + (1 : ℂ) * z ^ 58 + (-1 : ℂ) * z ^ 59 + (-1 : ℂ) * z ^ 62 + (1 : ℂ) * z ^ 63 + (-1 : ℂ) * z ^ 64) * h

private theorem moment4_3 (z : ℂ) (h : phi30 z = 0) :
    momentEntry z 4 3 = 15 * (gram 4 3 : ℂ) := by
  simp [momentEntry, weight, weightCoeff, powerMode, inverseMode, exponent,
    gram, Fin.sum_univ_succ]
  unfold phi30 at h
  linear_combination ((15 : ℂ) * z ^ 0 + (-15 : ℂ) * z ^ 1 + (15 : ℂ) * z ^ 2 + (15 : ℂ) * z ^ 5 + (-15 : ℂ) * z ^ 6 + (15 : ℂ) * z ^ 7 + (-15 : ℂ) * z ^ 15 + (15 : ℂ) * z ^ 16 + (-12 : ℂ) * z ^ 17 + (-3 : ℂ) * z ^ 18 + (6 : ℂ) * z ^ 19 + (-18 : ℂ) * z ^ 20 + (18 : ℂ) * z ^ 21 + (-12 : ℂ) * z ^ 22 + (4 : ℂ) * z ^ 24 + (-3 : ℂ) * z ^ 25 + (6 : ℂ) * z ^ 26 + (-2 : ℂ) * z ^ 27 + (3 : ℂ) * z ^ 28 + (3 : ℂ) * z ^ 29 + (10 : ℂ) * z ^ 30 + (-4 : ℂ) * z ^ 31 + (3 : ℂ) * z ^ 32 + (10 : ℂ) * z ^ 33 + (-9 : ℂ) * z ^ 34 + (15 : ℂ) * z ^ 35 + (-11 : ℂ) * z ^ 36 + (7 : ℂ) * z ^ 37 + (-1 : ℂ) * z ^ 38 + (-3 : ℂ) * z ^ 39 + (1 : ℂ) * z ^ 40 + (-2 : ℂ) * z ^ 41 + (1 : ℂ) * z ^ 42 + (-3 : ℂ) * z ^ 43 + (-1 : ℂ) * z ^ 44 + (-5 : ℂ) * z ^ 45 + (1 : ℂ) * z ^ 46 + (-6 : ℂ) * z ^ 48 + (4 : ℂ) * z ^ 49 + (-6 : ℂ) * z ^ 50 + (5 : ℂ) * z ^ 51 + (-5 : ℂ) * z ^ 52 + (3 : ℂ) * z ^ 53 + (-2 : ℂ) * z ^ 55 + (3 : ℂ) * z ^ 56 + (-3 : ℂ) * z ^ 57 + (1 : ℂ) * z ^ 58) * h

private theorem moment4_4 (z : ℂ) (h : phi30 z = 0) :
    momentEntry z 4 4 = 15 * (gram 4 4 : ℂ) := by
  simp [momentEntry, weight, weightCoeff, powerMode, inverseMode, exponent,
    gram, Fin.sum_univ_succ]
  unfold phi30 at h
  linear_combination ((-30 : ℂ) * z ^ 0 + (30 : ℂ) * z ^ 1 + (-30 : ℂ) * z ^ 2 + (-30 : ℂ) * z ^ 5 + (30 : ℂ) * z ^ 6 + (-30 : ℂ) * z ^ 7 + (30 : ℂ) * z ^ 15 + (-30 : ℂ) * z ^ 16 + (30 : ℂ) * z ^ 17 + (30 : ℂ) * z ^ 20 + (-30 : ℂ) * z ^ 21 + (30 : ℂ) * z ^ 22 + (-6 : ℂ) * z ^ 30 + (1 : ℂ) * z ^ 31 + (-2 : ℂ) * z ^ 32 + (-2 : ℂ) * z ^ 33 + (-4 : ℂ) * z ^ 34 + (1 : ℂ) * z ^ 35 + (-7 : ℂ) * z ^ 37 + (6 : ℂ) * z ^ 38 + (-6 : ℂ) * z ^ 39 + (4 : ℂ) * z ^ 40 + (-4 : ℂ) * z ^ 41 + (4 : ℂ) * z ^ 42 + (-6 : ℂ) * z ^ 43 + (6 : ℂ) * z ^ 44 + (-1 : ℂ) * z ^ 45 + (-6 : ℂ) * z ^ 46 + (7 : ℂ) * z ^ 47 + (-4 : ℂ) * z ^ 48 + (-2 : ℂ) * z ^ 49 + (4 : ℂ) * z ^ 50 + (-5 : ℂ) * z ^ 51) * h

private theorem moment4_5 (z : ℂ) (h : phi30 z = 0) :
    momentEntry z 4 5 = 15 * (gram 4 5 : ℂ) := by
  simp [momentEntry, weight, weightCoeff, powerMode, inverseMode, exponent,
    gram, Fin.sum_univ_succ]
  unfold phi30 at h
  linear_combination ((15 : ℂ) * z ^ 0 + (-15 : ℂ) * z ^ 1 + (15 : ℂ) * z ^ 2 + (15 : ℂ) * z ^ 5 + (-15 : ℂ) * z ^ 6 + (18 : ℂ) * z ^ 7 + (-3 : ℂ) * z ^ 8 + (2 : ℂ) * z ^ 9 + (1 : ℂ) * z ^ 10 + (-1 : ℂ) * z ^ 11 + (3 : ℂ) * z ^ 12 + (-1 : ℂ) * z ^ 14 + (-11 : ℂ) * z ^ 15 + (15 : ℂ) * z ^ 16 + (-16 : ℂ) * z ^ 17 + (2 : ℂ) * z ^ 18 + (2 : ℂ) * z ^ 19 + (-17 : ℂ) * z ^ 20 + (18 : ℂ) * z ^ 21 + (-17 : ℂ) * z ^ 22 + (4 : ℂ) * z ^ 24 + (-3 : ℂ) * z ^ 26 + (5 : ℂ) * z ^ 27 + (-2 : ℂ) * z ^ 28 + (5 : ℂ) * z ^ 29 + (2 : ℂ) * z ^ 30 + (-3 : ℂ) * z ^ 31 + (9 : ℂ) * z ^ 32 + (-3 : ℂ) * z ^ 33 + (7 : ℂ) * z ^ 34 + (-4 : ℂ) * z ^ 36 + (10 : ℂ) * z ^ 37 + (-4 : ℂ) * z ^ 38 + (1 : ℂ) * z ^ 39 + (-1 : ℂ) * z ^ 40 + (2 : ℂ) * z ^ 41 + (-4 : ℂ) * z ^ 42 + (4 : ℂ) * z ^ 43 + (-7 : ℂ) * z ^ 44 + (-2 : ℂ) * z ^ 45 + (8 : ℂ) * z ^ 46 + (-12 : ℂ) * z ^ 47 + (4 : ℂ) * z ^ 48 + (-3 : ℂ) * z ^ 49 + (-3 : ℂ) * z ^ 50 + (6 : ℂ) * z ^ 51 + (-7 : ℂ) * z ^ 52 + (2 : ℂ) * z ^ 53 + (-2 : ℂ) * z ^ 54 + (8 : ℂ) * z ^ 55 + (-6 : ℂ) * z ^ 56 + (3 : ℂ) * z ^ 57 + (4 : ℂ) * z ^ 58 + (-3 : ℂ) * z ^ 59 + (1 : ℂ) * z ^ 60 + (-2 : ℂ) * z ^ 62 + (2 : ℂ) * z ^ 63 + (-1 : ℂ) * z ^ 64 + (-1 : ℂ) * z ^ 65 + (1 : ℂ) * z ^ 67 + (-1 : ℂ) * z ^ 68 + (-1 : ℂ) * z ^ 71 + (1 : ℂ) * z ^ 72 + (-1 : ℂ) * z ^ 73) * h

private theorem moment4_6 (z : ℂ) (h : phi30 z = 0) :
    momentEntry z 4 6 = 15 * (gram 4 6 : ℂ) := by
  simp [momentEntry, weight, weightCoeff, powerMode, inverseMode, exponent,
    gram, Fin.sum_univ_succ]
  unfold phi30 at h
  linear_combination ((3 : ℂ) * z ^ 14 + (-3 : ℂ) * z ^ 15 + (2 : ℂ) * z ^ 16 + (1 : ℂ) * z ^ 17 + (-1 : ℂ) * z ^ 18 + (3 : ℂ) * z ^ 19 + (-3 : ℂ) * z ^ 20 + (2 : ℂ) * z ^ 21 + (4 : ℂ) * z ^ 22 + (-3 : ℂ) * z ^ 23 + (2 : ℂ) * z ^ 24 + (-1 : ℂ) * z ^ 25 + (5 : ℂ) * z ^ 26 + (-1 : ℂ) * z ^ 27 + (3 : ℂ) * z ^ 28 + (-6 : ℂ) * z ^ 29 + (8 : ℂ) * z ^ 30 + (1 : ℂ) * z ^ 31 + (-2 : ℂ) * z ^ 32 + (4 : ℂ) * z ^ 33 + (-1 : ℂ) * z ^ 34 + (6 : ℂ) * z ^ 36 + (-10 : ℂ) * z ^ 37 + (8 : ℂ) * z ^ 38 + (-6 : ℂ) * z ^ 40 + (5 : ℂ) * z ^ 41 + (-6 : ℂ) * z ^ 42 + (5 : ℂ) * z ^ 44 + (-10 : ℂ) * z ^ 45 + (6 : ℂ) * z ^ 46 + (-3 : ℂ) * z ^ 47 + (-1 : ℂ) * z ^ 48 + (1 : ℂ) * z ^ 49 + (-2 : ℂ) * z ^ 50 + (1 : ℂ) * z ^ 51 + (2 : ℂ) * z ^ 52 + (-3 : ℂ) * z ^ 53 + (-1 : ℂ) * z ^ 55 + (2 : ℂ) * z ^ 56 + (-1 : ℂ) * z ^ 57 + (-1 : ℂ) * z ^ 58 + (1 : ℂ) * z ^ 60 + (-1 : ℂ) * z ^ 61 + (-1 : ℂ) * z ^ 64 + (1 : ℂ) * z ^ 65 + (-1 : ℂ) * z ^ 66) * h

private theorem moment4_7 (z : ℂ) (h : phi30 z = 0) :
    momentEntry z 4 7 = 15 * (gram 4 7 : ℂ) := by
  simp [momentEntry, weight, weightCoeff, powerMode, inverseMode, exponent,
    gram, Fin.sum_univ_succ]
  unfold phi30 at h
  linear_combination ((-15 : ℂ) * z ^ 0 + (15 : ℂ) * z ^ 1 + (-15 : ℂ) * z ^ 2 + (-15 : ℂ) * z ^ 5 + (15 : ℂ) * z ^ 6 + (-15 : ℂ) * z ^ 7 + (3 : ℂ) * z ^ 9 + (-3 : ℂ) * z ^ 10 + (3 : ℂ) * z ^ 11 + (3 : ℂ) * z ^ 14 + (12 : ℂ) * z ^ 15 + (-12 : ℂ) * z ^ 16 + (14 : ℂ) * z ^ 17 + (1 : ℂ) * z ^ 18 + (-1 : ℂ) * z ^ 19 + (15 : ℂ) * z ^ 20 + (-10 : ℂ) * z ^ 21 + (9 : ℂ) * z ^ 22 + (5 : ℂ) * z ^ 23 + (-3 : ℂ) * z ^ 24 + (2 : ℂ) * z ^ 25 + (-1 : ℂ) * z ^ 26 + (4 : ℂ) * z ^ 27 + (-8 : ℂ) * z ^ 28 + (7 : ℂ) * z ^ 29 + (-12 : ℂ) * z ^ 30 + (4 : ℂ) * z ^ 31 + (-1 : ℂ) * z ^ 32 + (-3 : ℂ) * z ^ 33 + (-2 : ℂ) * z ^ 34 + (-3 : ℂ) * z ^ 35 + (4 : ℂ) * z ^ 36 + (-5 : ℂ) * z ^ 37 + (1 : ℂ) * z ^ 38 + (4 : ℂ) * z ^ 41 + (-3 : ℂ) * z ^ 42 + (3 : ℂ) * z ^ 43 + (-2 : ℂ) * z ^ 44 + (7 : ℂ) * z ^ 45 + (-8 : ℂ) * z ^ 46 + (6 : ℂ) * z ^ 47 + (-2 : ℂ) * z ^ 48 + (-3 : ℂ) * z ^ 49 + (8 : ℂ) * z ^ 50 + (-8 : ℂ) * z ^ 51 + (4 : ℂ) * z ^ 53 + (-5 : ℂ) * z ^ 54 + (1 : ℂ) * z ^ 55 + (-1 : ℂ) * z ^ 56 + (-1 : ℂ) * z ^ 57 + (2 : ℂ) * z ^ 59 + (-3 : ℂ) * z ^ 60 + (2 : ℂ) * z ^ 61 + (-1 : ℂ) * z ^ 63 + (1 : ℂ) * z ^ 64 + (-1 : ℂ) * z ^ 65) * h

private theorem moment5_0 (z : ℂ) (h : phi30 z = 0) :
    momentEntry z 5 0 = 15 * (gram 5 0 : ℂ) := by
  simp [momentEntry, weight, weightCoeff, powerMode, inverseMode, exponent,
    gram, Fin.sum_univ_succ]
  unfold phi30 at h
  linear_combination ((-15 : ℂ) * z ^ 0 + (15 : ℂ) * z ^ 1 + (-15 : ℂ) * z ^ 2 + (-3 : ℂ) * z ^ 5 + (-2 : ℂ) * z ^ 6 + (2 : ℂ) * z ^ 7 + (-4 : ℂ) * z ^ 8 + (-2 : ℂ) * z ^ 9 + (18 : ℂ) * z ^ 10 + (-20 : ℂ) * z ^ 11 + (14 : ℂ) * z ^ 12 + (3 : ℂ) * z ^ 13 + (-6 : ℂ) * z ^ 14 + (20 : ℂ) * z ^ 15 + (-17 : ℂ) * z ^ 16 + (14 : ℂ) * z ^ 17 + (3 : ℂ) * z ^ 19 + (-3 : ℂ) * z ^ 20 + (2 : ℂ) * z ^ 21 + (1 : ℂ) * z ^ 22 + (-2 : ℂ) * z ^ 23 + (2 : ℂ) * z ^ 24 + (-4 : ℂ) * z ^ 25 + (3 : ℂ) * z ^ 26 + (-4 : ℂ) * z ^ 27 + (2 : ℂ) * z ^ 28 + (-2 : ℂ) * z ^ 29 + (-2 : ℂ) * z ^ 30 + (5 : ℂ) * z ^ 31 + (-6 : ℂ) * z ^ 32 + (3 : ℂ) * z ^ 33 + (-1 : ℂ) * z ^ 35 + (-2 : ℂ) * z ^ 36 + (5 : ℂ) * z ^ 37 + (-6 : ℂ) * z ^ 38 + (3 : ℂ) * z ^ 39 + (2 : ℂ) * z ^ 40 + (-8 : ℂ) * z ^ 41 + (6 : ℂ) * z ^ 42 + (-2 : ℂ) * z ^ 43 + (-4 : ℂ) * z ^ 44 + (5 : ℂ) * z ^ 45 + (-5 : ℂ) * z ^ 46) * h

private theorem moment5_1 (z : ℂ) (h : phi30 z = 0) :
    momentEntry z 5 1 = 15 * (gram 5 1 : ℂ) := by
  simp [momentEntry, weight, weightCoeff, powerMode, inverseMode, exponent,
    gram, Fin.sum_univ_succ]
  unfold phi30 at h
  linear_combination ((15 : ℂ) * z ^ 0 + (-15 : ℂ) * z ^ 1 + (15 : ℂ) * z ^ 2 + (15 : ℂ) * z ^ 5 + (-15 : ℂ) * z ^ 6 + (15 : ℂ) * z ^ 7 + (-15 : ℂ) * z ^ 15 + (18 : ℂ) * z ^ 16 + (-18 : ℂ) * z ^ 17 + (3 : ℂ) * z ^ 18 + (-15 : ℂ) * z ^ 20 + (19 : ℂ) * z ^ 21 + (-16 : ℂ) * z ^ 22 + (-1 : ℂ) * z ^ 23 + (5 : ℂ) * z ^ 24 + (-2 : ℂ) * z ^ 25 + (4 : ℂ) * z ^ 26 + (1 : ℂ) * z ^ 28 + (1 : ℂ) * z ^ 29 + (18 : ℂ) * z ^ 30 + (-16 : ℂ) * z ^ 31 + (17 : ℂ) * z ^ 32 + (2 : ℂ) * z ^ 33 + (-1 : ℂ) * z ^ 34 + (7 : ℂ) * z ^ 35 + (-6 : ℂ) * z ^ 36 + (6 : ℂ) * z ^ 37 + (2 : ℂ) * z ^ 38 + (-2 : ℂ) * z ^ 39 + (-2 : ℂ) * z ^ 40 + (2 : ℂ) * z ^ 41 + (-2 : ℂ) * z ^ 42 + (-2 : ℂ) * z ^ 43 + (2 : ℂ) * z ^ 44 + (-12 : ℂ) * z ^ 45 + (9 : ℂ) * z ^ 46 + (-8 : ℂ) * z ^ 47 + (-4 : ℂ) * z ^ 48 + (2 : ℂ) * z ^ 49 + (-1 : ℂ) * z ^ 50 + (-1 : ℂ) * z ^ 51 + (1 : ℂ) * z ^ 53 + (-2 : ℂ) * z ^ 54 + (1 : ℂ) * z ^ 56 + (-2 : ℂ) * z ^ 57 + (2 : ℂ) * z ^ 58 + (-1 : ℂ) * z ^ 59 + (-1 : ℂ) * z ^ 60 + (1 : ℂ) * z ^ 61) * h

private theorem moment5_2 (z : ℂ) (h : phi30 z = 0) :
    momentEntry z 5 2 = 15 * (gram 5 2 : ℂ) := by
  simp [momentEntry, weight, weightCoeff, powerMode, inverseMode, exponent,
    gram, Fin.sum_univ_succ]
  unfold phi30 at h
  linear_combination ((-15 : ℂ) * z ^ 0 + (15 : ℂ) * z ^ 1 + (-15 : ℂ) * z ^ 2 + (-15 : ℂ) * z ^ 5 + (15 : ℂ) * z ^ 6 + (-15 : ℂ) * z ^ 7 + (3 : ℂ) * z ^ 9 + (-5 : ℂ) * z ^ 10 + (5 : ℂ) * z ^ 11 + (-2 : ℂ) * z ^ 12 + (4 : ℂ) * z ^ 14 + (9 : ℂ) * z ^ 15 + (-9 : ℂ) * z ^ 16 + (13 : ℂ) * z ^ 17 + (1 : ℂ) * z ^ 18 + (15 : ℂ) * z ^ 20 + (-11 : ℂ) * z ^ 21 + (9 : ℂ) * z ^ 22 + (7 : ℂ) * z ^ 23 + (-7 : ℂ) * z ^ 24 + (6 : ℂ) * z ^ 25 + (-1 : ℂ) * z ^ 26 + (3 : ℂ) * z ^ 27 + (-4 : ℂ) * z ^ 28 + (4 : ℂ) * z ^ 29 + (-12 : ℂ) * z ^ 30 + (9 : ℂ) * z ^ 31 + (-4 : ℂ) * z ^ 32 + (-5 : ℂ) * z ^ 33 + (1 : ℂ) * z ^ 34 + (-7 : ℂ) * z ^ 35 + (9 : ℂ) * z ^ 36 + (-10 : ℂ) * z ^ 37 + (3 : ℂ) * z ^ 38 + (2 : ℂ) * z ^ 39 + (-7 : ℂ) * z ^ 40 + (12 : ℂ) * z ^ 41 + (-10 : ℂ) * z ^ 42 + (5 : ℂ) * z ^ 43 + (2 : ℂ) * z ^ 45 + (-3 : ℂ) * z ^ 46 + (2 : ℂ) * z ^ 47 + (1 : ℂ) * z ^ 48 + (-5 : ℂ) * z ^ 49 + (5 : ℂ) * z ^ 50 + (-3 : ℂ) * z ^ 51 + (1 : ℂ) * z ^ 53 + (-1 : ℂ) * z ^ 54 + (-1 : ℂ) * z ^ 56 + (3 : ℂ) * z ^ 57 + (-4 : ℂ) * z ^ 58 + (4 : ℂ) * z ^ 59 + (-3 : ℂ) * z ^ 60 + (1 : ℂ) * z ^ 61 + (1 : ℂ) * z ^ 64 + (-2 : ℂ) * z ^ 65 + (3 : ℂ) * z ^ 66 + (-3 : ℂ) * z ^ 67 + (1 : ℂ) * z ^ 68 + (-2 : ℂ) * z ^ 70 + (2 : ℂ) * z ^ 71 + (-2 : ℂ) * z ^ 72) * h

private theorem moment5_3 (z : ℂ) (h : phi30 z = 0) :
    momentEntry z 5 3 = 15 * (gram 5 3 : ℂ) := by
  simp [momentEntry, weight, weightCoeff, powerMode, inverseMode, exponent,
    gram, Fin.sum_univ_succ]
  unfold phi30 at h
  linear_combination ((3 : ℂ) * z ^ 8 + (-3 : ℂ) * z ^ 9 + (3 : ℂ) * z ^ 10 + (4 : ℂ) * z ^ 13 + (-1 : ℂ) * z ^ 14 + (1 : ℂ) * z ^ 15 + (3 : ℂ) * z ^ 16 + (1 : ℂ) * z ^ 18 + (3 : ℂ) * z ^ 19 + (-3 : ℂ) * z ^ 20 + (-1 : ℂ) * z ^ 21 + (5 : ℂ) * z ^ 22 + (-8 : ℂ) * z ^ 23 + (3 : ℂ) * z ^ 24 + (-3 : ℂ) * z ^ 25 + (-5 : ℂ) * z ^ 27 + (4 : ℂ) * z ^ 28 + (-8 : ℂ) * z ^ 29 + (3 : ℂ) * z ^ 30 + (2 : ℂ) * z ^ 31 + (-6 : ℂ) * z ^ 32 + (3 : ℂ) * z ^ 33 + (2 : ℂ) * z ^ 34 + (2 : ℂ) * z ^ 35 + (5 : ℂ) * z ^ 37 + (-1 : ℂ) * z ^ 38 + (4 : ℂ) * z ^ 39 + (6 : ℂ) * z ^ 40 + (-7 : ℂ) * z ^ 41 + (9 : ℂ) * z ^ 42 + (-2 : ℂ) * z ^ 43 + (2 : ℂ) * z ^ 44 + (2 : ℂ) * z ^ 45 + (-1 : ℂ) * z ^ 47 + (2 : ℂ) * z ^ 48 + (-6 : ℂ) * z ^ 50 + (2 : ℂ) * z ^ 51 + (-5 : ℂ) * z ^ 53 + (1 : ℂ) * z ^ 54 + (-2 : ℂ) * z ^ 55 + (-3 : ℂ) * z ^ 56 + (-5 : ℂ) * z ^ 59 + (5 : ℂ) * z ^ 60 + (-4 : ℂ) * z ^ 61 + (1 : ℂ) * z ^ 64 + (1 : ℂ) * z ^ 67 + (-1 : ℂ) * z ^ 68 + (1 : ℂ) * z ^ 69) * h

private theorem moment5_4 (z : ℂ) (h : phi30 z = 0) :
    momentEntry z 5 4 = 15 * (gram 5 4 : ℂ) := by
  simp [momentEntry, weight, weightCoeff, powerMode, inverseMode, exponent,
    gram, Fin.sum_univ_succ]
  unfold phi30 at h
  linear_combination ((15 : ℂ) * z ^ 0 + (-15 : ℂ) * z ^ 1 + (15 : ℂ) * z ^ 2 + (15 : ℂ) * z ^ 5 + (-15 : ℂ) * z ^ 6 + (18 : ℂ) * z ^ 7 + (-3 : ℂ) * z ^ 8 + (3 : ℂ) * z ^ 9 + (4 : ℂ) * z ^ 12 + (-1 : ℂ) * z ^ 13 + (-4 : ℂ) * z ^ 14 + (-7 : ℂ) * z ^ 15 + (10 : ℂ) * z ^ 16 + (-14 : ℂ) * z ^ 17 + (3 : ℂ) * z ^ 18 + (-3 : ℂ) * z ^ 19 + (-11 : ℂ) * z ^ 20 + (15 : ℂ) * z ^ 21 + (-17 : ℂ) * z ^ 22 + (3 : ℂ) * z ^ 23 + (3 : ℂ) * z ^ 24 + (-5 : ℂ) * z ^ 25 + (1 : ℂ) * z ^ 26 + (2 : ℂ) * z ^ 27 + (-4 : ℂ) * z ^ 28 + (8 : ℂ) * z ^ 29 + (4 : ℂ) * z ^ 30 + (-6 : ℂ) * z ^ 31 + (9 : ℂ) * z ^ 32 + (3 : ℂ) * z ^ 33 + (1 : ℂ) * z ^ 34 + (4 : ℂ) * z ^ 35 + (-1 : ℂ) * z ^ 36 + (4 : ℂ) * z ^ 37 + (1 : ℂ) * z ^ 38 + (-5 : ℂ) * z ^ 40 + (8 : ℂ) * z ^ 41 + (-8 : ℂ) * z ^ 42 + (3 : ℂ) * z ^ 43 + (-2 : ℂ) * z ^ 44 + (-8 : ℂ) * z ^ 45 + (11 : ℂ) * z ^ 46 + (-8 : ℂ) * z ^ 47 + (-2 : ℂ) * z ^ 48 + (3 : ℂ) * z ^ 49 + (-3 : ℂ) * z ^ 50 + (3 : ℂ) * z ^ 51 + (-5 : ℂ) * z ^ 52 + (5 : ℂ) * z ^ 53 + (-4 : ℂ) * z ^ 54 + (5 : ℂ) * z ^ 55 + (-2 : ℂ) * z ^ 56 + (-2 : ℂ) * z ^ 57 + (3 : ℂ) * z ^ 58 + (1 : ℂ) * z ^ 60 + (-3 : ℂ) * z ^ 61 + (4 : ℂ) * z ^ 62 + (-3 : ℂ) * z ^ 63 + (1 : ℂ) * z ^ 65 + (-5 : ℂ) * z ^ 66 + (5 : ℂ) * z ^ 67 + (-4 : ℂ) * z ^ 68 + (-1 : ℂ) * z ^ 69 + (1 : ℂ) * z ^ 70) * h

private theorem moment5_5 (z : ℂ) (h : phi30 z = 0) :
    momentEntry z 5 5 = 15 * (gram 5 5 : ℂ) := by
  simp [momentEntry, weight, weightCoeff, powerMode, inverseMode, exponent,
    gram, Fin.sum_univ_succ]
  unfold phi30 at h
  linear_combination ((-30 : ℂ) * z ^ 0 + (30 : ℂ) * z ^ 1 + (-30 : ℂ) * z ^ 2 + (-30 : ℂ) * z ^ 5 + (30 : ℂ) * z ^ 6 + (-30 : ℂ) * z ^ 7 + (30 : ℂ) * z ^ 15 + (-30 : ℂ) * z ^ 16 + (30 : ℂ) * z ^ 17 + (30 : ℂ) * z ^ 20 + (-30 : ℂ) * z ^ 21 + (30 : ℂ) * z ^ 22 + (-6 : ℂ) * z ^ 30 + (1 : ℂ) * z ^ 31 + (-2 : ℂ) * z ^ 32 + (-2 : ℂ) * z ^ 33 + (-4 : ℂ) * z ^ 34 + (1 : ℂ) * z ^ 35 + (-7 : ℂ) * z ^ 37 + (6 : ℂ) * z ^ 38 + (-6 : ℂ) * z ^ 39 + (4 : ℂ) * z ^ 40 + (-4 : ℂ) * z ^ 41 + (4 : ℂ) * z ^ 42 + (-6 : ℂ) * z ^ 43 + (6 : ℂ) * z ^ 44 + (-1 : ℂ) * z ^ 45 + (-6 : ℂ) * z ^ 46 + (7 : ℂ) * z ^ 47 + (-4 : ℂ) * z ^ 48 + (-2 : ℂ) * z ^ 49 + (4 : ℂ) * z ^ 50 + (-5 : ℂ) * z ^ 51) * h

private theorem moment5_6 (z : ℂ) (h : phi30 z = 0) :
    momentEntry z 5 6 = 15 * (gram 5 6 : ℂ) := by
  simp [momentEntry, weight, weightCoeff, powerMode, inverseMode, exponent,
    gram, Fin.sum_univ_succ]
  unfold phi30 at h
  linear_combination ((15 : ℂ) * z ^ 0 + (-15 : ℂ) * z ^ 1 + (15 : ℂ) * z ^ 2 + (15 : ℂ) * z ^ 5 + (-15 : ℂ) * z ^ 6 + (15 : ℂ) * z ^ 7 + (3 : ℂ) * z ^ 11 + (-3 : ℂ) * z ^ 12 + (3 : ℂ) * z ^ 13 + (-15 : ℂ) * z ^ 15 + (19 : ℂ) * z ^ 16 + (-16 : ℂ) * z ^ 17 + (-1 : ℂ) * z ^ 18 + (5 : ℂ) * z ^ 19 + (-17 : ℂ) * z ^ 20 + (16 : ℂ) * z ^ 21 + (-12 : ℂ) * z ^ 22 + (-2 : ℂ) * z ^ 23 + (1 : ℂ) * z ^ 24 + (3 : ℂ) * z ^ 25 + (-4 : ℂ) * z ^ 26 + (2 : ℂ) * z ^ 27 + (2 : ℂ) * z ^ 28 + (-3 : ℂ) * z ^ 29 + (6 : ℂ) * z ^ 30 + (-2 : ℂ) * z ^ 31 + (5 : ℂ) * z ^ 33 + (-1 : ℂ) * z ^ 34 + (9 : ℂ) * z ^ 35 + (-7 : ℂ) * z ^ 36 + (11 : ℂ) * z ^ 37 + (-1 : ℂ) * z ^ 38 + (2 : ℂ) * z ^ 39 + (6 : ℂ) * z ^ 40 + (-7 : ℂ) * z ^ 41 + (9 : ℂ) * z ^ 42 + (-1 : ℂ) * z ^ 43 + (-1 : ℂ) * z ^ 44 + (-1 : ℂ) * z ^ 45 + (2 : ℂ) * z ^ 46 + (-3 : ℂ) * z ^ 47 + (-1 : ℂ) * z ^ 48 + (2 : ℂ) * z ^ 49 + (-12 : ℂ) * z ^ 50 + (10 : ℂ) * z ^ 51 + (-9 : ℂ) * z ^ 52 + (-3 : ℂ) * z ^ 53 + (2 : ℂ) * z ^ 54 + (-1 : ℂ) * z ^ 55 + (-1 : ℂ) * z ^ 56 + (1 : ℂ) * z ^ 58 + (-2 : ℂ) * z ^ 59 + (1 : ℂ) * z ^ 61 + (-2 : ℂ) * z ^ 62 + (2 : ℂ) * z ^ 63 + (-1 : ℂ) * z ^ 64 + (-1 : ℂ) * z ^ 65 + (1 : ℂ) * z ^ 66) * h

private theorem moment5_7 (z : ℂ) (h : phi30 z = 0) :
    momentEntry z 5 7 = 15 * (gram 5 7 : ℂ) := by
  simp [momentEntry, weight, weightCoeff, powerMode, inverseMode, exponent,
    gram, Fin.sum_univ_succ]
  unfold phi30 at h
  linear_combination ((3 : ℂ) * z ^ 16 + (-3 : ℂ) * z ^ 17 + (3 : ℂ) * z ^ 18 + (4 : ℂ) * z ^ 21 + (-1 : ℂ) * z ^ 22 + (-2 : ℂ) * z ^ 23 + (6 : ℂ) * z ^ 24 + (-3 : ℂ) * z ^ 25 + (4 : ℂ) * z ^ 26 + (2 : ℂ) * z ^ 28 + (-1 : ℂ) * z ^ 29 + (5 : ℂ) * z ^ 30 + (-2 : ℂ) * z ^ 31 + (2 : ℂ) * z ^ 32 + (4 : ℂ) * z ^ 33 + (-2 : ℂ) * z ^ 34 + (-3 : ℂ) * z ^ 35 + (6 : ℂ) * z ^ 36 + (-5 : ℂ) * z ^ 37 + (5 : ℂ) * z ^ 38 + (-3 : ℂ) * z ^ 39 + (-5 : ℂ) * z ^ 40 + (7 : ℂ) * z ^ 41 + (-5 : ℂ) * z ^ 42 + (-3 : ℂ) * z ^ 43 + (5 : ℂ) * z ^ 44 + (-8 : ℂ) * z ^ 45 + (6 : ℂ) * z ^ 46 + (-3 : ℂ) * z ^ 47 + (-5 : ℂ) * z ^ 48 + (4 : ℂ) * z ^ 49 + (-1 : ℂ) * z ^ 50 + (-2 : ℂ) * z ^ 51 + (2 : ℂ) * z ^ 52 + (-1 : ℂ) * z ^ 53 + (-1 : ℂ) * z ^ 54 + (1 : ℂ) * z ^ 56 + (-3 : ℂ) * z ^ 57 + (3 : ℂ) * z ^ 58 + (-2 : ℂ) * z ^ 59 + (-1 : ℂ) * z ^ 60 + (1 : ℂ) * z ^ 61) * h

private theorem moment6_0 (z : ℂ) (h : phi30 z = 0) :
    momentEntry z 6 0 = 15 * (gram 6 0 : ℂ) := by
  simp [momentEntry, weight, weightCoeff, powerMode, inverseMode, exponent,
    gram, Fin.sum_univ_succ]
  unfold phi30 at h
  linear_combination ((6 : ℂ) * z ^ 6 + (-9 : ℂ) * z ^ 7 + (9 : ℂ) * z ^ 8 + (-1 : ℂ) * z ^ 9 + (-3 : ℂ) * z ^ 10 + (10 : ℂ) * z ^ 11 + (-1 : ℂ) * z ^ 12 + (-2 : ℂ) * z ^ 13 + (11 : ℂ) * z ^ 14 + (-5 : ℂ) * z ^ 15 + (4 : ℂ) * z ^ 16 + (6 : ℂ) * z ^ 17 + (-3 : ℂ) * z ^ 18 + (-1 : ℂ) * z ^ 19 + (6 : ℂ) * z ^ 20 + (-8 : ℂ) * z ^ 21 + (4 : ℂ) * z ^ 22 + (-2 : ℂ) * z ^ 23 + (-1 : ℂ) * z ^ 24 + (-2 : ℂ) * z ^ 26 + (-1 : ℂ) * z ^ 28 + (-2 : ℂ) * z ^ 29 + (-2 : ℂ) * z ^ 30 + (-2 : ℂ) * z ^ 31 + (-1 : ℂ) * z ^ 33 + (-3 : ℂ) * z ^ 34 + (4 : ℂ) * z ^ 36 + (-5 : ℂ) * z ^ 37 + (5 : ℂ) * z ^ 38 + (-2 : ℂ) * z ^ 39 + (-1 : ℂ) * z ^ 40 + (4 : ℂ) * z ^ 41 + (-3 : ℂ) * z ^ 42 + (-1 : ℂ) * z ^ 43 + (3 : ℂ) * z ^ 44 + (-3 : ℂ) * z ^ 45) * h

private theorem moment6_1 (z : ℂ) (h : phi30 z = 0) :
    momentEntry z 6 1 = 15 * (gram 6 1 : ℂ) := by
  simp [momentEntry, weight, weightCoeff, powerMode, inverseMode, exponent,
    gram, Fin.sum_univ_succ]
  unfold phi30 at h
  linear_combination ((-15 : ℂ) * z ^ 0 + (15 : ℂ) * z ^ 1 + (-15 : ℂ) * z ^ 2 + (-15 : ℂ) * z ^ 5 + (15 : ℂ) * z ^ 6 + (-15 : ℂ) * z ^ 7 + (15 : ℂ) * z ^ 15 + (-15 : ℂ) * z ^ 16 + (15 : ℂ) * z ^ 17 + (15 : ℂ) * z ^ 20 + (-15 : ℂ) * z ^ 21 + (15 : ℂ) * z ^ 22 + (12 : ℂ) * z ^ 25 + (-12 : ℂ) * z ^ 26 + (11 : ℂ) * z ^ 27 + (2 : ℂ) * z ^ 28 + (-2 : ℂ) * z ^ 29 + (-2 : ℂ) * z ^ 30 + (5 : ℂ) * z ^ 31 + (-6 : ℂ) * z ^ 32 + (3 : ℂ) * z ^ 33 + (-4 : ℂ) * z ^ 35 + (-4 : ℂ) * z ^ 36 + (7 : ℂ) * z ^ 37 + (-10 : ℂ) * z ^ 38 + (1 : ℂ) * z ^ 39 + (5 : ℂ) * z ^ 40 + (-13 : ℂ) * z ^ 41 + (5 : ℂ) * z ^ 42 + (1 : ℂ) * z ^ 43 + (-10 : ℂ) * z ^ 44 + (10 : ℂ) * z ^ 45 + (-7 : ℂ) * z ^ 46 + (-1 : ℂ) * z ^ 47 + (3 : ℂ) * z ^ 49 + (-3 : ℂ) * z ^ 50 + (2 : ℂ) * z ^ 51 + (1 : ℂ) * z ^ 52 + (-2 : ℂ) * z ^ 53 + (2 : ℂ) * z ^ 54 + (-1 : ℂ) * z ^ 55) * h

private theorem moment6_2 (z : ℂ) (h : phi30 z = 0) :
    momentEntry z 6 2 = 15 * (gram 6 2 : ℂ) := by
  simp [momentEntry, weight, weightCoeff, powerMode, inverseMode, exponent,
    gram, Fin.sum_univ_succ]
  unfold phi30 at h
  linear_combination ((15 : ℂ) * z ^ 0 + (-15 : ℂ) * z ^ 1 + (15 : ℂ) * z ^ 2 + (15 : ℂ) * z ^ 5 + (-15 : ℂ) * z ^ 6 + (15 : ℂ) * z ^ 7 + (3 : ℂ) * z ^ 14 + (-18 : ℂ) * z ^ 15 + (18 : ℂ) * z ^ 16 + (-14 : ℂ) * z ^ 17 + (-1 : ℂ) * z ^ 18 + (4 : ℂ) * z ^ 19 + (-16 : ℂ) * z ^ 20 + (16 : ℂ) * z ^ 21 + (-9 : ℂ) * z ^ 22 + (-6 : ℂ) * z ^ 23 + (6 : ℂ) * z ^ 24 + (-3 : ℂ) * z ^ 25 + (4 : ℂ) * z ^ 26 + (-1 : ℂ) * z ^ 28 + (1 : ℂ) * z ^ 29 + (15 : ℂ) * z ^ 30 + (-13 : ℂ) * z ^ 31 + (13 : ℂ) * z ^ 32 + (2 : ℂ) * z ^ 33 + (-1 : ℂ) * z ^ 34 + (8 : ℂ) * z ^ 35 + (-6 : ℂ) * z ^ 36 + (5 : ℂ) * z ^ 37 + (4 : ℂ) * z ^ 38 + (-1 : ℂ) * z ^ 39 + (-1 : ℂ) * z ^ 40 + (2 : ℂ) * z ^ 41 + (-1 : ℂ) * z ^ 42 + (-1 : ℂ) * z ^ 43 + (1 : ℂ) * z ^ 44 + (-10 : ℂ) * z ^ 45 + (9 : ℂ) * z ^ 46 + (-10 : ℂ) * z ^ 47 + (-1 : ℂ) * z ^ 48 + (-1 : ℂ) * z ^ 49 + (-2 : ℂ) * z ^ 50 + (2 : ℂ) * z ^ 51 + (-6 : ℂ) * z ^ 52 + (4 : ℂ) * z ^ 53 + (-4 : ℂ) * z ^ 54 + (1 : ℂ) * z ^ 56 + (-3 : ℂ) * z ^ 57 + (3 : ℂ) * z ^ 58 + (-3 : ℂ) * z ^ 59 + (3 : ℂ) * z ^ 60 + (-2 : ℂ) * z ^ 61 + (2 : ℂ) * z ^ 62 + (1 : ℂ) * z ^ 63 + (-1 : ℂ) * z ^ 64 + (1 : ℂ) * z ^ 65) * h

private theorem moment6_3 (z : ℂ) (h : phi30 z = 0) :
    momentEntry z 6 3 = 15 * (gram 6 3 : ℂ) := by
  simp [momentEntry, weight, weightCoeff, powerMode, inverseMode, exponent,
    gram, Fin.sum_univ_succ]
  unfold phi30 at h
  linear_combination ((-15 : ℂ) * z ^ 0 + (15 : ℂ) * z ^ 1 + (-15 : ℂ) * z ^ 2 + (-15 : ℂ) * z ^ 5 + (15 : ℂ) * z ^ 6 + (-15 : ℂ) * z ^ 7 + (15 : ℂ) * z ^ 15 + (-15 : ℂ) * z ^ 16 + (15 : ℂ) * z ^ 17 + (15 : ℂ) * z ^ 20 + (-9 : ℂ) * z ^ 21 + (9 : ℂ) * z ^ 22 + (6 : ℂ) * z ^ 23 + (7 : ℂ) * z ^ 26 + (-1 : ℂ) * z ^ 27 + (-2 : ℂ) * z ^ 28 + (8 : ℂ) * z ^ 29 + (-17 : ℂ) * z ^ 30 + (15 : ℂ) * z ^ 31 + (-9 : ℂ) * z ^ 32 + (1 : ℂ) * z ^ 33 + (-4 : ℂ) * z ^ 34 + (-4 : ℂ) * z ^ 35 + (7 : ℂ) * z ^ 36 + (-11 : ℂ) * z ^ 37 + (4 : ℂ) * z ^ 38 + (-1 : ℂ) * z ^ 39 + (-7 : ℂ) * z ^ 40 + (9 : ℂ) * z ^ 41 + (-7 : ℂ) * z ^ 42 + (-1 : ℂ) * z ^ 43 + (4 : ℂ) * z ^ 44 + (-2 : ℂ) * z ^ 45 + (-2 : ℂ) * z ^ 46 + (5 : ℂ) * z ^ 47 + (-4 : ℂ) * z ^ 48 + (1 : ℂ) * z ^ 49 + (-2 : ℂ) * z ^ 52 + (2 : ℂ) * z ^ 53 + (-2 : ℂ) * z ^ 54 + (-1 : ℂ) * z ^ 55 + (1 : ℂ) * z ^ 56) * h

private theorem moment6_4 (z : ℂ) (h : phi30 z = 0) :
    momentEntry z 6 4 = 15 * (gram 6 4 : ℂ) := by
  simp [momentEntry, weight, weightCoeff, powerMode, inverseMode, exponent,
    gram, Fin.sum_univ_succ]
  unfold phi30 at h
  linear_combination ((3 : ℂ) * z ^ 14 + (-3 : ℂ) * z ^ 15 + (3 : ℂ) * z ^ 16 + (4 : ℂ) * z ^ 19 + (-4 : ℂ) * z ^ 20 + (1 : ℂ) * z ^ 21 + (6 : ℂ) * z ^ 22 + (-6 : ℂ) * z ^ 23 + (4 : ℂ) * z ^ 24 + (2 : ℂ) * z ^ 26 + (6 : ℂ) * z ^ 28 + (-7 : ℂ) * z ^ 29 + (9 : ℂ) * z ^ 30 + (2 : ℂ) * z ^ 31 + (-4 : ℂ) * z ^ 32 + (2 : ℂ) * z ^ 33 + (3 : ℂ) * z ^ 34 + (1 : ℂ) * z ^ 35 + (-2 : ℂ) * z ^ 36 + (2 : ℂ) * z ^ 37 + (-2 : ℂ) * z ^ 38 + (-1 : ℂ) * z ^ 39 + (4 : ℂ) * z ^ 40 + (-11 : ℂ) * z ^ 41 + (4 : ℂ) * z ^ 42 + (-1 : ℂ) * z ^ 43 + (-5 : ℂ) * z ^ 44 + (2 : ℂ) * z ^ 45 + (-2 : ℂ) * z ^ 46 + (-2 : ℂ) * z ^ 47 + (3 : ℂ) * z ^ 48 + (-1 : ℂ) * z ^ 49 + (-4 : ℂ) * z ^ 50 + (2 : ℂ) * z ^ 51 + (3 : ℂ) * z ^ 52 + (-4 : ℂ) * z ^ 53 + (3 : ℂ) * z ^ 54 + (-1 : ℂ) * z ^ 56 + (1 : ℂ) * z ^ 58 + (-3 : ℂ) * z ^ 59 + (3 : ℂ) * z ^ 60 + (-2 : ℂ) * z ^ 61 + (-1 : ℂ) * z ^ 62 + (1 : ℂ) * z ^ 63) * h

private theorem moment6_5 (z : ℂ) (h : phi30 z = 0) :
    momentEntry z 6 5 = 15 * (gram 6 5 : ℂ) := by
  simp [momentEntry, weight, weightCoeff, powerMode, inverseMode, exponent,
    gram, Fin.sum_univ_succ]
  unfold phi30 at h
  linear_combination ((15 : ℂ) * z ^ 0 + (-15 : ℂ) * z ^ 1 + (15 : ℂ) * z ^ 2 + (15 : ℂ) * z ^ 5 + (-15 : ℂ) * z ^ 6 + (15 : ℂ) * z ^ 7 + (3 : ℂ) * z ^ 11 + (-3 : ℂ) * z ^ 12 + (3 : ℂ) * z ^ 13 + (1 : ℂ) * z ^ 14 + (-16 : ℂ) * z ^ 15 + (19 : ℂ) * z ^ 16 + (-13 : ℂ) * z ^ 17 + (-2 : ℂ) * z ^ 18 + (6 : ℂ) * z ^ 19 + (-16 : ℂ) * z ^ 20 + (16 : ℂ) * z ^ 21 + (-13 : ℂ) * z ^ 22 + (1 : ℂ) * z ^ 23 + (-1 : ℂ) * z ^ 24 + (-3 : ℂ) * z ^ 27 + (1 : ℂ) * z ^ 28 + (9 : ℂ) * z ^ 30 + (-8 : ℂ) * z ^ 31 + (5 : ℂ) * z ^ 32 + (5 : ℂ) * z ^ 33 + (-5 : ℂ) * z ^ 34 + (12 : ℂ) * z ^ 35 + (-9 : ℂ) * z ^ 36 + (10 : ℂ) * z ^ 37 + (1 : ℂ) * z ^ 39 + (2 : ℂ) * z ^ 40 + (1 : ℂ) * z ^ 41 + (5 : ℂ) * z ^ 42 + (-2 : ℂ) * z ^ 43 + (-2 : ℂ) * z ^ 45 + (-5 : ℂ) * z ^ 48 + (2 : ℂ) * z ^ 49 + (-7 : ℂ) * z ^ 50 + (4 : ℂ) * z ^ 51 + (-6 : ℂ) * z ^ 52 + (1 : ℂ) * z ^ 54 + (-6 : ℂ) * z ^ 55 + (3 : ℂ) * z ^ 56 + (-3 : ℂ) * z ^ 57 + (-1 : ℂ) * z ^ 58 + (1 : ℂ) * z ^ 59 + (-1 : ℂ) * z ^ 60 + (1 : ℂ) * z ^ 61 + (-1 : ℂ) * z ^ 62 + (3 : ℂ) * z ^ 63 + (-2 : ℂ) * z ^ 64 + (2 : ℂ) * z ^ 65 + (1 : ℂ) * z ^ 66 + (-1 : ℂ) * z ^ 67 + (1 : ℂ) * z ^ 68) * h

private theorem moment6_6 (z : ℂ) (h : phi30 z = 0) :
    momentEntry z 6 6 = 15 * (gram 6 6 : ℂ) := by
  simp [momentEntry, weight, weightCoeff, powerMode, inverseMode, exponent,
    gram, Fin.sum_univ_succ]
  unfold phi30 at h
  linear_combination ((-30 : ℂ) * z ^ 0 + (30 : ℂ) * z ^ 1 + (-30 : ℂ) * z ^ 2 + (-30 : ℂ) * z ^ 5 + (30 : ℂ) * z ^ 6 + (-30 : ℂ) * z ^ 7 + (30 : ℂ) * z ^ 15 + (-30 : ℂ) * z ^ 16 + (30 : ℂ) * z ^ 17 + (30 : ℂ) * z ^ 20 + (-30 : ℂ) * z ^ 21 + (30 : ℂ) * z ^ 22 + (-6 : ℂ) * z ^ 30 + (1 : ℂ) * z ^ 31 + (-2 : ℂ) * z ^ 32 + (-2 : ℂ) * z ^ 33 + (-4 : ℂ) * z ^ 34 + (1 : ℂ) * z ^ 35 + (-7 : ℂ) * z ^ 37 + (6 : ℂ) * z ^ 38 + (-6 : ℂ) * z ^ 39 + (4 : ℂ) * z ^ 40 + (-4 : ℂ) * z ^ 41 + (4 : ℂ) * z ^ 42 + (-6 : ℂ) * z ^ 43 + (6 : ℂ) * z ^ 44 + (-1 : ℂ) * z ^ 45 + (-6 : ℂ) * z ^ 46 + (7 : ℂ) * z ^ 47 + (-4 : ℂ) * z ^ 48 + (-2 : ℂ) * z ^ 49 + (4 : ℂ) * z ^ 50 + (-5 : ℂ) * z ^ 51) * h

private theorem moment6_7 (z : ℂ) (h : phi30 z = 0) :
    momentEntry z 6 7 = 15 * (gram 6 7 : ℂ) := by
  simp [momentEntry, weight, weightCoeff, powerMode, inverseMode, exponent,
    gram, Fin.sum_univ_succ]
  unfold phi30 at h
  linear_combination ((15 : ℂ) * z ^ 0 + (-15 : ℂ) * z ^ 1 + (15 : ℂ) * z ^ 2 + (15 : ℂ) * z ^ 5 + (-15 : ℂ) * z ^ 6 + (15 : ℂ) * z ^ 7 + (3 : ℂ) * z ^ 13 + (-3 : ℂ) * z ^ 14 + (-12 : ℂ) * z ^ 15 + (15 : ℂ) * z ^ 16 + (-15 : ℂ) * z ^ 17 + (3 : ℂ) * z ^ 18 + (-15 : ℂ) * z ^ 20 + (17 : ℂ) * z ^ 21 + (-13 : ℂ) * z ^ 22 + (1 : ℂ) * z ^ 23 + (1 : ℂ) * z ^ 24 + (4 : ℂ) * z ^ 25 + (-2 : ℂ) * z ^ 26 + (6 : ℂ) * z ^ 27 + (-1 : ℂ) * z ^ 28 + (3 : ℂ) * z ^ 29 + (5 : ℂ) * z ^ 30 + (-1 : ℂ) * z ^ 31 + (5 : ℂ) * z ^ 32 + (-2 : ℂ) * z ^ 33 + (7 : ℂ) * z ^ 34 + (1 : ℂ) * z ^ 35 + (-5 : ℂ) * z ^ 36 + (10 : ℂ) * z ^ 37 + (-7 : ℂ) * z ^ 38 + (5 : ℂ) * z ^ 39 + (-2 : ℂ) * z ^ 40 + (-2 : ℂ) * z ^ 41 + (-2 : ℂ) * z ^ 42 + (2 : ℂ) * z ^ 43 + (-4 : ℂ) * z ^ 44 + (-5 : ℂ) * z ^ 45 + (7 : ℂ) * z ^ 46 + (-11 : ℂ) * z ^ 47 + (4 : ℂ) * z ^ 48 + (-2 : ℂ) * z ^ 49 + (-7 : ℂ) * z ^ 50 + (8 : ℂ) * z ^ 51 + (-7 : ℂ) * z ^ 52 + (-1 : ℂ) * z ^ 54 + (6 : ℂ) * z ^ 55 + (-5 : ℂ) * z ^ 56 + (4 : ℂ) * z ^ 57 + (1 : ℂ) * z ^ 58 + (-2 : ℂ) * z ^ 59 + (2 : ℂ) * z ^ 60 + (-1 : ℂ) * z ^ 61) * h

private theorem moment7_0 (z : ℂ) (h : phi30 z = 0) :
    momentEntry z 7 0 = 15 * (gram 7 0 : ℂ) := by
  simp [momentEntry, weight, weightCoeff, powerMode, inverseMode, exponent,
    gram, Fin.sum_univ_succ]
  unfold phi30 at h
  linear_combination ((15 : ℂ) * z ^ 0 + (-12 : ℂ) * z ^ 1 + (10 : ℂ) * z ^ 2 + (5 : ℂ) * z ^ 3 + (-2 : ℂ) * z ^ 4 + (15 : ℂ) * z ^ 5 + (-11 : ℂ) * z ^ 6 + (12 : ℂ) * z ^ 7 + (4 : ℂ) * z ^ 9 + (-1 : ℂ) * z ^ 10 + (1 : ℂ) * z ^ 11 + (3 : ℂ) * z ^ 12 + (-2 : ℂ) * z ^ 14 + (-7 : ℂ) * z ^ 15 + (7 : ℂ) * z ^ 16 + (-6 : ℂ) * z ^ 17 + (-2 : ℂ) * z ^ 18 + (1 : ℂ) * z ^ 19 + (-8 : ℂ) * z ^ 20 + (9 : ℂ) * z ^ 21 + (-9 : ℂ) * z ^ 22 + (4 : ℂ) * z ^ 23 + (-2 : ℂ) * z ^ 24 + (2 : ℂ) * z ^ 25 + (-2 : ℂ) * z ^ 26 + (2 : ℂ) * z ^ 27 + (-2 : ℂ) * z ^ 28 + (4 : ℂ) * z ^ 29 + (3 : ℂ) * z ^ 30 + (-6 : ℂ) * z ^ 31 + (7 : ℂ) * z ^ 32 + (-2 : ℂ) * z ^ 33 + (-2 : ℂ) * z ^ 34 + (6 : ℂ) * z ^ 35 + (-8 : ℂ) * z ^ 36 + (5 : ℂ) * z ^ 37 + (-2 : ℂ) * z ^ 38 + (-3 : ℂ) * z ^ 39 + (3 : ℂ) * z ^ 40 + (-2 : ℂ) * z ^ 41 + (-1 : ℂ) * z ^ 42 + (1 : ℂ) * z ^ 43 + (-3 : ℂ) * z ^ 45 + (1 : ℂ) * z ^ 46 + (-2 : ℂ) * z ^ 48 + (2 : ℂ) * z ^ 49 + (-2 : ℂ) * z ^ 50) * h

private theorem moment7_1 (z : ℂ) (h : phi30 z = 0) :
    momentEntry z 7 1 = 15 * (gram 7 1 : ℂ) := by
  simp [momentEntry, weight, weightCoeff, powerMode, inverseMode, exponent,
    gram, Fin.sum_univ_succ]
  unfold phi30 at h
  linear_combination ((6 : ℂ) * z ^ 18 + (-8 : ℂ) * z ^ 19 + (7 : ℂ) * z ^ 20 + (-1 : ℂ) * z ^ 21 + (-1 : ℂ) * z ^ 22 + (7 : ℂ) * z ^ 23 + (-3 : ℂ) * z ^ 24 + (2 : ℂ) * z ^ 25 + (5 : ℂ) * z ^ 26 + (1 : ℂ) * z ^ 27 + (-1 : ℂ) * z ^ 28 + (6 : ℂ) * z ^ 29 + (-4 : ℂ) * z ^ 30 + (2 : ℂ) * z ^ 31 + (5 : ℂ) * z ^ 32 + (-11 : ℂ) * z ^ 33 + (9 : ℂ) * z ^ 34 + (-6 : ℂ) * z ^ 35 + (7 : ℂ) * z ^ 36 + (-11 : ℂ) * z ^ 37 + (5 : ℂ) * z ^ 38 + (-7 : ℂ) * z ^ 40 + (8 : ℂ) * z ^ 41 + (-7 : ℂ) * z ^ 42 + (5 : ℂ) * z ^ 44 + (-5 : ℂ) * z ^ 45 + (1 : ℂ) * z ^ 46 + (3 : ℂ) * z ^ 48 + (-5 : ℂ) * z ^ 49 + (5 : ℂ) * z ^ 50 + (-4 : ℂ) * z ^ 51 + (2 : ℂ) * z ^ 52 + (-1 : ℂ) * z ^ 54 + (1 : ℂ) * z ^ 55 + (-1 : ℂ) * z ^ 56 + (2 : ℂ) * z ^ 57 + (-3 : ℂ) * z ^ 58 + (1 : ℂ) * z ^ 59 + (-1 : ℂ) * z ^ 60 + (-1 : ℂ) * z ^ 61 + (1 : ℂ) * z ^ 62 + (-2 : ℂ) * z ^ 63) * h

private theorem moment7_2 (z : ℂ) (h : phi30 z = 0) :
    momentEntry z 7 2 = 15 * (gram 7 2 : ℂ) := by
  simp [momentEntry, weight, weightCoeff, powerMode, inverseMode, exponent,
    gram, Fin.sum_univ_succ]
  unfold phi30 at h
  linear_combination ((-15 : ℂ) * z ^ 0 + (15 : ℂ) * z ^ 1 + (-15 : ℂ) * z ^ 2 + (-12 : ℂ) * z ^ 5 + (10 : ℂ) * z ^ 6 + (-10 : ℂ) * z ^ 7 + (-2 : ℂ) * z ^ 8 + (4 : ℂ) * z ^ 10 + (-6 : ℂ) * z ^ 11 + (6 : ℂ) * z ^ 12 + (-2 : ℂ) * z ^ 13 + (1 : ℂ) * z ^ 14 + (15 : ℂ) * z ^ 15 + (-15 : ℂ) * z ^ 16 + (16 : ℂ) * z ^ 17 + (-3 : ℂ) * z ^ 18 + (4 : ℂ) * z ^ 19 + (8 : ℂ) * z ^ 20 + (-9 : ℂ) * z ^ 21 + (10 : ℂ) * z ^ 22 + (1 : ℂ) * z ^ 23 + (1 : ℂ) * z ^ 24 + (4 : ℂ) * z ^ 25 + (-3 : ℂ) * z ^ 26 + (1 : ℂ) * z ^ 27 + (7 : ℂ) * z ^ 28 + (-6 : ℂ) * z ^ 29 + (-3 : ℂ) * z ^ 30 + (8 : ℂ) * z ^ 31 + (-11 : ℂ) * z ^ 32 + (8 : ℂ) * z ^ 33 + (-6 : ℂ) * z ^ 34 + (1 : ℂ) * z ^ 35 + (-5 : ℂ) * z ^ 36 + (5 : ℂ) * z ^ 37 + (-6 : ℂ) * z ^ 38 + (-3 : ℂ) * z ^ 39 + (10 : ℂ) * z ^ 40 + (-16 : ℂ) * z ^ 41 + (10 : ℂ) * z ^ 42 + (-3 : ℂ) * z ^ 43 + (-6 : ℂ) * z ^ 44 + (11 : ℂ) * z ^ 45 + (-11 : ℂ) * z ^ 46 + (7 : ℂ) * z ^ 47 + (-6 : ℂ) * z ^ 48 + (8 : ℂ) * z ^ 49 + (-5 : ℂ) * z ^ 50 + (2 : ℂ) * z ^ 51 + (3 : ℂ) * z ^ 52 + (-6 : ℂ) * z ^ 53 + (7 : ℂ) * z ^ 54 + (-5 : ℂ) * z ^ 55 + (3 : ℂ) * z ^ 56 + (-2 : ℂ) * z ^ 57 + (1 : ℂ) * z ^ 58 + (1 : ℂ) * z ^ 59 + (-2 : ℂ) * z ^ 60 + (3 : ℂ) * z ^ 61 + (-4 : ℂ) * z ^ 62 + (4 : ℂ) * z ^ 63 + (-3 : ℂ) * z ^ 64 + (1 : ℂ) * z ^ 65 + (1 : ℂ) * z ^ 68 + (-2 : ℂ) * z ^ 69 + (3 : ℂ) * z ^ 70 + (-3 : ℂ) * z ^ 71 + (1 : ℂ) * z ^ 72 + (-2 : ℂ) * z ^ 74 + (2 : ℂ) * z ^ 75 + (-2 : ℂ) * z ^ 76) * h

private theorem moment7_3 (z : ℂ) (h : phi30 z = 0) :
    momentEntry z 7 3 = 15 * (gram 7 3 : ℂ) := by
  simp [momentEntry, weight, weightCoeff, powerMode, inverseMode, exponent,
    gram, Fin.sum_univ_succ]
  unfold phi30 at h
  linear_combination ((15 : ℂ) * z ^ 0 + (-15 : ℂ) * z ^ 1 + (15 : ℂ) * z ^ 2 + (15 : ℂ) * z ^ 5 + (-15 : ℂ) * z ^ 6 + (15 : ℂ) * z ^ 7 + (-15 : ℂ) * z ^ 15 + (18 : ℂ) * z ^ 16 + (-18 : ℂ) * z ^ 17 + (3 : ℂ) * z ^ 18 + (-15 : ℂ) * z ^ 20 + (19 : ℂ) * z ^ 21 + (-16 : ℂ) * z ^ 22 + (-1 : ℂ) * z ^ 23 + (5 : ℂ) * z ^ 24 + (-2 : ℂ) * z ^ 25 + (4 : ℂ) * z ^ 26 + (1 : ℂ) * z ^ 28 + (1 : ℂ) * z ^ 29 + (18 : ℂ) * z ^ 30 + (-16 : ℂ) * z ^ 31 + (17 : ℂ) * z ^ 32 + (2 : ℂ) * z ^ 33 + (-1 : ℂ) * z ^ 34 + (7 : ℂ) * z ^ 35 + (-6 : ℂ) * z ^ 36 + (6 : ℂ) * z ^ 37 + (2 : ℂ) * z ^ 38 + (-2 : ℂ) * z ^ 39 + (-2 : ℂ) * z ^ 40 + (2 : ℂ) * z ^ 41 + (-2 : ℂ) * z ^ 42 + (-2 : ℂ) * z ^ 43 + (2 : ℂ) * z ^ 44 + (-12 : ℂ) * z ^ 45 + (9 : ℂ) * z ^ 46 + (-8 : ℂ) * z ^ 47 + (-4 : ℂ) * z ^ 48 + (2 : ℂ) * z ^ 49 + (-1 : ℂ) * z ^ 50 + (-1 : ℂ) * z ^ 51 + (1 : ℂ) * z ^ 53 + (-2 : ℂ) * z ^ 54 + (1 : ℂ) * z ^ 56 + (-2 : ℂ) * z ^ 57 + (2 : ℂ) * z ^ 58 + (-1 : ℂ) * z ^ 59 + (-1 : ℂ) * z ^ 60 + (1 : ℂ) * z ^ 61) * h

private theorem moment7_4 (z : ℂ) (h : phi30 z = 0) :
    momentEntry z 7 4 = 15 * (gram 7 4 : ℂ) := by
  simp [momentEntry, weight, weightCoeff, powerMode, inverseMode, exponent,
    gram, Fin.sum_univ_succ]
  unfold phi30 at h
  linear_combination ((-15 : ℂ) * z ^ 0 + (15 : ℂ) * z ^ 1 + (-15 : ℂ) * z ^ 2 + (-15 : ℂ) * z ^ 5 + (15 : ℂ) * z ^ 6 + (-15 : ℂ) * z ^ 7 + (3 : ℂ) * z ^ 9 + (-5 : ℂ) * z ^ 10 + (5 : ℂ) * z ^ 11 + (-2 : ℂ) * z ^ 12 + (4 : ℂ) * z ^ 14 + (9 : ℂ) * z ^ 15 + (-9 : ℂ) * z ^ 16 + (13 : ℂ) * z ^ 17 + (1 : ℂ) * z ^ 18 + (15 : ℂ) * z ^ 20 + (-11 : ℂ) * z ^ 21 + (9 : ℂ) * z ^ 22 + (7 : ℂ) * z ^ 23 + (-7 : ℂ) * z ^ 24 + (6 : ℂ) * z ^ 25 + (-1 : ℂ) * z ^ 26 + (3 : ℂ) * z ^ 27 + (-4 : ℂ) * z ^ 28 + (4 : ℂ) * z ^ 29 + (-12 : ℂ) * z ^ 30 + (9 : ℂ) * z ^ 31 + (-4 : ℂ) * z ^ 32 + (-5 : ℂ) * z ^ 33 + (1 : ℂ) * z ^ 34 + (-7 : ℂ) * z ^ 35 + (9 : ℂ) * z ^ 36 + (-10 : ℂ) * z ^ 37 + (3 : ℂ) * z ^ 38 + (2 : ℂ) * z ^ 39 + (-7 : ℂ) * z ^ 40 + (12 : ℂ) * z ^ 41 + (-10 : ℂ) * z ^ 42 + (5 : ℂ) * z ^ 43 + (2 : ℂ) * z ^ 45 + (-3 : ℂ) * z ^ 46 + (2 : ℂ) * z ^ 47 + (1 : ℂ) * z ^ 48 + (-5 : ℂ) * z ^ 49 + (5 : ℂ) * z ^ 50 + (-3 : ℂ) * z ^ 51 + (1 : ℂ) * z ^ 53 + (-1 : ℂ) * z ^ 54 + (-1 : ℂ) * z ^ 56 + (3 : ℂ) * z ^ 57 + (-4 : ℂ) * z ^ 58 + (4 : ℂ) * z ^ 59 + (-3 : ℂ) * z ^ 60 + (1 : ℂ) * z ^ 61 + (1 : ℂ) * z ^ 64 + (-2 : ℂ) * z ^ 65 + (3 : ℂ) * z ^ 66 + (-3 : ℂ) * z ^ 67 + (1 : ℂ) * z ^ 68 + (-2 : ℂ) * z ^ 70 + (2 : ℂ) * z ^ 71 + (-2 : ℂ) * z ^ 72) * h

private theorem moment7_5 (z : ℂ) (h : phi30 z = 0) :
    momentEntry z 7 5 = 15 * (gram 7 5 : ℂ) := by
  simp [momentEntry, weight, weightCoeff, powerMode, inverseMode, exponent,
    gram, Fin.sum_univ_succ]
  unfold phi30 at h
  linear_combination ((3 : ℂ) * z ^ 16 + (-3 : ℂ) * z ^ 17 + (2 : ℂ) * z ^ 18 + (1 : ℂ) * z ^ 19 + (-1 : ℂ) * z ^ 20 + (3 : ℂ) * z ^ 21 + (-1 : ℂ) * z ^ 23 + (4 : ℂ) * z ^ 24 + (1 : ℂ) * z ^ 25 + (1 : ℂ) * z ^ 26 + (-2 : ℂ) * z ^ 27 + (9 : ℂ) * z ^ 28 + (-6 : ℂ) * z ^ 29 + (7 : ℂ) * z ^ 30 + (-1 : ℂ) * z ^ 31 + (2 : ℂ) * z ^ 33 + (4 : ℂ) * z ^ 34 + (-3 : ℂ) * z ^ 35 + (-1 : ℂ) * z ^ 36 + (7 : ℂ) * z ^ 37 + (-5 : ℂ) * z ^ 38 + (-4 : ℂ) * z ^ 39 + (5 : ℂ) * z ^ 40 + (-9 : ℂ) * z ^ 41 + (5 : ℂ) * z ^ 42 + (-4 : ℂ) * z ^ 43 + (-5 : ℂ) * z ^ 44 + (4 : ℂ) * z ^ 45 + (-1 : ℂ) * z ^ 46 + (-3 : ℂ) * z ^ 47 + (1 : ℂ) * z ^ 48 + (2 : ℂ) * z ^ 49 + (-3 : ℂ) * z ^ 50 + (-1 : ℂ) * z ^ 51 + (4 : ℂ) * z ^ 52 + (-6 : ℂ) * z ^ 53 + (6 : ℂ) * z ^ 54 + (-2 : ℂ) * z ^ 55 + (-2 : ℂ) * z ^ 56 + (1 : ℂ) * z ^ 57 + (1 : ℂ) * z ^ 58 + (-1 : ℂ) * z ^ 59 + (-1 : ℂ) * z ^ 62 + (1 : ℂ) * z ^ 63 + (-1 : ℂ) * z ^ 64) * h

private theorem moment7_6 (z : ℂ) (h : phi30 z = 0) :
    momentEntry z 7 6 = 15 * (gram 7 6 : ℂ) := by
  simp [momentEntry, weight, weightCoeff, powerMode, inverseMode, exponent,
    gram, Fin.sum_univ_succ]
  unfold phi30 at h
  linear_combination ((15 : ℂ) * z ^ 0 + (-15 : ℂ) * z ^ 1 + (15 : ℂ) * z ^ 2 + (15 : ℂ) * z ^ 5 + (-15 : ℂ) * z ^ 6 + (15 : ℂ) * z ^ 7 + (3 : ℂ) * z ^ 13 + (-5 : ℂ) * z ^ 14 + (-10 : ℂ) * z ^ 15 + (13 : ℂ) * z ^ 16 + (-15 : ℂ) * z ^ 17 + (4 : ℂ) * z ^ 18 + (-3 : ℂ) * z ^ 19 + (-12 : ℂ) * z ^ 20 + (16 : ℂ) * z ^ 21 + (-14 : ℂ) * z ^ 22 + (3 : ℂ) * z ^ 23 + (1 : ℂ) * z ^ 24 + (-1 : ℂ) * z ^ 25 + (2 : ℂ) * z ^ 26 + (3 : ℂ) * z ^ 27 + (-4 : ℂ) * z ^ 28 + (7 : ℂ) * z ^ 29 + (8 : ℂ) * z ^ 30 + (-6 : ℂ) * z ^ 31 + (8 : ℂ) * z ^ 32 + (2 : ℂ) * z ^ 33 + (1 : ℂ) * z ^ 34 + (7 : ℂ) * z ^ 35 + (-5 : ℂ) * z ^ 36 + (6 : ℂ) * z ^ 37 + (-3 : ℂ) * z ^ 38 + (4 : ℂ) * z ^ 39 + (-6 : ℂ) * z ^ 40 + (6 : ℂ) * z ^ 41 + (-6 : ℂ) * z ^ 42 + (1 : ℂ) * z ^ 43 + (-9 : ℂ) * z ^ 45 + (7 : ℂ) * z ^ 46 + (-5 : ℂ) * z ^ 47 + (-2 : ℂ) * z ^ 48 + (2 : ℂ) * z ^ 49 + (-4 : ℂ) * z ^ 50 + (3 : ℂ) * z ^ 51 + (-4 : ℂ) * z ^ 52 + (4 : ℂ) * z ^ 53 + (-4 : ℂ) * z ^ 54 + (3 : ℂ) * z ^ 55 + (-1 : ℂ) * z ^ 56 + (-1 : ℂ) * z ^ 57 + (1 : ℂ) * z ^ 58 + (1 : ℂ) * z ^ 60 + (-2 : ℂ) * z ^ 61 + (3 : ℂ) * z ^ 62 + (-3 : ℂ) * z ^ 63 + (1 : ℂ) * z ^ 64 + (-2 : ℂ) * z ^ 66 + (2 : ℂ) * z ^ 67 + (-2 : ℂ) * z ^ 68) * h

private theorem moment7_7 (z : ℂ) (h : phi30 z = 0) :
    momentEntry z 7 7 = 15 * (gram 7 7 : ℂ) := by
  simp [momentEntry, weight, weightCoeff, powerMode, inverseMode, exponent,
    gram, Fin.sum_univ_succ]
  unfold phi30 at h
  linear_combination ((-30 : ℂ) * z ^ 0 + (30 : ℂ) * z ^ 1 + (-30 : ℂ) * z ^ 2 + (-30 : ℂ) * z ^ 5 + (30 : ℂ) * z ^ 6 + (-30 : ℂ) * z ^ 7 + (30 : ℂ) * z ^ 15 + (-30 : ℂ) * z ^ 16 + (30 : ℂ) * z ^ 17 + (30 : ℂ) * z ^ 20 + (-30 : ℂ) * z ^ 21 + (30 : ℂ) * z ^ 22 + (-6 : ℂ) * z ^ 30 + (1 : ℂ) * z ^ 31 + (-2 : ℂ) * z ^ 32 + (-2 : ℂ) * z ^ 33 + (-4 : ℂ) * z ^ 34 + (1 : ℂ) * z ^ 35 + (-7 : ℂ) * z ^ 37 + (6 : ℂ) * z ^ 38 + (-6 : ℂ) * z ^ 39 + (4 : ℂ) * z ^ 40 + (-4 : ℂ) * z ^ 41 + (4 : ℂ) * z ^ 42 + (-6 : ℂ) * z ^ 43 + (6 : ℂ) * z ^ 44 + (-1 : ℂ) * z ^ 45 + (-6 : ℂ) * z ^ 46 + (7 : ℂ) * z ^ 47 + (-4 : ℂ) * z ^ 48 + (-2 : ℂ) * z ^ 49 + (4 : ℂ) * z ^ 50 + (-5 : ℂ) * z ^ 51) * h

theorem momentExact (z : ℂ) (h : phi30 z = 0) (i j : Fin 8) :
    momentEntry z i j = 15 * (gram i j : ℂ) := by
  fin_cases i <;> fin_cases j
  · exact moment0_0 z h
  · exact moment0_1 z h
  · exact moment0_2 z h
  · exact moment0_3 z h
  · exact moment0_4 z h
  · exact moment0_5 z h
  · exact moment0_6 z h
  · exact moment0_7 z h
  · exact moment1_0 z h
  · exact moment1_1 z h
  · exact moment1_2 z h
  · exact moment1_3 z h
  · exact moment1_4 z h
  · exact moment1_5 z h
  · exact moment1_6 z h
  · exact moment1_7 z h
  · exact moment2_0 z h
  · exact moment2_1 z h
  · exact moment2_2 z h
  · exact moment2_3 z h
  · exact moment2_4 z h
  · exact moment2_5 z h
  · exact moment2_6 z h
  · exact moment2_7 z h
  · exact moment3_0 z h
  · exact moment3_1 z h
  · exact moment3_2 z h
  · exact moment3_3 z h
  · exact moment3_4 z h
  · exact moment3_5 z h
  · exact moment3_6 z h
  · exact moment3_7 z h
  · exact moment4_0 z h
  · exact moment4_1 z h
  · exact moment4_2 z h
  · exact moment4_3 z h
  · exact moment4_4 z h
  · exact moment4_5 z h
  · exact moment4_6 z h
  · exact moment4_7 z h
  · exact moment5_0 z h
  · exact moment5_1 z h
  · exact moment5_2 z h
  · exact moment5_3 z h
  · exact moment5_4 z h
  · exact moment5_5 z h
  · exact moment5_6 z h
  · exact moment5_7 z h
  · exact moment6_0 z h
  · exact moment6_1 z h
  · exact moment6_2 z h
  · exact moment6_3 z h
  · exact moment6_4 z h
  · exact moment6_5 z h
  · exact moment6_6 z h
  · exact moment6_7 z h
  · exact moment7_0 z h
  · exact moment7_1 z h
  · exact moment7_2 z h
  · exact moment7_3 z h
  · exact moment7_4 z h
  · exact moment7_5 z h
  · exact moment7_6 z h
  · exact moment7_7 z h

def moment (z : ℂ) (y : V) (j : Fin 8) : ℂ :=
  (∑ m : Fin 8, weight z m * y m * inverseMode z m j) / 15

theorem moment_read (z : ℂ) (h : phi30 z = 0) (x : V) (j : Fin 8) :
    moment z (modeRead z x) j = ∑ i : Fin 8, x i * (gram i j : ℂ) := by
  unfold moment modeRead
  have hh : (∑ m : Fin 8, weight z m * (∑ i : Fin 8, x i * powerMode z m i) *
      inverseMode z m j) = ∑ i : Fin 8, x i * momentEntry z i j := by
    simp only [momentEntry, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro m hm
    ring
  rw [hh]
  simp_rw [momentExact z h]
  simp [Fin.sum_univ_succ]
  ring

theorem gramInvExact (i j : Fin 8) :
    (∑ k : Fin 8, gram i k * gramInv k j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> decide

def reconstruct (z : ℂ) (y : V) (j : Fin 8) : ℂ :=
  ∑ k : Fin 8, moment z y k * (gramInv k j : ℂ)

theorem reconstruct_read (z : ℂ) (h : phi30 z = 0) (x : V) :
    reconstruct z (modeRead z x) = x := by
  funext j
  unfold reconstruct
  simp_rw [moment_read z h]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc, ← Finset.mul_sum]
  have hp (i : Fin 8) : (∑ k : Fin 8, (gram i k : ℂ) * (gramInv k j : ℂ)) =
      if i = j then 1 else 0 := by
    exact_mod_cast gramInvExact i j
  simp_rw [hp]
  simp [mul_ite]

theorem actualComplexModesInjective : Function.Injective (modeRead primitivePhase) := by
  intro x y h
  have hh := congrArg (reconstruct primitivePhase) h
  simpa only [reconstruct_read _ primitivePhase_phi] using hh

end
end DASHI.T5E8ComplexEigen
