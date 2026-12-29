import Mathlib

namespace DASHI.ArithmeticGeometry

/-- Legendre's factorial bound and the filtration cutoff at p = 5.
The inequality is the arithmetic part of the divided-Frobenius estimate. -/
theorem fm_tail_envelope (N w j q v : ℕ)
    (hTail : 4 * (N + w) ≤ 3 * (j + q))
    (hFac : 4 * v ≤ j) : N + w + v ≤ j + q := by
  omega

/-- A cycle in the mapping fibre of negative identity has a boundary.
This mirrors the constructive Agda witness, not the comparison theorem. -/
theorem neg_id_fiber_boundary {A B C : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (d : A →+ B) (e : C →+ A) (a : B) (b : A)
    (h : -a = d b) :
    ∃ x : A, ∃ y : C, d x = a ∧ -x - e y = b := by
  refine ⟨-b, 0, ?_, ?_⟩
  · calc
      d (-b) = -(d b) := by simp
      _ = -(-a) := congrArg (fun z : B => -z) h.symm
      _ = a := neg_neg a
  · simp


/-- Three Frobenius steps on nonzero grades modulo 125 exhaust the nilpotent block. -/
theorem grade_pivot_inverse_three {R : Type*} [Ring R] (k : R)
    (hk : k * k * k = 0) :
    (-1 + k) * (-(1 + k + k*k)) = 1 ∧
      (-(1 + k + k*k)) * (-1 + k) = 1 := by
  constructor
  · calc
      (-1 + k) * (-(1 + k + k*k)) = 1 - k*k*k := by noncomm_ring
      _ = 1 := by rw [hk]; simp
  · calc
      (-(1 + k + k*k)) * (-1 + k) = 1 - k*k*k := by noncomm_ring
      _ = 1 := by rw [hk]; simp

/-- Endomorphism form of exact block cancellation. -/
theorem grade_projection_idempotent {R : Type*} [Ring R] (d h : R)
    (hd : d*d = 0) (hh : h*h = 0) (hdh : h*d*h = h) :
    (1-d*h-h*d)*(1-d*h-h*d) = 1-d*h-h*d := by
  calc
    (1-d*h-h*d)*(1-d*h-h*d) =
        1-d*h-h*d + d*(h*d*h-h) + (h*d*h-h)*d + d*(h*h)*d + h*(d*d)*h := by
          noncomm_ring
    _ = 1-d*h-h*d := by simp [hdh, hd, hh]

theorem grade_projection_chain {R : Type*} [Ring R] (d h : R)
    (hd : d*d = 0) : d*(1-d*h-h*d) = (1-d*h-h*d)*d := by
  apply sub_eq_zero.mp
  calc
    d*(1-d*h-h*d) - (1-d*h-h*d)*d = h*(d*d)-(d*d)*h := by noncomm_ring
    _ = 0 := by simp [hd]

/-- The source-cycle charge is indispensable when the precision map does
not commute with the selected coordinate splitting. -/
theorem grade_precision_charge {R : Type*} [Ring R] (r ds dt h : R)
    (comm : r*ds = dt*r) :
    r-r*h*ds = r*(1-ds*h-h*ds) + dt*r*h := by
  rw [← comm]
  noncomm_ring


/-- Ordinary monic divided difference: the periodic resolution's factor. -/
def periodicQ {R : Type*} [CommRing R] (x z : R) : ℕ → R
  | 0 => 0
  | n+1 => x * periodicQ x z n + z^n

theorem periodicQ_factor {R : Type*} [CommRing R] (x z : R) (n : ℕ) :
    (x-z) * periodicQ x z n = x^n-z^n := by
  induction n with
  | zero => simp [periodicQ]
  | succ n ih =>
    calc
      (x-z) * periodicQ x z (n+1) =
          x*((x-z)*periodicQ x z n)+(x-z)*z^n := by
            simp only [periodicQ]
            ring
      _ = x^(n+1)-z^(n+1) := by
            rw [ih, pow_succ, pow_succ]
            ring

/-- The relation term must be retained before imposing the ordinary quotient. -/
theorem periodic_conormal_curvature {R : Type*} [CommRing R]
    (z t : R) (n : ℕ) :
    (z*t-z)*periodicQ (z*t) z n-z^n*(t^n-1)=0 := by
  rw [periodicQ_factor, mul_pow]
  ring

/-- A nonunit pivot forces its tail annihilator even if its coefficient
vanishes at the next layer. This is the persistent row-payment identity. -/
theorem persistent_pivot_annihilator {R : Type*} [CommRing R]
    (k v x r b : R) (hk : k*v=0) (hr : v*x+r=b) : k*r=k*b := by
  rw [← hr, mul_add, ← mul_assoc, hk, zero_mul, zero_add]

/-- At the actual J=6, mod-125 PD target, the gamma-five coefficient of
phi(f_T) is 120; every gamma-five coefficient of 5*f_T*w is a multiple
of 25. The naive factorwise divided lift cannot commute with d. -/
theorem periodic_divided_lift_obstruction (x : ℤ) :
    (25*x) % 125 ≠ 120 := by
  omega

/-- A unit changes neither membership in the image nor its constructive witness. -/
theorem marked_unit_image {R M N : Type*} [CommRing R]
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (f : M →ₗ[R] N) (u : Rˣ) (m : N) :
    (∃ x, f x = m) ↔ (∃ x, f x = (u : R) • m) := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨(u : R) • x, by rw [map_smul, hx]⟩
  · rintro ⟨x, hx⟩
    refine ⟨(↑(u⁻¹) : R) • x, ?_⟩
    rw [map_smul, hx, smul_smul]
    have hu : (↑(u⁻¹) : R) * (u : R) = 1 :=
      congrArg (fun v : Rˣ => (v : R)) (inv_mul_cancel u)
    rw [hu, one_smul]

/-- The old phase lift and the new two-generator lift have equal augmentation,
because f times gamma-four is five times gamma-five. -/
theorem phase_fifth_payment {R : Type*} [CommRing R]
    (f a g4 g5 : R) (h : f*g4 = 5*g5) :
    f*(5*a+24*g4) = f*(5*a)+120*g5 := by
  calc
    f*(5*a+24*g4) = f*(5*a)+24*(f*g4) := by ring
    _ = f*(5*a)+120*g5 := by rw [h]; ring

/-- The five-adic Frobenius address shift at depth three. The last digit
is the original carry, not a new ternary arithmetic. -/
theorem signed_phase_carry_three (a b c : ℤ) :
    5 * (a + 5*b + 25*c) = (5*a + 25*b) + 125*c := by ring

theorem signed_phase_carry_three_neg (a b c : ℤ) :
    5 * (-a + 5*(-b) + 25*(-c)) = -(5*a + 25*b) + 125*(-c) := by ring

/-- Twice the odd projector on an actual involution. Division by two is
permitted over the 5-adic coefficients; the statement needs no division. -/
theorem phase_odd_projector_twice {R : Type*} [Ring R] (t : R)
    (ht : t*t = 1) : (1-t)*(1-t) = (1+1)*(1-t) := by
  calc
    (1-t)*(1-t) = (1+1)*(1-t) + (t*t-1) := by noncomm_ring
    _ = (1+1)*(1-t) := by simp [ht]

/-- Six steps suffice for the union of a three-step root-grade block and
a three-digit 5-adic filtration block, once nilpotence is established. -/
theorem phase_union_inverse_six {R : Type*} [Ring R] (k : R)
    (hk : k^6 = 0) :
    (1-k)*(1+k+k^2+k^3+k^4+k^5) = 1 := by
  calc
    (1-k)*(1+k+k^2+k^3+k^4+k^5) = 1-k^6 := by noncomm_ring
    _ = 1 := by simp [hk]

/-- Double the odd witness before dividing by the unit 2.
The transported reversal has an actual cutoff boundary dh; omitting
it is not justified by oddness of the original mark. -/
theorem odd_mixed_cutoff_charge {A : Type*} [AddCommGroup A]
    (rx du trx tdu rtx dh m : A)
    (h₁ : rx + du = m) (h₂ : trx + tdu = -m)
    (h₃ : rtx + dh = trx) :
    (rx - rtx) + (du - tdu - dh) = m + m := by
  calc
    (rx - rtx) + (du - tdu - dh) =
        (rx + du) - ((rtx + dh) + tdu) := by abel
    _ = m - (-m) := by rw [h₁, h₃, h₂]
    _ = m + m := by abel

/-- The two independent five-child residuals are invisible to all three
retained moments. Their coefficients remain available to other consumers. -/
theorem phase_moment_residual {R : Type*} [CommRing R] (u v : R) :
    u + (-3*u-v) + (3*u+3*v) + (-u-3*v) + v = 0 ∧
    -2*u - (-3*u-v) + (-u-3*v) + 2*v = 0 ∧
    4*u + (-3*u-v) + (-u-3*v) + 4*v = 0 := by
  constructor
  · ring
  constructor <;> ring

/-- Exact original negative-certificate transport. This is the
source-cycle charge of the midpoint equivariant lift. -/
theorem midpoint_separator_charge {R : Type*} [Ring R]
    (a b r req ds dt j₁ j₂ : R)
    (h : req = r + dt*j₁ + j₂*ds)
    (hb : b*dt=0) (hs : a*ds+b*req=0) :
    (a+b*j₂)*ds+b*r=0 := by
  calc
    (a+b*j₂)*ds+b*r = a*ds+b*(r+dt*j₁+j₂*ds)-b*dt*j₁ := by noncomm_ring
    _ = 0 := by rw [← h, hs, hb]; simp

/-- Original five signed carry nodes have a monic annihilating polynomial.
No division by a nonunit or analytic GELU over the coefficient ring. -/
theorem five_carry_node_polynomial {R : Type*} [CommRing R] (q : R) :
    (q+2)*(q+1)*q*(q-1)*(q-2) = q^5-5*q^3+4*q := by ring

theorem five_carry_power_recurrence {R : Type*} [CommRing R]
    (q : R) (j : ℕ) (h : q^5-5*q^3+4*q = 0) :
    q^(j+5)-5*q^(j+3)+4*q^(j+1) = 0 := by
  calc
    q^(j+5)-5*q^(j+3)+4*q^(j+1) = q^j*(q^5-5*q^3+4*q) := by
      simp only [pow_add]; ring
    _ = 0 := by rw [h, mul_zero]

/-- Degree three detects the antisymmetric retained residual. -/
theorem five_carry_cubic_residual {R : Type*} [CommRing R]
    (u v x y : R) :
    -8*u-v+x+8*y = (-2*u-v+x+2*y)-6*u+6*y := by ring

/-- Degree four detects the symmetric retained residual. -/
theorem five_carry_quartic_residual {R : Type*} [CommRing R]
    (u v x y : R) :
    16*u+v+x+16*y = (4*u+v+x+4*y)+12*u+12*y := by ring

/-- Terminal retained projection kills the paired homotopy image.
The actual paired support hypothesis is supplied by the Cancel receiver. -/
theorem retained_terminal_transpose {R : Type*} [Ring R]
    (Q H₀ D₀ D₁ H₁ F : R) (h : Q * H₀ = 0) :
    Q * (F - H₀ * D₀ * F - D₁ * H₁ * F) =
      Q * (F - D₁ * H₁ * F) := by
  simp only [mul_sub, ← mul_assoc, h, zero_mul, sub_zero]

/-- The centered endpoint difference sees an even five-child residual.
E and Ei are the two truncated PD exponentials 1 +/- L + Q. -/
theorem phase_even_endpoint_charge {R : Type*} [CommRing R]
    (L Q : R) :
    (1+L+Q)-(1-L+Q)=2*L ∧
    (-2*(1+L+Q)-3)-(2*(1-L+Q)+3) = -10-4*Q ∧
    (4*(1+L+Q)-9)-(4*(1-L+Q)-9)=8*L := by
  constructor
  · ring
  constructor <;> ring

/-- Original endpoint evaluation separates the root power from its phase.
No division by the ramified prime is used. -/
theorem centered_endpoint_relation {R : Type*} [CommRing R]
    (Z S : R) (g : ℕ) :
    (Z*S)^g-Z^g = Z^g*(S^g-1) := by
  rw [mul_pow]
  ring

/-- The backward phase parent is determined by the original exponent
congruence. A selected integer representative preserves its carry. -/
theorem centered_endpoint_parent (a b delta q g : ℤ)
    (h : a+delta=b+q*g) : a=b-delta+q*g := by omega

/-- Integer exponent charge transports through a root exponent split. -/
theorem centered_endpoint_exponent_charge (e eps sigma k : ℤ) :
    sigma*(e+eps)*k = sigma*e*k+sigma*eps*k := by ring

/-- Exact parity reuses the first lifted restriction, with no dropped charge. -/
theorem batched_odd_restriction {R : Type*} [Ring R] (r s b t : R)
    (h : t*b = -b) :
    r*b+s*r*t*b = r*b-s*(r*b) := by
  calc
    r*b+s*r*t*b = r*b+s*r*(t*b) := by noncomm_ring
    _ = r*b-s*(r*b) := by rw [h]; noncomm_ring

theorem batched_even_restriction {R : Type*} [Ring R] (r s b t : R)
    (h : t*b = b) :
    r*b+s*r*t*b = r*b+s*(r*b) := by
  calc
    r*b+s*r*t*b = r*b+s*r*(t*b) := by noncomm_ring
    _ = r*b+s*(r*b) := by rw [h]; noncomm_ring

/-- Source reduction before coefficient inclusion. -/
theorem coefficient_inclusion_reuse (c h b k : ℤ) :
    c*(b+h*k)-c*b = (c*h)*k := by ring

end DASHI.ArithmeticGeometry
