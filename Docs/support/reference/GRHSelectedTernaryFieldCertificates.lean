import CompPoly.Data.Polynomial.RabinCertificate
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.NormNum.Prime

/-! DASHI selected ternary field presentations, using CompPoly's
certificate receiver (Derek Sorensen / CompPoly contributors, Apache-2.0,
pinned 501422c81d6d6b53b371d9429c070a5e733dfb62).
Separate Lean 4.36 workspace; not yet elaborated.
Original GF(27) and GF(81/243/729) polynomials retained unchanged. -/
namespace Dashi.SelectedTernaryFieldCertificates
open Polynomial CompPoly.RabinCert
local instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩

namespace Degree3

def coeffs : List ℕ := [1, 2, 0, 1]
noncomputable def modulus : (ZMod 3)[X] := C 1 + C 2 * X + X ^ 3
theorem coeffs_eq : toPoly 3 coeffs = modulus := by
  simp only [coeffs, modulus, toPoly_cons, toPoly_nil, Nat.cast_zero, Nat.cast_one, map_zero, map_one]
  ring
theorem degree_eq : modulus.natDegree = 3 := by
  unfold modulus
  compute_degree!
theorem modulus_ne_zero : modulus ≠ 0 := by
  intro h
  have hd := degree_eq
  rw [h, natDegree_zero] at hd
  omega

def traceSteps : List Step := [
  ⟨false, [0], [0, 0, 1]⟩,
  ⟨true, [1], [2, 1]⟩,
  ⟨false, [0], [1, 1, 1]⟩,
  ⟨false, [2, 1], [2, 0, 1]⟩,
  ⟨true, [1], [2]⟩,
  ⟨false, [0], [1]⟩,
  ⟨true, [0], [0, 1]⟩
]
theorem trace_dvd : modulus ∣ (X : (ZMod 3)[X]) ^ (3 ^ 3) - X :=
  dvd_X_pow_sub_X_of_runChain coeffs_eq modulus_ne_zero
    (steps := traceSteps) (by rfl) (by rfl)

def cop1Steps : List Step := [
  ⟨false, [0], [0, 0, 1]⟩,
  ⟨true, [1], [2, 1]⟩
]
def cop1Rp : List ℕ := [2, 1]
def cop1W : List ℕ := [2]
def cop1U : List ℕ := [0]
def cop1V : List ℕ := [2]
theorem cop1 : IsCoprime modulus ((X : (ZMod 3)[X]) ^ (3 ^ 1) - X) :=
  isCoprime_X_pow_sub_X_of_runChain coeffs_eq modulus_ne_zero
    (steps := cop1Steps) (rp := cop1Rp) (w := cop1W)
    (u := cop1U) (v := cop1V) (by rfl) (by rfl) (by rfl) (by rfl)

theorem modulus_irreducible : Irreducible modulus := by
  exact irreducible_of_rabin_prime_degree (ZMod.card 3) (by norm_num : Nat.Prime 3)
    degree_eq trace_dvd (by simpa using cop1)

end Degree3

namespace Degree4

def coeffs : List ℕ := [1, 0, 1, 1, 1]
noncomputable def modulus : (ZMod 3)[X] := C 1 + X ^ 2 + X ^ 3 + X ^ 4
theorem coeffs_eq : toPoly 3 coeffs = modulus := by
  simp only [coeffs, modulus, toPoly_cons, toPoly_nil, Nat.cast_zero, Nat.cast_one, map_zero, map_one]
  ring
theorem degree_eq : modulus.natDegree = 4 := by
  unfold modulus
  compute_degree!
theorem modulus_ne_zero : modulus ≠ 0 := by
  intro h
  have hd := degree_eq
  rw [h, natDegree_zero] at hd
  omega

def traceSteps : List Step := [
  ⟨false, [0], [0, 0, 1]⟩,
  ⟨false, [1], [2, 0, 2, 2]⟩,
  ⟨true, [2], [1, 2, 1]⟩,
  ⟨false, [1], [0, 1, 2]⟩,
  ⟨false, [1], [2]⟩,
  ⟨false, [0], [1]⟩,
  ⟨false, [0], [1]⟩,
  ⟨true, [0], [0, 1]⟩
]
theorem trace_dvd : modulus ∣ (X : (ZMod 3)[X]) ^ (3 ^ 4) - X :=
  dvd_X_pow_sub_X_of_runChain coeffs_eq modulus_ne_zero
    (steps := traceSteps) (by rfl) (by rfl)

def cop2Steps : List Step := [
  ⟨false, [0], [0, 0, 1]⟩,
  ⟨false, [1], [2, 0, 2, 2]⟩,
  ⟨false, [2, 1, 1], [2, 2, 2, 2]⟩,
  ⟨true, [2], [1, 2]⟩
]
def cop2Rp : List ℕ := [1, 2]
def cop2W : List ℕ := [1, 1]
def cop2U : List ℕ := [2]
def cop2V : List ℕ := [2, 1, 0, 1]
theorem cop2 : IsCoprime modulus ((X : (ZMod 3)[X]) ^ (3 ^ 2) - X) :=
  isCoprime_X_pow_sub_X_of_runChain coeffs_eq modulus_ne_zero
    (steps := cop2Steps) (rp := cop2Rp) (w := cop2W)
    (u := cop2U) (v := cop2V) (by rfl) (by rfl) (by rfl) (by rfl)

theorem modulus_irreducible : Irreducible modulus := by
  exact irreducible_of_rabin_prime_power (ZMod.card 3) (by norm_num : Nat.Prime 2)
    (by norm_num : (2:ℕ) ≠ 0) (by decide : (4:ℕ) = 2^2)
    degree_eq trace_dvd (by simpa using cop2)

end Degree4

namespace Degree5

def coeffs : List ℕ := [1, 0, 0, 0, 2, 1]
noncomputable def modulus : (ZMod 3)[X] := C 1 + C 2 * X ^ 4 + X ^ 5
theorem coeffs_eq : toPoly 3 coeffs = modulus := by
  simp only [coeffs, modulus, toPoly_cons, toPoly_nil, Nat.cast_zero, Nat.cast_one, map_zero, map_one]
  ring
theorem degree_eq : modulus.natDegree = 5 := by
  unfold modulus
  compute_degree!
theorem modulus_ne_zero : modulus ≠ 0 := by
  intro h
  have hd := degree_eq
  rw [h, natDegree_zero] at hd
  omega

def traceSteps : List Step := [
  ⟨false, [0], [0, 0, 1]⟩,
  ⟨true, [0], [0, 0, 0, 1]⟩,
  ⟨false, [1, 1], [2, 2, 0, 0, 1]⟩,
  ⟨true, [1], [2, 2, 2, 0, 1]⟩,
  ⟨false, [0, 2, 1, 1], [1, 0, 2, 1, 2]⟩,
  ⟨true, [2], [1, 1, 0, 2]⟩,
  ⟨false, [1, 1], [0, 1, 1, 1, 2]⟩,
  ⟨false, [1, 1, 2, 1], [2, 2, 2, 1, 1]⟩,
  ⟨false, [1, 2, 0, 1], [0, 0, 0, 2, 1]⟩,
  ⟨true, [1], [2]⟩,
  ⟨false, [0], [1]⟩,
  ⟨true, [0], [0, 1]⟩
]
theorem trace_dvd : modulus ∣ (X : (ZMod 3)[X]) ^ (3 ^ 5) - X :=
  dvd_X_pow_sub_X_of_runChain coeffs_eq modulus_ne_zero
    (steps := traceSteps) (by rfl) (by rfl)

def cop1Steps : List Step := [
  ⟨false, [0], [0, 0, 1]⟩,
  ⟨true, [0], [0, 0, 0, 1]⟩
]
def cop1Rp : List ℕ := [0, 0, 0, 1]
def cop1W : List ℕ := [0, 2, 0, 1]
def cop1U : List ℕ := [1, 1, 2]
def cop1V : List ℕ := [1, 2, 1, 1, 1]
theorem cop1 : IsCoprime modulus ((X : (ZMod 3)[X]) ^ (3 ^ 1) - X) :=
  isCoprime_X_pow_sub_X_of_runChain coeffs_eq modulus_ne_zero
    (steps := cop1Steps) (rp := cop1Rp) (w := cop1W)
    (u := cop1U) (v := cop1V) (by rfl) (by rfl) (by rfl) (by rfl)

theorem modulus_irreducible : Irreducible modulus := by
  exact irreducible_of_rabin_prime_degree (ZMod.card 3) (by norm_num : Nat.Prime 5)
    degree_eq trace_dvd (by simpa using cop1)

end Degree5

namespace Degree6

def coeffs : List ℕ := [1, 0, 0, 0, 1, 1, 1]
noncomputable def modulus : (ZMod 3)[X] := C 1 + X ^ 4 + X ^ 5 + X ^ 6
theorem coeffs_eq : toPoly 3 coeffs = modulus := by
  simp only [coeffs, modulus, toPoly_cons, toPoly_nil, Nat.cast_zero, Nat.cast_one, map_zero, map_one]
  ring
theorem degree_eq : modulus.natDegree = 6 := by
  unfold modulus
  compute_degree!
theorem modulus_ne_zero : modulus ≠ 0 := by
  intro h
  have hd := degree_eq
  rw [h, natDegree_zero] at hd
  omega

def traceSteps : List Step := [
  ⟨false, [0], [0, 0, 1]⟩,
  ⟨false, [0], [0, 0, 0, 0, 1]⟩,
  ⟨true, [0], [0, 0, 0, 0, 0, 1]⟩,
  ⟨false, [2, 1, 0, 2, 1], [1, 2, 0, 1]⟩,
  ⟨true, [0], [0, 1, 2, 0, 1]⟩,
  ⟨false, [1, 2, 1], [2, 1, 0, 1, 0, 2]⟩,
  ⟨false, [1, 0, 1, 2, 1], [0, 1, 0, 2, 0, 1]⟩,
  ⟨true, [1], [2, 0, 1, 0, 1, 2]⟩,
  ⟨false, [1, 1, 0, 0, 1], [0, 2, 1]⟩,
  ⟨true, [0], [0, 0, 2, 1]⟩,
  ⟨false, [1], [2]⟩,
  ⟨false, [0], [1]⟩,
  ⟨false, [0], [1]⟩,
  ⟨true, [0], [0, 1]⟩
]
theorem trace_dvd : modulus ∣ (X : (ZMod 3)[X]) ^ (3 ^ 6) - X :=
  dvd_X_pow_sub_X_of_runChain coeffs_eq modulus_ne_zero
    (steps := traceSteps) (by rfl) (by rfl)

def cop3Steps : List Step := [
  ⟨false, [0], [0, 0, 1]⟩,
  ⟨true, [0], [0, 0, 0, 1]⟩,
  ⟨false, [1], [2, 0, 0, 0, 2, 2]⟩,
  ⟨false, [1, 0, 2, 1, 1], [0, 0, 1, 2, 0, 1]⟩,
  ⟨true, [1], [2, 0, 0, 1, 1, 2]⟩,
  ⟨false, [2, 1, 1, 0, 1], [2, 2, 2, 1, 1, 2]⟩,
  ⟨true, [2], [1, 2, 2, 2, 2, 2]⟩
]
def cop3Rp : List ℕ := [1, 2, 2, 2, 2, 2]
def cop3W : List ℕ := [1, 1, 2, 2, 2, 2]
def cop3U : List ℕ := [1, 2, 1, 2, 1]
def cop3V : List ℕ := [0, 1, 1, 1, 2, 1]
theorem cop3 : IsCoprime modulus ((X : (ZMod 3)[X]) ^ (3 ^ 3) - X) :=
  isCoprime_X_pow_sub_X_of_runChain coeffs_eq modulus_ne_zero
    (steps := cop3Steps) (rp := cop3Rp) (w := cop3W)
    (u := cop3U) (v := cop3V) (by rfl) (by rfl) (by rfl) (by rfl)

def cop2Steps : List Step := [
  ⟨false, [0], [0, 0, 1]⟩,
  ⟨false, [0], [0, 0, 0, 0, 1]⟩,
  ⟨false, [0, 2, 1], [0, 1, 2, 0, 0, 1]⟩,
  ⟨true, [1], [2, 0, 1, 2, 2, 2]⟩
]
def cop2Rp : List ℕ := [2, 0, 1, 2, 2, 2]
def cop2W : List ℕ := [2, 2, 1, 2, 2, 2]
def cop2U : List ℕ := [2, 0, 2, 2, 1]
def cop2V : List ℕ := [1, 2, 1, 2, 2, 1]
theorem cop2 : IsCoprime modulus ((X : (ZMod 3)[X]) ^ (3 ^ 2) - X) :=
  isCoprime_X_pow_sub_X_of_runChain coeffs_eq modulus_ne_zero
    (steps := cop2Steps) (rp := cop2Rp) (w := cop2W)
    (u := cop2U) (v := cop2V) (by rfl) (by rfl) (by rfl) (by rfl)

theorem modulus_irreducible : Irreducible modulus := by
  exact irreducible_of_rabin_degree_six (ZMod.card 3) degree_eq trace_dvd cop3 cop2

end Degree6

end Dashi.SelectedTernaryFieldCertificates
