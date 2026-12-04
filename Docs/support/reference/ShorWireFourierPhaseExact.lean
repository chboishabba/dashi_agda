import Mathlib

/-!
Finite phase geometry of the existing parameterized wire QFT.
Source donor: inQWIRE/SQIR examples/examples/QPE.v, blob
5be98119696c6f159b1b0cc8627eb6053e39b9a7:
QFT_semantics and QFT_w_reverse_semantics. MSB-first SQIR wire
indices are reversed relative to the Python LSB-first chart.

This module proves the arithmetic coefficient of the unique
basis-to-basis wire path, not yet the actual H/CP/SWAP interpreter
path-factorization theorem or a cross-kernel import.
-/
namespace DASHI.ShorWireFourierPhaseExact
open Finset

def bitValue (e : ℕ) (b : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range e, b i * 2^i

-- After final wire reversal, Hadamard pairs satisfy i+j=e-1,
-- controlled phase pairs satisfy i+j<e-1. All discarded terms
-- have a full period 2^e as a factor.
def pathPhase (e : ℕ) (x y : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range e, ∑ j ∈ range e,
    if i+j<e then x i*y j*2^(i+j) else 0

theorem highPhase_zero (e i j : ℕ) (h : e ≤ i+j) :
    (2:ZMod (2^e))^(i+j) = 0 := by
  have he : i+j = e+(i+j-e) := by omega
  rw [he,pow_add]
  have hz : (2:ZMod (2^e))^e = 0 := by
    exact_mod_cast (ZMod.natCast_self (2^e))
  rw [hz,zero_mul]

theorem phase_product (e : ℕ) (x y : ℕ → ℕ) :
    (pathPhase e x y : ZMod (2^e)) =
      (bitValue e x : ZMod (2^e))*(bitValue e y : ZMod (2^e)) := by
  unfold pathPhase bitValue
  push_cast
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [show (x i:ZMod (2^e))*2^i*((y j:ZMod (2^e))*2^j) =
      (x i:ZMod (2^e))*(y j:ZMod (2^e))*2^(i+j) by rw [pow_add]; ring]
  by_cases h : i+j<e
  · simp [h]
  · simp [h,highPhase_zero e i j (by omega)]

-- An explicit split into the H diagonal and CP strict triangle.
def hadamardPhase (e : ℕ) (x y : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range e, ∑ j ∈ range e,
    if i+j+1=e then x i*y j*2^(i+j) else 0

def controlledPhase (e : ℕ) (x y : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range e, ∑ j ∈ range e,
    if i+j+1<e then x i*y j*2^(i+j) else 0

theorem pathPhase_split (e : ℕ) (x y : ℕ → ℕ) :
    pathPhase e x y = hadamardPhase e x y + controlledPhase e x y := by
  unfold pathPhase hadamardPhase controlledPhase
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i+j+1=e
  · have hlt : i+j<e := by omega
    have hne : ¬i+j+1<e := by omega
    simp [h,hlt,hne]
  · by_cases hlt : i+j+1<e
    · have hlt' : i+j<e := by omega
      simp [h,hlt,hlt']
    · have hne : ¬i+j<e := by omega
      simp [h,hlt,hne]

theorem wirePhase_product (e : ℕ) (x y : ℕ → ℕ) :
    ((hadamardPhase e x y + controlledPhase e x y : ℕ):ZMod (2^e)) =
      (bitValue e x:ZMod (2^e))*(bitValue e y:ZMod (2^e)) := by
  rw [← pathPhase_split,phase_product]

#print axioms highPhase_zero
#print axioms phase_product
#print axioms wirePhase_product
end DASHI.ShorWireFourierPhaseExact
