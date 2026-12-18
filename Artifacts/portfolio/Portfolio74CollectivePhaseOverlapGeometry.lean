import Mathlib

/- Portfolio 74: source-written scalar algebra.
   Actual physical source, overlap Gram, Boolean quotient, interval-tree
   extension and metric admission remain separate analytical obligations.
   No Lean kernel replay claimed. -/
namespace Portfolio74

theorem inverse_remainder {R : Type*} [Ring R] (a b ai bi : R)
    (h : bi = ai - ai * (b-a) * bi) :
    bi-ai+ai*(b-a)*ai = ai*(b-a)*ai*(b-a)*bi := by
  have h' : ai-bi = ai*(b-a)*bi := by rw [h]; noncomm_ring
  calc
    bi-ai+ai*(b-a)*ai = ai*(b-a)*(ai-bi) := by
      calc
        bi-ai+ai*(b-a)*ai = -(ai-bi)+ai*(b-a)*ai := by noncomm_ring
        _ = -(ai*(b-a)*bi)+ai*(b-a)*ai := by rw [h']
        _ = ai*(b-a)*(ai-bi) := by noncomm_ring
    _ = ai*(b-a)*ai*(b-a)*bi := by
      rw [h']
      noncomm_ring

theorem conductor_shift_one {R : Type*} [CommRing R] (c0 c1 c2 t : R) :
    (c0+1)^2+2*t*c1*c2-(c0^2+2*t*c1*c2)-1 = 2*c0 := by ring

theorem conductor_shift_z {R : Type*} [CommRing R] (c0 c1 c2 t : R) :
    c0^2+2*t*(c1+1)*c2-(c0^2+2*t*c1*c2) = 2*t*c2 := by ring

theorem sibling_interval (p l r lp up lr ur : ℝ)
    (h : p = l+r) (hpl : lp ≤ p) (hpu : p ≤ up)
    (hrl : lr ≤ r) (hru : r ≤ ur) :
    lp-ur ≤ l ∧ l ≤ up-lr := by constructor <;> linarith

end Portfolio74
