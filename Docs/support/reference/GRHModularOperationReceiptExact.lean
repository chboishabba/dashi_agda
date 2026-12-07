import Mathlib

/-! Johl Brown / DASHI. General odd-modulus centered operation receipt.
The original mod-5 operation graph remains the native owner. Classical
Euclidean division and centered residue uniqueness. Unelaborated. -/
namespace Dashi.GRHModularOperationReceiptExact

-- A centered interval of diameter strictly below q has at most one
-- residue representative. This theorem does not require q prime.
theorem centered_receipt_unique {q h x r s w v : ℤ}
    (hq : 0 < q) (hh : 2*h < q)
    (hr : -h ≤ r ∧ r ≤ h) (hs : -h ≤ s ∧ s ≤ h)
    (hw : x = r + q*w) (hv : x = s + q*v) :
    r = s ∧ w = v := by
  have he : s-r = q*(w-v) := by linarith [show q*(w-v) = q*w-q*v by ring]
  have hcarry : w = v := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · have hm := mul_le_mul_of_nonneg_left (show 1 ≤ v-w by omega) hq.le
      have he' : r-s = q*(v-w) := by
        linarith [show q*(v-w) = -(q*(w-v)) by ring]
      linarith [hr.1,hr.2,hs.1,hs.2]
    · have hm := mul_le_mul_of_nonneg_left (show 1 ≤ w-v by omega) hq.le
      linarith [hr.1,hr.2,hs.1,hs.2]
  constructor
  · rw [hcarry] at hw
    linarith
  · exact hcarry

theorem odd_centered_diameter {q : ℤ} (h : q % 2 = 1) :
    2*(q / 2) < q := by omega

theorem centered_odd_receipt_unique {q x r s w v : ℤ}
    (hq : 0 < q) (ho : q % 2 = 1)
    (hr : -(q/2) ≤ r ∧ r ≤ q/2)
    (hs : -(q/2) ≤ s ∧ s ≤ q/2)
    (hw : x = r + q*w) (hv : x = s + q*v) :
    r = s ∧ w = v :=
  centered_receipt_unique hq (odd_centered_diameter ho) hr hs hw hv

end Dashi.GRHModularOperationReceiptExact
