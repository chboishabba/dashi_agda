import Mathlib

/-! DASHI scalar transport for the direct BMOR analytical-range enclosure.
BMOR (2021), equation (6.1), attribution retained.
No numerical or analytical premises silently admitted.
Source-written, not locally elaborated. -/
noncomputable section
namespace Dashi.GRHEPBMORHeightEndpointExact

-- The rational chord bound is simpler than a general second derivative
-- proof of convexity, and retains the sign of the linear correction.
theorem rational_height_chord {h H b d : ℝ}
    (hh : 0 ≤ h) (hH : 0 < H) (hle : h ≤ H)
    (hd : 0 ≤ d) (hb : 0 < b-d*H) :
    h/(b-d*h) ≤ (h/H)*(H/(b-d*H)) := by
  have hden : b-d*H ≤ b-d*h := by
    linarith [mul_le_mul_of_nonneg_left hle hd]
  have hineq : h/(b-d*h) ≤ h/(b-d*H) :=
    div_le_div_of_nonneg_left hh hb hden
  have heq : h/(b-d*H) = (h/H)*(H/(b-d*H)) := by
    field_simp [ne_of_gt hH, ne_of_gt hb]
  exact hineq.trans_eq heq

def budget (h p q b d K g : ℝ) : ℝ :=
  g + p*(h/(1-2*h)) + q*(h/(b-d*h)) + K*h

theorem height_endpoint {h H p q b d K g : ℝ}
    (hh : 0 ≤ h) (hH : 0 < H) (hle : h ≤ H)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hd : 0 ≤ d)
    (h1 : 0 < 1-2*H) (hb : 0 < b-d*H) :
    budget h p q b d K g ≤ max g (budget H p q b d K g) := by
  have c1 := mul_le_mul_of_nonneg_left
    (rational_height_chord hh hH hle (show (0:ℝ) ≤ 2 by norm_num) h1) hp
  have c2 := mul_le_mul_of_nonneg_left
    (rational_height_chord hh hH hle hd hb) hq
  have hc : (h/H)*H = h := by field_simp [ne_of_gt hH]
  have h0 : 0 ≤ h/H := div_nonneg hh hH.le
  have htop : h/H ≤ 1 := (div_le_one hH).2 hle
  have he : budget h p q b d K g ≤
      (1-h/H)*g + (h/H)*budget H p q b d K g := by
    unfold budget
    calc
      _ ≤ g + p*((h/H)*(H/(1-2*H))) +
          q*((h/H)*(H/(b-d*H))) + K*h := by linarith
      _ = _ := by
        have hK : K*h = (h/H)*(K*H) := by
          calc
            K*h = K*((h/H)*H) := by rw [hc]
            _ = _ := by ring
        rw [hK]
        ring
  apply he.trans
  have ha := mul_le_mul_of_nonneg_left (le_max_left g (budget H p q b d K g))
    (sub_nonneg.mpr htop)
  have hz := mul_le_mul_of_nonneg_left (le_max_right g (budget H p q b d K g)) h0
  calc
    _ ≤ (1-h/H)*max g (budget H p q b d K g) +
        (h/H)*max g (budget H p q b d K g) := add_le_add ha hz
    _ = _ := by ring

end Dashi.GRHEPBMORHeightEndpointExact
