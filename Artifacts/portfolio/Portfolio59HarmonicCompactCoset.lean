import Mathlib
namespace DASHI.Portfolio59
theorem harmonicCross (e f a b : ℝ) (he : 0 ≤ e) (hf : 0 ≤ f)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min (e*b) (f*a)*(a+b) ≤ (e+f)*a*b := by
  have h1 := mul_le_mul_of_nonneg_right (min_le_left (e*b) (f*a)) ha
  have h2 := mul_le_mul_of_nonneg_right (min_le_right (e*b) (f*a)) hb
  nlinarith
theorem harmonicSquare (a b t : ℝ) :
    (t^2*a+(1-t)^2*b)*(a+b)-a*b = (t*(a+b)-b)^2 := by ring
theorem jointMissing (d a b n : ℕ) (ha : a ≤ d) (hb : b ≤ d) :
    d*d*n = (a*b+a*(d-b)+(d-a)*b+(d-a)*(d-b))*n := by
  have h₁ : a+(d-a)=d := Nat.add_sub_of_le ha
  have h₂ : b+(d-b)=d := Nat.add_sub_of_le hb
  calc
    d*d*n = (a+(d-a))*(b+(d-b))*n := by rw [h₁,h₂]
    _ = _ := by ring
end DASHI.Portfolio59
