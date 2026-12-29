import Mathlib

/- Scalar and finite-state proof candidates for Portfolio 63.
   Kernel replay is not claimed. -/
namespace DASHI.Portfolio63

theorem allocationDeficit (h q f y : ℝ) :
    (h*y*(1-y)-q*y) - (h*f*(1-f)-q*f) =
      h*(f-y)^2+(f-y)*(q-h*(1-2*y)) := by ring

theorem clippedDeficit (h q f : ℝ) (hf : 0 ≤ f) (hh : h ≤ q) :
    -(h*f*(1-f)-q*f) ≥ h*f^2 := by
  have hq := mul_nonneg hf (sub_nonneg.mpr hh)
  nlinarith

def states : List (ℤ × ℤ) :=
  [(-3,-2),(-2,-2),(-2,-1),(-1,-1),(-1,0),(0,-1),(0,0),
    (0,1),(1,0),(1,1),(2,1),(2,2),(3,2)]

def zeroStep (c : ℤ × ℤ) : ℤ × (ℤ × ℤ) :=
  let d := (c.1+c.2+1)%3-1
  (d, ((2*(c.1-d)-c.2)/3,(c.1-d+c.2)/3))

def zeroWord : Nat → (ℤ × ℤ) → List ℤ
  | 0, _ => []
  | n+1, c => (zeroStep c).1 :: zeroWord n (zeroStep c).2

theorem zeroThreeDistinct :
    (states.map (zeroWord 3)).Nodup := by decide

theorem zeroOneCount : ((states.map (zeroWord 1)).eraseDups).length = 3 := by decide
theorem zeroTwoCount : ((states.map (zeroWord 2)).eraseDups).length = 9 := by decide

theorem transitionCompose {C : Type} (f g h : C → C) :
    (h ∘ g) ∘ f = h ∘ (g ∘ f) := by rfl

end DASHI.Portfolio63
