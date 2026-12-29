import Mathlib

/- Source-written scalar and finite arithmetic candidates for Portfolio 62.
   No Lean kernel acceptance is asserted. -/
namespace DASHI.Portfolio62

theorem allocationDifference (h q x y : ℝ) :
    h * (x * (1 - x) - y * (1 - y)) - q * (x - y) =
      (x - y) * (h * (1 - 2 * y) - q) - h * (x - y)^2 := by ring

theorem allocationInterior (h q x y : ℝ)
    (hh : 0 ≤ h) (hy : h * (1 - 2*y) = q) :
    h * x * (1-x) - q*x ≤ h*y*(1-y) - q*y := by
  have hn := mul_nonneg hh (sq_nonneg (x-y))
  have hd := allocationDifference h q x y
  rw [hy, sub_self, mul_zero, zero_sub] at hd
  nlinarith

theorem carryIdentity (u v d c e : ℤ)
    (hc : 3*c = 2*(u-d)-v) (he : 3*e = u-d+v) :
    u = d+c+e ∧ v = -c+2*e := by omega

def digits : List ℤ := [-1,0,1]
def carryStates : List (ℤ × ℤ) :=
  [(-3,-2),(-2,-2),(-2,-1),(-1,-1),(-1,0),(0,-1),(0,0),
   (0,1),(1,0),(1,1),(2,1),(2,2),(3,2)]
def carryStep (c : ℤ × ℤ) (a b : ℤ) : ℤ × ℤ :=
  let u := c.1 + a + b
  let v := c.2
  let d := (u+v+1)%3-1
  ((2*(u-d)-v)/3, (u-d+v)/3)

theorem carryClosed :
    (carryStates.all fun c =>
      digits.all fun a => digits.all fun b =>
        carryStates.contains (carryStep c a b)) = true := by decide

end DASHI.Portfolio62
