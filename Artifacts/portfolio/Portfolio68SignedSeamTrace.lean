import Mathlib

/- Portfolio 68: scalar proof candidates. Source-written, kernel unrun.
   Full source carrier and assumptions are in the pass 68 proof ledger. -/
namespace Portfolio68

theorem eisenstein_rotate (a b : ℤ) :
    (-b)^2 - (-b)*(a-b) + (a-b)^2 = a^2-a*b+b^2 := by ring

theorem three_label_good_edge (a b c : ℝ) :
    (a-b)^2 + (b-c)^2 + (a-c)^2 ≤ 3*((a-b)^2+(b-c)^2) := by
  nlinarith [sq_nonneg (a-2*b+c)]

theorem two_bin_deficit (x y : ℝ) :
    2*((x+y)/2)*(1-(x+y)/2) - (x*(1-x)+y*(1-y)) =
      (x-(x+y)/2)^2 + (y-(x+y)/2)^2 := by ring

end Portfolio68
