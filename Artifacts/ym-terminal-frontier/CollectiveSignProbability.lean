import Mathlib

/-! SPG1/SPG2/SPG3 arithmetic receiver. Probability and conditional
expectation hypotheses are analytic inputs; no physical gap asserted.
Wilson DOI 10.1103/PhysRevD.10.2445. -/
set_option autoImplicit false
namespace DASHI.YM.CollectiveSignProbability

theorem signPairCovariance (p a b c d : ℝ) :
    p*a*c+(1-p)*b*d-(p*a+(1-p)*b)*(p*c+(1-p)*d) =
      p*(1-p)*(a-b)*(c-d) := by ring

theorem subGram (total within between : ℝ)
    (hb : 0 ≤ between) (h : total = within + between) :
    within ≤ total := by linarith

theorem harmonicBound (a b h : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : 0 < a^2+b^2) (hh : h*(a^2+b^2) = 2*a^2*b^2) :
    h ≤ a*b := by
  apply (mul_le_mul_right hs).mp
  rw [hh]
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (a-b))]

theorem affinityBudget (good bad cap p q : ℝ)
    (hg : good ≤ cap) (hb : 0 ≤ bad) (hp : 0 ≤ p*q)
    (h : bad^2 ≤ p*q) :
    good+bad ≤ cap+Real.sqrt (p*q) := by
  have hs : 0 ≤ Real.sqrt (p*q) := Real.sqrt_nonneg _
  have he := Real.sq_sqrt hp
  have hbad : bad ≤ Real.sqrt (p*q) := by
    by_contra hn
    have hn' : Real.sqrt (p*q) < bad := lt_of_not_ge hn
    have hsum : 0 < bad+Real.sqrt (p*q) := by linarith
    nlinarith [mul_pos (sub_pos.mpr hn') hsum]
  linarith

end DASHI.YM.CollectiveSignProbability
