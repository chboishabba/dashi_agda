import Mathlib
namespace DASHI.Portfolio84
variable {A H : Type*} [AddCommGroup A] [AddCommGroup H]
theorem residualInKernel (rho : A →+ H) (p a : A) (l c : ℕ)
    (h : rho (l • p) = rho (c • a)) :
    rho (l • p - c • a) = 0 := by rw [map_sub, h, sub_self]
theorem correctionTransport (p a b : A) (l c : ℕ)
    (h : l • p - c • a = c • b) :
    l • p = c • (a + b) := by
  rw [nsmul_add, ← h]
  abel
theorem correctionDifference (p a b : A) (l c : ℕ) :
    (l • p - c • a) - (l • p - c • b) = c • (b - a) := by
  rw [nsmul_sub]
  abel
end DASHI.Portfolio84
