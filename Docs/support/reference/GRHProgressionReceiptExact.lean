import GRHNativePublicCountExact
import Mathlib

/-! Johl Brown / DASHI. Finite progression coverage and exact C3
coefficient reopening. Classical Euclidean division, cyclotomic
orthogonality and the original public prime-count predicate retained.
Source candidates, not kernel receipts. -/
namespace Dashi.GRHProgressionReceiptExact

-- An admitted finite candidate must carry the original interval and
-- normalized residue predicate, not a weighted prime-power observation.
def Selected (q a lo hi n : ℕ) : Prop :=
  lo < n ∧ n ≤ hi ∧ n.Prime ∧ n % q = a % q

theorem existence_of_selected {q a lo hi n : ℕ}
    (h : Selected q a lo hi n) :
    Dashi.GRHDirichletWeightedPrimeExact.publicCount q a lo <
      Dashi.GRHDirichletWeightedPrimeExact.publicCount q a hi :=
  (Dashi.GRHDirichletWeightedPrimeExact.publicCount_interval_iff q a lo hi).mpr
    ⟨n,h.1,h.2.1,h.2.2.1,h.2.2.2⟩

-- An independently admitted complete prefix and a candidate decision
-- partition the interval count at its next integer.
theorem append_prime {q a lo hi : ℕ} (h : lo ≤ hi)
    (hp : (hi+1).Prime) (hr : (hi+1) % q = a % q) :
    Dashi.GRHDirichletWeightedPrimeExact.publicCount q a (hi+1) -
      Dashi.GRHDirichletWeightedPrimeExact.publicCount q a lo =
    (Dashi.GRHDirichletWeightedPrimeExact.publicCount q a hi -
      Dashi.GRHDirichletWeightedPrimeExact.publicCount q a lo) + 1 := by
  have hm := Dashi.GRHDirichletWeightedPrimeExact.publicCount_mono q a h
  rw [Dashi.GRHDirichletWeightedPrimeExact.publicCount]
  simp [hp,hr]
  omega

theorem append_rejected {q a lo hi : ℕ}
    (hr : ¬ ((hi+1).Prime ∧ (hi+1) % q = a % q)) :
    Dashi.GRHDirichletWeightedPrimeExact.publicCount q a (hi+1) -
      Dashi.GRHDirichletWeightedPrimeExact.publicCount q a lo =
    Dashi.GRHDirichletWeightedPrimeExact.publicCount q a hi -
      Dashi.GRHDirichletWeightedPrimeExact.publicCount q a lo := by
  rw [Dashi.GRHDirichletWeightedPrimeExact.publicCount]
  simp [hr]

-- C3 mark uses the integral basis 1,omega of Z[omega].
def mark (v : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (v.1+v.2.1+v.2.2,v.1-v.2.2,v.2.1-v.2.2)

theorem mark_injective : Function.Injective mark := by
  rintro ⟨a,b,c⟩ ⟨x,y,z⟩ h
  have h0 := congrArg Prod.fst h
  have h1 := congrArg (fun v : ℤ × ℤ × ℤ => v.2.1) h
  have h2 := congrArg (fun v : ℤ × ℤ × ℤ => v.2.2) h
  change a+b+c=x+y+z at h0
  change a-c=x-z at h1
  change b-c=y-z at h2
  have ha : a=x := by omega
  have hb : b=y := by omega
  have hc : c=z := by omega
  simp [ha,hb,hc]

theorem inverse_numerator (a b c : ℤ) :
    (a+b+c)-(a-c)-(b-c)=3*c := by ring

theorem mass_collision :
    (1:ℤ)+0+0 = 0+1+0 ∧
      mark (1,0,0) ≠ mark (0,1,0) := by decide

end Dashi.GRHProgressionReceiptExact
