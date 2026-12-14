import Mathlib

/-!
TG160 finite algebra of the collective column weld.
Johl Brown / DASHI, ChatGPT-assisted, 14 December 2026.
See Docs/physics/YMClayP408CollectiveColumnWeld20261214.md.
The conditional law, Doob inequality, original Wilson switches and
physical normalization are analytical inputs, not kernel claims here.
-/
namespace DASHI.YM.CollectiveColumnWeld

theorem prefixTelescope (m : ℕ) (f : ℕ → ℝ) :
    Finset.sum (Finset.range m) (fun j => f (j+1)-f j) = f m-f 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem crossDiagonal {ι : Type*} [Fintype ι] (c : ι → ι → ℝ)
    (h : ∀ i j, i ≠ j → c i j = 0) :
    (∑ i, ∑ j, c i j) = ∑ i, c i i := by
  classical
  apply Finset.sum_congr rfl
  intro i hi
  exact Finset.sum_eq_single i
    (fun j _ hji => h i j (Ne.symm hji))
    (fun hn => (hn (Finset.mem_univ i)).elim)

theorem martingaleSquareRootBudget (L x : ℝ)
    (hL : 0 ≤ L) (hx : 0 ≤ x)
    (h : x^2 ≤ 2*L^2 + (8/3 : ℝ)*L*x) : x ≤ 4*L := by
  by_contra! hgt
  have hd : 0 < x-4*L := sub_pos.mpr hgt
  nlinarith [sq_nonneg L, mul_nonneg hL hd.le, sq_pos_of_pos hd]

theorem finiteHybridSquareBudget {ι : Type*} [Fintype ι]
    (a b : ι → ℝ) :
    (∑ i, (a i-b i)^2) ≤ 2*((∑ i, (a i)^2)+(∑ i, (b i)^2)) := by
  calc
    _ ≤ ∑ i, 2*((a i)^2+(b i)^2) :=
      Finset.sum_le_sum (fun i _ => by nlinarith [sq_nonneg (a i+b i)])
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_add_distrib]

theorem hybridFourthBudget (L s s' delta : ℝ)
    (hs : s ≤ 16*L^2) (hs' : s' ≤ 3*s)
    (hd : delta ≤ 2*(s+s')) : delta ≤ 128*L^2 := by
  linarith

theorem signedCross (a b c d : ℝ) :
    (a-b)*(c-d) = a*c-a*d-b*c+b*d := by ring

theorem signedGramReassembly (m f cross : ℝ) :
    m^2+f^2+2*m*f = (m+f)^2 := by ring

end DASHI.YM.CollectiveColumnWeld

namespace DASHI.YM.CollectiveColumnWeld

/-- TG161 OS3, finite geometric power residual. The original-law operator
spectral calculus and physical collar estimate are analytical premises. -/
theorem powerResidual (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 1) (n : ℕ) :
    ((n : ℝ)+1)*(1-x)*x^n ≤ 1-x^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : x^(n+1) ≤ 1 := pow_le_one₀ hx hu
    have hi := mul_le_mul_of_nonneg_right ih hx
    have hj := mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hu)
    rw [Nat.cast_succ]
    calc
      ((n : ℝ)+1+1)*(1-x)*x^(n+1) =
          (((n : ℝ)+1)*(1-x)*x^n)*x + (1-x)*x^(n+1) := by
        rw [pow_succ]
        ring
      _ ≤ (1-x^(n+1))*x + (1-x)*1 := add_le_add hi hj
      _ = 1-x^(n+1+1) := by
        rw [pow_succ]
        ring

/-- Accumulate localized and original conditional pairing errors without
multiplying the complete mark cap per update. -/
theorem sweepTwoErrors (k a l B partialCost total : ℝ)
    (hlocal : partialCost ≤ k*B*(a+l))
    (hfull : total ≤ partialCost+k*B*l) :
    total ≤ k*B*(a+2*l) := by
  linarith

/-- The actual massive Gaussian two-parity eigenvalue has this residual. -/
theorem gaussianParityLoss (d x c t : ℝ) (h : 0 < 2*d+x+t) :
    1-(1+(2*d-c)/(2*d+x+t))/2 = (x+t+c)/(2*(2*d+x+t)) := by
  field_simp
  <;> ring

end DASHI.YM.CollectiveColumnWeld

namespace DASHI.YM.CollectiveColumnWeld
/- TG162. Polynomial part of Docs/physics/YMClayP408BridgeFilter20261214.md.
   Chebyshev method after Gosset–Huang arXiv:1509.06360. -/
def oddPair (x : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1,1)
  | n+1 =>
    let z := oddPair x n
    ((2*x-1)*z.1 + 2*x*z.2, (2*x-1)*z.2 - 2*(1-x)*z.1)

theorem oddEnergy (x : ℝ) (n : ℕ) :
    (1-x)*(oddPair x n).1^2 + x*(oddPair x n).2^2 = 1 := by
  induction n with
  | zero => simp [oddPair]
  | succ n ih =>
    rw [oddPair]
    change (1-x)*((2*x-1)*(oddPair x n).1 + 2*x*(oddPair x n).2)^2 +
      x*((2*x-1)*(oddPair x n).2 - 2*(1-x)*(oddPair x n).1)^2 = 1
    refine Eq.trans ?_ ih
    ring

theorem oddEndpoint (n : ℕ) : oddPair 1 n = (2*(n : ℝ)+1,1) := by
  induction n with
  | zero => simp [oddPair]
  | succ n ih =>
    rw [oddPair, ih, Nat.cast_succ]
    apply Prod.ext <;> simp <;> ring

theorem oddLoss (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    (1-x)*((oddPair x n).1/(2*(n : ℝ)+1))^2 ≤ 1/(2*(n : ℝ)+1)^2 := by
  rw [div_pow, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (le_trans (le_add_of_nonneg_right (mul_nonneg hx (sq_nonneg (oddPair x n).2)))
      (oddEnergy x n).le) (sq_nonneg _)

end DASHI.YM.CollectiveColumnWeld

namespace DASHI.YM.CollectiveColumnWeld
/- TG164, Docs/physics/YMClayP408WallFrequency20261214.md §§2,7.
   Scalar algebra after differentiation and after the energy split. -/
theorem wallFlux (g gx gy gxy a b abx : ℝ) :
    g*(gxy-b*gx-a*gy+(a*b-abx)*g) =
      g*gxy+a*b*g^2-((2*g*gx*b+g^2*abx)+(2*g*gy*a+g^2*abx))/2 := by
  ring

theorem frequencySplit (s low high : ℝ)
    (hs : 0 ≤ s) (h : s ≤ low + high) :
    s^2 ≤ 2*low^2 + 2*high^2 := by
  have aux : s^2 ≤ (low + high)^2 := by
    exact pow_le_pow_left₀ hs h 2
  nlinarith [sq_nonneg (low - high)]

theorem signedPacket (x y p q : ℝ) :
    (x+y)*(p+q) - 2*(x*q+y*p) = (x-y)*(p-q) := by ring
end DASHI.YM.CollectiveColumnWeld
