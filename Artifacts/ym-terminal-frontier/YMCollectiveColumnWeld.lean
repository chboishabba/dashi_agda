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
