import GRHSharpCutoffInfiniteExact
import GRHSharpCutoffGlobalNormExact

/-! Exact arbitrary-radix allocation of the actual signed integer zero windows.
The PolySign arbitrary-base and coherent-depth donor motivates the
partition, not a change of zero carrier. Geometric-series identity classical.
The central three windows remain distinct, and neither sign is discarded.
All source proof bodies remain subject to kernel acceptance. -/
noncomputable section
namespace Dashi.GRHSharpCutoffExact
open MeasureTheory Set
open scoped BigOperators

def radixWindowKey (b : ℕ) (n : ℤ) : ℕ :=
  if n.natAbs ≤ 1 then 0 else Nat.log b (n.natAbs-1)+1

theorem radixWindowKey_zero {b : ℕ} {n : ℤ} (h : radixWindowKey b n = 0) :
    n.natAbs ≤ 1 := by
  unfold radixWindowKey at h
  split_ifs at h with H
  · exact H
  · omega

theorem radixWindowKey_succ {b j : ℕ} {n : ℤ} (hb : 2 ≤ b)
    (h : radixWindowKey b n = j+1) :
    b^j ≤ n.natAbs-1 ∧ n.natAbs-1 < b^(j+1) := by
  have hn : ¬ n.natAbs ≤ 1 := by
    intro H
    simp [radixWindowKey,H] at h
  have he : Nat.log b (n.natAbs-1) = j := by
    simp only [radixWindowKey,if_neg hn] at h
    omega
  have hm : n.natAbs-1 ≠ 0 := by omega
  constructor
  · rw [← he]
    exact Nat.pow_log_le_self b hm
  · apply Nat.lt_pow_of_log_lt (by omega : 1 < b)
    omega

theorem radixShell_card_le {b j : ℕ} (hb : 2 ≤ b) (s : Finset ℤ)
    (hs : ∀ n ∈ s, b^j ≤ n.natAbs-1 ∧ n.natAbs-1 < b^(j+1)) :
    s.card ≤ 2*(b^(j+1)-b^j) := by
  classical
  have hp : 0 < b^j := pow_pos (by omega) _
  have hle : b^j ≤ b^(j+1) := Nat.pow_le_pow_right (by omega : 0 < b) (by omega)
  let l : ℤ := (b^j:ℕ)
  let u : ℤ := (b^(j+1):ℕ)
  have hl : 0 < l := by exact_mod_cast hp
  have hlu : l ≤ u := by exact_mod_cast hle
  have hsub : s ⊆ (Finset.Icc (l+1) u ∪ Finset.Icc (-u) (-l-1)) := by
    intro n hn
    obtain ⟨h1,h2⟩ := hs n hn
    have h1' : l ≤ (n.natAbs:ℤ)-1 := by
      dsimp [l]
      omega
    have h2' : (n.natAbs:ℤ)-1 < u := by
      dsimp [u]
      omega
    rcases Int.natAbs_eq n with H | H
    · apply Finset.mem_union.mpr
      left
      exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    · apply Finset.mem_union.mpr
      right
      exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  calc
    s.card ≤ (Finset.Icc (l+1) u ∪ Finset.Icc (-u) (-l-1)).card :=
      Finset.card_le_card hsub
    _ ≤ (Finset.Icc (l+1) u).card + (Finset.Icc (-u) (-l-1)).card :=
      Finset.card_union_le _ _
    _ = 2*(b^(j+1)-b^j) := by
      rw [Int.card_Icc,Int.card_Icc]
      dsimp [l,u]
      omega

theorem centralWindow_card_le (s : Finset ℤ)
    (hs : ∀ n ∈ s, n.natAbs ≤ 1) : s.card ≤ 3 := by
  have hsub : s ⊆ Finset.Icc (-1:ℤ) 1 := by
    intro n hn
    have H := hs n hn
    rcases Int.natAbs_eq n with h | h
    · exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    · exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have h := Finset.card_le_card hsub
  simpa [Int.card_Icc] using h

theorem real_abs_natAbs (n : ℤ) : |(n:ℝ)| = (n.natAbs:ℝ) := by
  rcases Int.natAbs_eq n with h | h
  · have he : (n:ℝ) = (n.natAbs:ℝ) := by exact_mod_cast h
    rw [he,abs_of_nonneg (Nat.cast_nonneg _)]
  · have he : (n:ℝ) = -(n.natAbs:ℝ) := by exact_mod_cast h
    rw [he,abs_neg,abs_of_nonneg (Nat.cast_nonneg _)]

def radixLog (b q j : ℕ) : ℝ :=
  Real.log ((q:ℝ)*((b:ℝ)+3)) + (j:ℝ)*Real.log b

theorem radixLog_nonneg {b q : ℕ} (hb : 2 ≤ b) (hq : 1 ≤ q) (j : ℕ) :
    0 ≤ radixLog b q j := by
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  unfold radixLog
  exact add_nonneg (Real.log_nonneg (by nlinarith))
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hb'))

theorem radixWindow_log_le {b q j : ℕ} {n : ℤ} (hb : 2 ≤ b) (hq : 1 ≤ q)
    (h : b^j ≤ n.natAbs-1 ∧ n.natAbs-1 < b^(j+1)) :
    Real.log ((q:ℝ)*(|(n:ℝ)|+3)) ≤ radixLog b q j := by
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hq' : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hp : (1:ℝ) ≤ (b:ℝ)^j := one_le_pow₀ hb'
  have hpos : 0 < b^j := pow_pos (by omega) _
  have hn : n.natAbs ≤ b^(j+1) := by omega
  have hnR : (n.natAbs:ℝ) ≤ (b:ℝ)^(j+1) := by exact_mod_cast hn
  have hlog := Real.log_le_log (show 0 < (q:ℝ)*(|(n:ℝ)|+3) by positivity)
    (show (q:ℝ)*(|(n:ℝ)|+3) ≤
      ((q:ℝ)*((b:ℝ)+3))*(b:ℝ)^j by
      rw [real_abs_natAbs]
      rw [pow_succ] at hnR
      calc
        _ ≤ (q:ℝ)*(((b:ℝ)+3)*(b:ℝ)^j) :=
          mul_le_mul_of_nonneg_left (by nlinarith) hq'.le
        _ = _ := by ring)
  rw [Real.log_mul (by positivity : (q:ℝ)*((b:ℝ)+3) ≠ 0)
    (by positivity : (b:ℝ)^j ≠ 0),Real.log_pow] at hlog
  exact hlog

def windowCost (q : ℕ) (A B C : ℝ) (n : ℤ) : ℝ :=
  Real.log ((q:ℝ)*(|(n:ℝ)|+3))*windowEnvelope A B C n

theorem windowCost_nonneg {q : ℕ} (hq : 1 ≤ q) {A B C : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (n : ℤ) :
    0 ≤ windowCost q A B C n := by
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  exact mul_nonneg (Real.log_nonneg (by nlinarith [abs_nonneg (n:ℝ)]))
    (windowEnvelope_nonneg hA hB hC n)

theorem windowCost_shell_point {b q j : ℕ} {A B C : ℝ} {n : ℤ}
    (hb : 2 ≤ b) (hq : 1 ≤ q) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (h : b^j ≤ n.natAbs-1 ∧ n.natAbs-1 < b^(j+1)) :
    windowCost q A B C n ≤ radixLog b q j*(B/(b:ℝ)^j) ∧
    windowCost q A B C n ≤ radixLog b q j*(C/((b:ℝ)^j)^2) := by
  have hbR : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hp : 0 < (b:ℝ)^j := pow_pos hbR _
  have hpn : 0 < b^j := pow_pos (by omega) _
  have hn : 1 ≤ n.natAbs := by omega
  have hlow : (b:ℝ)^j ≤ |(n:ℝ)|-1 := by
    rw [real_abs_natAbs,← Nat.cast_one,← Nat.cast_sub hn]
    exact_mod_cast h.1
  have hbig : 1 < |(n:ℝ)| := by linarith
  have hden : 0 < |(n:ℝ)|-1 := by linarith
  have hlog0 : 0 ≤ Real.log ((q:ℝ)*(|(n:ℝ)|+3)) := by
    have hqR : (1:ℝ) ≤ q := by exact_mod_cast hq
    exact Real.log_nonneg (by nlinarith [abs_nonneg (n:ℝ)])
  have hlog := radixWindow_log_le hb hq h
  have hE1 : windowEnvelope A B C n ≤ B/(|(n:ℝ)|-1) := by
    unfold windowEnvelope
    rw [if_pos hbig]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hE2 : windowEnvelope A B C n ≤ C/(|(n:ℝ)|-1)^2 := by
    unfold windowEnvelope
    rw [if_pos hbig]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hs : ((b:ℝ)^j)^2 ≤ (|(n:ℝ)|-1)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hlow)
      (show 0 ≤ |(n:ℝ)|-1+(b:ℝ)^j by linarith)]
  constructor
  · unfold windowCost
    calc
      _ ≤ Real.log ((q:ℝ)*(|(n:ℝ)|+3))*(B/(b:ℝ)^j) :=
        mul_le_mul_of_nonneg_left
          (hE1.trans (div_le_div_of_nonneg_left hB hp hlow)) hlog0
      _ ≤ _ := mul_le_mul_of_nonneg_right hlog (by positivity)
  · unfold windowCost
    calc
      _ ≤ Real.log ((q:ℝ)*(|(n:ℝ)|+3))*(C/((b:ℝ)^j)^2) :=
        mul_le_mul_of_nonneg_left
          (hE2.trans (div_le_div_of_nonneg_left hC (sq_pos_of_pos hp) hs)) hlog0
      _ ≤ _ := mul_le_mul_of_nonneg_right hlog (by positivity)

-- Exact shell capacity multiplied by the two relevant pointwise bounds.
theorem windowCost_shell_sum {b q j : ℕ} {A B C : ℝ}
    (hb : 2 ≤ b) (hq : 1 ≤ q) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (s : Finset ℤ)
    (hs : ∀ n ∈ s, b^j ≤ n.natAbs-1 ∧ n.natAbs-1 < b^(j+1)) :
    (∑ n ∈ s, windowCost q A B C n) ≤
      2*((b:ℝ)-1)*B*radixLog b q j ∧
    (∑ n ∈ s, windowCost q A B C n) ≤
      2*((b:ℝ)-1)*C*radixLog b q j/(b:ℝ)^j := by
  have hbR : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hp : 0 < (b:ℝ)^j := pow_pos hbR _
  have hle : b^j ≤ b^(j+1) := Nat.pow_le_pow_right (by omega : 0 < b) (by omega)
  have hc := radixShell_card_le hb s hs
  have hcR : (s.card:ℝ) ≤ (2:ℝ)*((b:ℝ)-1)*(b:ℝ)^j := by
    have H : (s.card:ℝ) ≤ ((2*(b^(j+1)-b^j):ℕ):ℝ) := by exact_mod_cast hc
    rw [Nat.cast_mul,Nat.cast_sub hle,Nat.cast_pow,Nat.cast_pow,pow_succ] at H
    push_cast at H
    nlinarith
  have hL := radixLog_nonneg hb hq j
  constructor
  · calc
      _ ≤ ∑ _n ∈ s, radixLog b q j*(B/(b:ℝ)^j) :=
        Finset.sum_le_sum (fun n hn => (windowCost_shell_point hb hq hA hB hC (hs n hn)).1)
      _ = (s.card:ℝ)*(radixLog b q j*(B/(b:ℝ)^j)) := by simp [nsmul_eq_mul]
      _ ≤ (2*((b:ℝ)-1)*(b:ℝ)^j)*(radixLog b q j*(B/(b:ℝ)^j)) :=
        mul_le_mul_of_nonneg_right hcR (by positivity)
      _ = _ := by field_simp [hp.ne']; ring
  · calc
      _ ≤ ∑ _n ∈ s, radixLog b q j*(C/((b:ℝ)^j)^2) :=
        Finset.sum_le_sum (fun n hn => (windowCost_shell_point hb hq hA hB hC (hs n hn)).2)
      _ = (s.card:ℝ)*(radixLog b q j*(C/((b:ℝ)^j)^2)) := by simp [nsmul_eq_mul]
      _ ≤ (2*((b:ℝ)-1)*(b:ℝ)^j)*(radixLog b q j*(C/((b:ℝ)^j)^2)) :=
        mul_le_mul_of_nonneg_right hcR (by positivity)
      _ = _ := by field_simp [hp.ne']; ring

theorem centralWindow_sum {q : ℕ} {A B C : ℝ} (hq : 1 ≤ q) (hA : 0 ≤ A)
    (s : Finset ℤ) (hs : ∀ n ∈ s, n.natAbs ≤ 1) :
    (∑ n ∈ s, windowCost q A B C n) ≤ 3*A*Real.log (4*(q:ℝ)) := by
  have hqR : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hc : (s.card:ℝ) ≤ 3 := by exact_mod_cast (centralWindow_card_le s hs)
  calc
    _ ≤ ∑ _n ∈ s, A*Real.log (4*(q:ℝ)) := by
      apply Finset.sum_le_sum
      intro n hn
      have ha : |(n:ℝ)| ≤ 1 := by rw [real_abs_natAbs]; exact_mod_cast hs n hn
      unfold windowCost windowEnvelope
      rw [if_neg (not_lt.mpr ha),mul_comm]
      exact mul_le_mul_of_nonneg_left
        (Real.log_le_log (by positivity) (by nlinarith)) hA
    _ = (s.card:ℝ)*(A*Real.log (4*(q:ℝ))) := by simp [nsmul_eq_mul]
    _ ≤ 3*(A*Real.log (4*(q:ℝ))) :=
      mul_le_mul_of_nonneg_right hc (mul_nonneg hA (Real.log_nonneg (by linarith)))
    _ = _ := by ring

def radixCharge (b q J : ℕ) (A B C : ℝ) : ℕ → ℝ
  | 0 => 3*A*Real.log (4*(q:ℝ))
  | j+1 => if j < J then 2*((b:ℝ)-1)*B*radixLog b q j
           else 2*((b:ℝ)-1)*C*radixLog b q j/(b:ℝ)^j

-- Actual finite integer window allocation, not a statement about a
-- hypothetical new zero set. The original key and signed windows survive.
theorem radix_finite_window_allocation {b q J : ℕ} {A B C : ℝ}
    (hb : 2 ≤ b) (hq : 1 ≤ q) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (s : Finset ℤ) :
    (∑ n ∈ s, windowCost q A B C n) ≤
      ∑ k ∈ s.image (radixWindowKey b), radixCharge b q J A B C k := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := radixWindowKey b)
    (t := s.image (radixWindowKey b)) (fun n hn => Finset.mem_image_of_mem _ hn)]
  apply Finset.sum_le_sum
  intro k hk
  cases k with
  | zero =>
    exact centralWindow_sum hq hA _ (fun n hn =>
      radixWindowKey_zero (Finset.mem_filter.mp hn).2)
  | succ j =>
    have H := windowCost_shell_sum hb hq hA hB hC
      (s.filter (fun n => radixWindowKey b n = j+1))
      (fun n hn => radixWindowKey_succ hb (Finset.mem_filter.mp hn).2)
    change _ ≤ radixCharge b q J A B C (j+1)
    unfold radixCharge
    split_ifs
    · exact H.1
    · exact H.2

-- Arbitrary base tail, with its residual at the last retained depth.
def radixRemainder (r B c : ℝ) (j : ℕ) : ℝ :=
  (r/(r-1)*(B+(j:ℝ)*c)+r/(r-1)^2*c)/r^j

theorem radixRemainder_step {r B c : ℝ} (hr : 1 < r) (j : ℕ) :
    radixRemainder r B c j - radixRemainder r B c (j+1) =
      (B+(j:ℝ)*c)/r^j := by
  have hr0 : r ≠ 0 := by linarith
  have hr1 : r-1 ≠ 0 := by linarith
  have hp : r^j ≠ 0 := pow_ne_zero _ hr0
  unfold radixRemainder
  rw [Nat.cast_succ,pow_succ]
  field_simp [hr0,hr1,hp] <;> ring

theorem arbitrary_radix_prefix {r B c : ℝ} (hr : 1 < r) (J m : ℕ) :
    (∑ j ∈ Finset.range m, (B+((J+j:ℕ):ℝ)*c)/r^(J+j)) =
      radixRemainder r B c J - radixRemainder r B c (J+m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ,ih,Nat.add_succ]
    linarith [radixRemainder_step (B := B) (c := c) hr (J+m)]

theorem arbitrary_radix_tsum_le {r B c : ℝ} (hr : 1 < r) (hB : 0 ≤ B)
    (hc : 0 ≤ c) (J : ℕ) :
    (∑' j : ℕ, (B+((J+j:ℕ):ℝ)*c)/r^(J+j)) ≤ radixRemainder r B c J := by
  have hr0 : 0 < r := by linarith
  have hr1 : 0 < r-1 := by linarith
  apply Real.tsum_le_of_sum_range_le
  · intro j
    positivity
  · intro m
    rw [arbitrary_radix_prefix hr]
    exact sub_le_self _ (by unfold radixRemainder; positivity)



theorem radixCharge_nonneg {b q J : ℕ} {A B C : ℝ}
    (hb : 2 ≤ b) (hq : 1 ≤ q) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (k : ℕ) : 0 ≤ radixCharge b q J A B C k := by
  have hbR : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hqR : (1:ℝ) ≤ q := by exact_mod_cast hq
  cases k with
  | zero =>
    have hL : 0 ≤ Real.log (4*(q:ℝ)) := Real.log_nonneg (by linarith)
    unfold radixCharge
    positivity
  | succ j =>
    have hL := radixLog_nonneg hb hq j
    have hb0 : (0:ℝ) ≤ (b:ℝ)-1 := by linarith
    have hb1 : (0:ℝ) < b := by linarith
    unfold radixCharge
    split_ifs <;> positivity

theorem radixLog_mono {b q i j : ℕ} (hb : 2 ≤ b) (hij : i ≤ j) :
    radixLog b q i ≤ radixLog b q j := by
  have hlog : 0 ≤ Real.log (b:ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ b by omega))
  unfold radixLog
  exact add_le_add_left
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hij : (i:ℝ) ≤ j) hlog) _

def radixTotalBudget (b q J : ℕ) (A B C : ℝ) : ℝ :=
  3*A*Real.log (4*(q:ℝ)) +
  2*((b:ℝ)-1)*B*(J:ℝ)*radixLog b q J +
  2*((b:ℝ)-1)*C*
    radixRemainder (b:ℝ) (Real.log ((q:ℝ)*((b:ℝ)+3))) (Real.log b) J

theorem radix_charge_prefix_le {b q J : ℕ} {A B C : ℝ}
    (hb : 2 ≤ b) (hq : 1 ≤ q) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (m : ℕ) :
    (∑ k ∈ Finset.range (J+m+1), radixCharge b q J A B C k) ≤
      radixTotalBudget b q J A B C := by
  have hbR : (1:ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have hb0 : 0 ≤ (b:ℝ)-1 := by linarith
  have hqR : (1:ℝ) ≤ q := by exact_mod_cast hq
  let L := Real.log ((q:ℝ)*((b:ℝ)+3))
  let c := Real.log (b:ℝ)
  have hL : 0 ≤ L := by
    dsimp [L]
    exact Real.log_nonneg (by nlinarith)
  have hc : 0 ≤ c := Real.log_nonneg hbR.le
  have hlow : (∑ j ∈ Finset.range J, radixCharge b q J A B C (j+1)) ≤
      2*((b:ℝ)-1)*B*(J:ℝ)*radixLog b q J := by
    calc
      _ ≤ ∑ _j ∈ Finset.range J, 2*((b:ℝ)-1)*B*radixLog b q J := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' := Finset.mem_range.mp hj
        simp only [radixCharge,if_pos hj']
        exact mul_le_mul_of_nonneg_left (radixLog_mono hb hj'.le) (by positivity)
      _ = _ := by simp [nsmul_eq_mul]; ring
  have htail : (∑ j ∈ Finset.range m, radixCharge b q J A B C (J+j+1)) ≤
      2*((b:ℝ)-1)*C*radixRemainder (b:ℝ) L c J := by
    have he : (∑ j ∈ Finset.range m, radixCharge b q J A B C (J+j+1)) =
        (2*((b:ℝ)-1)*C) *
          ∑ j ∈ Finset.range m, (L+((J+j:ℕ):ℝ)*c)/(b:ℝ)^(J+j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      simp only [radixCharge,if_neg (show ¬ J+j < J by omega),radixLog,L,c]
      ring
    rw [he,arbitrary_radix_prefix hbR]
    apply mul_le_mul_of_nonneg_left
    · apply sub_le_self
      have hden : 0 < (b:ℝ)-1 := by linarith
      unfold radixRemainder
      positivity
    · positivity
  rw [Finset.sum_range_succ',Finset.sum_range_add]
  unfold radixTotalBudget
  change _ + _ + 3*A*Real.log (4*(q:ℝ)) ≤ _
  dsimp [L,c] at htail
  linarith

theorem radix_window_total_budget {b q J : ℕ} {A B C : ℝ}
    (hb : 2 ≤ b) (hq : 1 ≤ q) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (s : Finset ℤ) :
    (∑ n ∈ s, windowCost q A B C n) ≤ radixTotalBudget b q J A B C := by
  classical
  let t := s.image (radixWindowKey b)
  let m := t.sup id
  have ht : t ⊆ Finset.range (J+m+1) := by
    intro k hk
    have h : id k ≤ t.sup id := Finset.le_sup hk
    change k ≤ m at h
    exact Finset.mem_range.mpr (by omega)
  calc
    _ ≤ ∑ k ∈ t, radixCharge b q J A B C k :=
      radix_finite_window_allocation hb hq hA hB hC s
    _ ≤ ∑ k ∈ Finset.range (J+m+1), radixCharge b q J A B C k :=
      Finset.sum_le_sum_of_subset_of_nonneg ht
        (fun k _ _ => radixCharge_nonneg hb hq hA hB hC k)
    _ ≤ _ := radix_charge_prefix_le hb hq hA hB hC m

open Zeta23 Zeta23.ThmE

-- Compose the original finite-to-infinite receiver with the actual
-- arbitrary-radix window budget. No remaining scalar allocation premise.
theorem primitive_infinite_zero_radix_bounded :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ A₀ ≤ 100 ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
        (hq : 1 < q) (hp : χ.IsPrimitive),
        (∀ ρ, IsNontrivialZeroL χ ρ → ρ.re = 1/2) →
        ∀ (k : ℝ → ℂ) (hk : ContDiff ℝ 2 k)
          (L : ℝ) (hL : 0 ≤ L) (hs : ∀ u, k u ≠ 0 → |u| ≤ L)
          (b J : ℕ), 2 ≤ b →
          ‖∑' ρ : (LZeros (LSeam_of hq hp)).carrier,
            ((LZeros (LSeam_of hq hp)).mult ρ : ℂ) *
              paperFT k (gammaOf ρ)‖ ≤
            A₀ * radixTotalBudget b q J (∫ u, ‖k u‖)
              (∫ u, ‖deriv k u‖) (∫ u, ‖deriv (deriv k) u‖) := by
  classical
  obtain ⟨A₀,hA,hcap,hrec⟩ := primitive_infinite_zero_of_window_budget_bounded
  refine ⟨A₀,hA,hcap,?_⟩
  intro q _ χ hq hp hGRH k hk L hL hs b J hb
  apply hrec q χ hq hp hGRH k hk L hL hs
  intro t
  let A : ℝ := ∫ u, ‖k u‖
  let B : ℝ := ∫ u, ‖deriv k u‖
  let C : ℝ := ∫ u, ‖deriv (deriv k) u‖
  have hA' : 0 ≤ A := integral_nonneg (fun u => norm_nonneg _)
  have hB : 0 ≤ B := integral_nonneg (fun u => norm_nonneg _)
  have hC : 0 ≤ C := integral_nonneg (fun u => norm_nonneg _)
  have he : (∑ n ∈ t, A₀*Real.log (q*(|(n:ℝ)|+3))*windowEnvelope A B C n) =
      A₀ * ∑ n ∈ t, windowCost q A B C n := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    unfold windowCost
    ring
  change (∑ n ∈ t, A₀*Real.log (q*(|(n:ℝ)|+3))*windowEnvelope A B C n) ≤
    A₀ * radixTotalBudget b q J A B C
  rw [he]
  exact mul_le_mul_of_nonneg_left
    (radix_window_total_budget hb (by omega) hA' hB hC t) (by linarith)


-- Preserve the previous unbounded-existential interface.
theorem primitive_infinite_zero_radix :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
        (hq : 1 < q) (hp : χ.IsPrimitive),
        (∀ ρ, IsNontrivialZeroL χ ρ → ρ.re = 1/2) →
        ∀ (k : ℝ → ℂ) (hk : ContDiff ℝ 2 k)
          (L : ℝ) (hL : 0 ≤ L) (hs : ∀ u, k u ≠ 0 → |u| ≤ L)
          (b J : ℕ), 2 ≤ b →
          ‖∑' ρ : (LZeros (LSeam_of hq hp)).carrier,
            ((LZeros (LSeam_of hq hp)).mult ρ : ℂ) *
              paperFT k (gammaOf ρ)‖ ≤
            A₀ * radixTotalBudget b q J (∫ u, ‖k u‖)
              (∫ u, ‖deriv k u‖) (∫ u, ‖deriv (deriv k) u‖) := by
  obtain ⟨A₀,hA,_,h⟩ := primitive_infinite_zero_radix_bounded
  exact ⟨A₀,hA,h⟩

end Dashi.GRHSharpCutoffExact
