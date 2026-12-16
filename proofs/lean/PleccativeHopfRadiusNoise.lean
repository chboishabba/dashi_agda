import Mathlib

/-! JMD/DASHI: exact scalar seams of the actual pleccative gap norm
    and the original three-reference interference decoder.
    Classical real arithmetic, phase-shifting interferometry.
    Source-written; Mathlib kernel acceptance remains separate. -/

namespace DASHI.PleccativeHopf

def gapNorm (m n : ℝ) : ℝ := m^2 + m*n + n^2

def lowerFromRadius (m N : ℝ) : ℝ :=
  (Real.sqrt (4*N-3*m^2)-m)/2

theorem lowerFromRadius_exact (m n : ℝ) (hm : 0 ≤ m) (hn : 0 ≤ n) :
    lowerFromRadius m (gapNorm m n) = n := by
  have he : 4*gapNorm m n-3*m^2 = (m+2*n)^2 := by
    unfold gapNorm
    ring
  have hp : 0 ≤ m+2*n := by linarith
  unfold lowerFromRadius
  rw [he, Real.sqrt_sq_eq_abs, abs_of_nonneg hp]
  ring

theorem nonnegative_gap_unique (m n p : ℝ)
    (hm : 0 ≤ m) (hn : 0 ≤ n) (hp : 0 ≤ p)
    (h : gapNorm m n = gapNorm m p) : n = p := by
  rw [← lowerFromRadius_exact m n hm hn, ← lowerFromRadius_exact m p hm hp, h]

-- Squared norm on the actual Eisenstein coefficient chart.
def eisensteinNorm (a b : ℝ) : ℝ := a^2-a*b+b^2

-- Two fixed intensity readings with known total: third error = -e-f.
theorem two_read_error_identity (e f : ℝ) :
    eisensteinNorm ((e-f)/3) ((-e-2*f)/3) = (e^2+e*f+f^2)/3 := by
  unfold eisensteinNorm
  ring

theorem two_read_error_bound (e f eps : ℝ)
    (he : |e| ≤ eps) (hf : |f| ≤ eps) :
    eisensteinNorm ((e-f)/3) ((-e-2*f)/3) ≤ eps^2 := by
  have hE := abs_le.mp he
  have hF := abs_le.mp hf
  have he2 : e^2 ≤ eps^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hE.2) ((show 0 ≤ eps+e by linarith))]
  have hf2 : f^2 ≤ eps^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hF.2) ((show 0 ≤ eps+f by linarith))]
  rw [two_read_error_identity]
  nlinarith [sq_nonneg (e-f)]

theorem two_read_bound_sharp (eps : ℝ) :
    eisensteinNorm ((eps-eps)/3) ((-eps-2*eps)/3) = eps^2 := by
  rw [two_read_error_identity]
  ring

-- Three independent measurements, when the known total is not imposed.
def threeError (e f g : ℝ) : ℝ := eisensteinNorm ((e-f)/3) ((g-f)/3)

theorem three_error_identity (e f g : ℝ) :
    threeError e f g = (e^2+f^2+g^2-e*f-e*g-f*g)/9 := by
  unfold threeError eisensteinNorm
  ring

theorem sorted_error (a b c eps : ℝ)
    (ha : -eps ≤ a) (hc : c ≤ eps) (hab : a ≤ b) (hbc : b ≤ c) :
    a^2+b^2+c^2-a*b-a*c-b*c ≤ 4*eps^2 := by
  have hspan : 0 ≤ c-a := by linarith
  have hmax : c-a ≤ 2*eps := by linarith
  have hprod := mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hbc)
  have hsq := mul_nonneg (sub_nonneg.mpr hmax) (show 0 ≤ 2*eps+(c-a) by linarith)
  nlinarith

theorem three_read_error_bound (e f g eps : ℝ)
    (he : |e| ≤ eps) (hf : |f| ≤ eps) (hg : |g| ≤ eps) :
    threeError e f g ≤ 4*eps^2/9 := by
  have hE := abs_le.mp he
  have hF := abs_le.mp hf
  have hG := abs_le.mp hg
  rw [three_error_identity]
  rcases le_total e f with ef | fe
  · rcases le_total f g with fg | gf
    · nlinarith [sorted_error e f g eps hE.1 hG.2 ef fg]
    · rcases le_total e g with eg | ge
      · nlinarith [sorted_error e g f eps hE.1 hF.2 eg gf]
      · nlinarith [sorted_error g e f eps hG.1 hF.2 ge ef]
  · rcases le_total e g with eg | ge
    · nlinarith [sorted_error f e g eps hF.1 hG.2 fe eg]
    · rcases le_total f g with fg | gf
      · nlinarith [sorted_error f g e eps hF.1 hE.2 fg ge]
      · nlinarith [sorted_error g f e eps hG.1 hE.2 gf fe]

theorem three_read_bound_sharp (eps : ℝ) :
    threeError eps (-eps) eps = 4*eps^2/9 := by
  rw [three_error_identity]
  ring

end DASHI.PleccativeHopf
