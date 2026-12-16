import Mathlib

/-! Finite diagonal-momentum part of the actual SB3 spatial plaquette band.
The Fourier identification, coupling dependence and physical limit are in
the analytical owner; this file does not assert an isotropic spectral gap. -/

set_option autoImplicit false

namespace DASHI.YM.SpatialBandFourier

def diagonalAdjacency (c : ℝ) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => (c^2 - 4) * v i + c^2 * (∑ j, v j)

theorem diagonalCommutes (c t : ℝ) (v : Fin 3 → ℝ) :
    diagonalAdjacency c (diagonalAdjacency t v) =
      diagonalAdjacency t (diagonalAdjacency c v) := by
  funext i
  simp [diagonalAdjacency, Fin.sum_univ_three] <;> ring

theorem coherentEigenvalue (c z : ℝ) :
    diagonalAdjacency c (fun _ => z) = fun _ => (4*c^2 - 4)*z := by
  funext i
  simp [diagonalAdjacency, Fin.sum_univ_three] <;> ring

theorem orientationDoublet (c : ℝ) (v : Fin 3 → ℝ)
    (h : (∑ j, v j) = 0) :
    diagonalAdjacency c v = fun i => (c^2 - 4)*v i := by
  funext i
  unfold diagonalAdjacency
  rw [h]
  ring

theorem scalarAnchorCurvature :
    (11/420 : ℝ) + (1/84)*(4*2^2-4) = 71/420 := by norm_num

theorem doubletAnchorCurvature :
    (11/420 : ℝ) + (1/84)*(2^2-4) = 11/420 := by norm_num

theorem scalarPositive (c : ℝ) (h : 9/20 < c^2) :
    0 < (11/420 : ℝ) + (1/84)*(4*c^2-4) := by linarith

theorem doubletPositive (c : ℝ) (h : 9/5 < c^2) :
    0 < (11/420 : ℝ) + (1/84)*(c^2-4) := by linarith

end DASHI.YM.SpatialBandFourier
