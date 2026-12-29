import Mathlib

/-! Algebraic steps in the complete Wilson scalar-score time budget.
The original compact integration, trace expansion and pressure estimate
are in the analytical P.408 owner. No physical gap is assumed or claimed.
Johl Brown / DASHI. -/
namespace DASHI.YM.ScalarScoreTime

theorem foldedMonotone (y a b : ℝ) (hy : y ≤ 1) (hab : b ≤ a) :
    a*y+b ≤ a+b*y := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hy)]

/-- The constant thermal plateau cancels in the two-sided difference. -/
theorem foldedSecondDifference (y a b c : ℝ) :
    (a+b*y^2+c)-2*(a*y+b*y+c)+(a*y^2+b+c) =
      (1-y)^2*(a+b) := by ring

theorem foldedFourthDifference (y a b c : ℝ) :
    (a+b*y^4+c)-4*(a*y+b*y^3+c)+6*(a*y^2+b*y^2+c)-
      4*(a*y^3+b*y+c)+(a*y^4+b+c) =
      (1-y)^4*(a+b) := by ring

/-- Both periodic arcs consume one susceptibility budget. -/
theorem distanceCount (d : ℕ) : d ≤ 2*(d/2)+1 := by omega

theorem foldCap (w z cap C : ℝ) (hw : 0 ≤ w) (hc : 0 ≤ cap)
    (hz : 0 ≤ z) (h₁ : w ≤ cap) (h₂ : z ≤ C) :
    2*w*z ≤ 2*cap*C := by
  have h₃ := mul_le_mul h₁ h₂ hz hc
  linarith

end DASHI.YM.ScalarScoreTime

namespace DASHI.YM.ScalarScoreTime

/-- Pair of powers y^j and y^(m-j), retaining both half-cylinder ends. -/
theorem halfPairPower (x y : ℝ) (hx : x ≤ 1) (hy : y ≤ 1) :
    x + y ≤ 1 + x*y := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]

/-- Scalar half-cylinder budget after the paired geometric sum bound. -/
theorem halfTangentBudget (m J z : ℝ) (hJ : 0 ≤ J)
    (h : 2*J ≤ m*z) : 4*J^2 ≤ 2*m*J*z := by
  nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 2*J by linarith)]

/-- Common-normalized doubled response retains both differentiated halves. -/
theorem halfProductRule (r t f : ℝ) :
    f*t*f*r + f*r*f*t = 2*t*f*r*f := by ring

end DASHI.YM.ScalarScoreTime

namespace DASHI.YM.ScalarScoreTime

/-- The radial response of the marked amplitude cancels in the ratio. -/
theorem lossCenteredMoment {ι : Type*} [Fintype ι]
    (w f : ι → ℝ) (D E R : ℝ)
    (hD : (∑ i, w i) = D) (hE : (∑ i, w i * f i) = E)
    (hR : E = R * D) : (∑ i, w i * (f i - R)) = 0 := by
  calc
    _ = ∑ i, (w i * f i - w i * R) := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hD, hE, hR]
      ring

/-- Variance suppression from a paid second-moment tail. -/
theorem lossVarianceCap (m R c tail : ℝ) (h : m ≤ c * R + tail) :
    m - R^2 ≤ R * (c - R) + tail := by
  nlinarith

/-- Bounded loss on the regularized witness, including its fixed atom. -/
theorem regularizedLossVariance (m R : ℝ) (h : m ≤ 4 * R) :
    m - R^2 ≤ R * (4 - R) := by nlinarith

/-- Exact regrouping of the five-placement derivative into ratio drift. -/
theorem lossRatioNumerator (D E R Dd Ed : ℝ) (h : E = R * D) :
    Ed * D - E * Dd = D * (Ed - R * Dd) := by rw [h]; ring

end DASHI.YM.ScalarScoreTime

namespace DASHI.YM.ScalarScoreTime

/-- Quartic expansion behind the real eigenfunction intensity energy. -/
theorem intensityFourthExpansion (x y : ℝ) :
    (x-y)^4 = x^4+y^4-4*(x^3*y+x*y^3)+6*x^2*y^2 := by ring

/-- The exact intensity energy after the eigenfunction moment identity. -/
theorem intensityEnergy (m c q lam : ℝ)
    (h : q = 2*(1-4*lam)*m+6*c) :
    m-c = (4/3 : ℝ)*(1-lam)*m-q/6 := by linarith [h]

/-- Reciprocal pressure metric bounds the intensity drift without a sup norm. -/
theorem intensityDriftCap (drift p e m eps : ℝ)
    (hp : 0 ≤ p) (h : drift^2 ≤ p*e)
    (he : e ≤ (4/3 : ℝ)*eps*m) :
    drift^2 ≤ p*((4/3 : ℝ)*eps*m) :=
  h.trans (mul_le_mul_of_nonneg_left he hp)

/-- The same radial response cancels from the combined fixed-frame quotient. -/
theorem fixedFrameRadialCancel (D E R u v c : ℝ) (h : E = R*D) :
    (u+c*E)-R*(v+c*D) = u-R*v := by rw [h]; ring

end DASHI.YM.ScalarScoreTime

namespace DASHI.YM.ScalarScoreTime

/-- Weighted completion of the radial/transverse signed fibre square. -/
theorem fibreSignedSquare (a b w z x y : ℝ) :
    w * (-w*(a*x^2+b*y^2)-2*b*x*z*y) =
      -b*(w*y+z*x)^2-(a*w^2-b*z^2)*x^2 := by ring

/-- A regular but sufficiently misaligned fibre has an adverse affine direction. -/
theorem fibreAdverseDirection (a b w z : ℝ)
    (hw : 0 < w) (h : a*w^2 < b*z^2) :
    0 < -w*(a*w^2+b*z^2)+2*b*w*z^2 := by
  have hh := mul_pos hw (sub_pos.mpr h)
  nlinarith only [hh]

/-- Centering an affine mark retains the signed mean term. -/
theorem fibreMeanTerm (mu x : ℝ) :
    (mu+x)^2 = mu^2+2*mu*x+x^2 := by ring

end DASHI.YM.ScalarScoreTime

namespace DASHI.YM.ScalarScoreTime

/-- The two independent time directions transport the physical intensity. -/
theorem temporalIntensityProduct (l f u v : ℝ)
    (hu : u = l*f) (hv : v = l*f) : u*v = l^2*f^2 := by
  rw [hu, hv]
  ring

/-- The optimized two-boundary predictor multiplier is bounded by 5/4
times the one-step difference multiplier. -/
theorem twoBoundaryPredictorCap (y : ℝ) (hy : y ≤ 1) :
    4*(1-y^2) ≤ 5*(1-y)*(1+y^2) := by
  have h : 0 ≤ 5*y^2-4*y+1 := by nlinarith [sq_nonneg (5*y-2)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hy) h]

/-- The additive predictor normal equation cancels its linear term. -/
theorem twoBoundaryPredictorNormal (v c q : ℝ) (h : q = c) :
    v-4*c+2*q = v-2*c := by rw [h]; ring

end DASHI.YM.ScalarScoreTime

namespace DASHI.YM.ScalarScoreTime

/-- The connected midpoint multiplier is a second difference. -/
theorem midpointConnectedNumerator (x : ℝ) :
    (1+x^2)-2*x = (1-x)^2 := by ring

/-- Coarsening transfers endpoint weight into the connected sector. -/
theorem midpointDyadicNumerator (x : ℝ) :
    2*x*(1+x^4)-2*x^2*(1+x^2) =
      2*x*(1-x)*(1-x^3) := by ring

theorem midpointDyadicNonneg (x : ℝ) (hx : 0 ≤ x) (h1 : x ≤ 1)
    (h3 : x^3 ≤ 1) :
    0 ≤ 2*x*(1+x^4)-2*x^2*(1+x^2) := by
  rw [midpointDyadicNumerator]
  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hx)
    (sub_nonneg.mpr h1)) (sub_nonneg.mpr h3)

/-- Scalar telescoping does not require a positive signed test measure. -/
theorem midpointScalePartition (a b c : ℝ) :
    (1-a)+(a-b)+(b-c)+c = 1 := by ring

end DASHI.YM.ScalarScoreTime

namespace DASHI.YM.ScalarScoreTime

/-- Disconnected anchor channel cancels with its moving vacuum coefficient. -/
theorem signedChannelSpectator (rv overlap : ℝ) :
    (rv-rv)*overlap/2 = 0 := by ring

/-- Full collective signed channel slopes at large temporal coupling. -/
theorem signedChannelCollective :
    (31/105 : ℝ) + 1/60 - 1/4 + 3/28 = 71/420 := by norm_num

/-- The adverse lowest-band slope exceeds the magnitude of the favourable
shared-link singlet for the collective state. -/
theorem signedChannelLowestExceedsSinglet :
    (1/4 : ℝ) < 31/105 := by norm_num

/-- The large-coupling lowest-band response resolves spatial adjacency. -/
theorem signedChannelLowSlope (k : ℝ) :
    (11/420 : ℝ) + k/84 -
      (1/60 - k/48 + k/112) = 1/105+k/42 := by ring

end DASHI.YM.ScalarScoreTime

namespace DASHI.YM.ScalarScoreTime

/-- Real-coordinate curl energy, one colour. Complex Fourier extension is
in the analytical owner; this is the polynomial component identity. -/
theorem collectiveCurlEnergy (x y z u v w : ℝ) :
    (x*v-y*u)^2+(x*w-z*u)^2+(y*w-z*v)^2 =
      (x^2+y^2+z^2)*(u^2+v^2+w^2)-(x*u+y*v+z*w)^2 := by ring

/-- The quadratic signed drift is favourable but its magnitude is bounded
by a multiple of the singular value at any positive fixed anisotropy. -/
theorem collectiveSoftScore (sigma t : ℝ) (hs : 0 ≤ sigma) (ht : 0 < t) :
    0 ≤ sigma/t ∧ -(sigma/t) ≤ 0 := by
  have h := div_nonneg hs (le_of_lt ht)
  exact ⟨h, neg_nonpos.mpr h⟩

/-- The three-colour Wick multiplier retains the local slow tail. -/
theorem collectiveWickScale (n c : ℝ) :
    n^8*(6*c^2) = 6*(n^4*c)^2 := by ring

/-- Constant commuting axes give zero quartic cross-product loss. -/
theorem collectiveCommutingQuartic (x y z k : ℝ) :
    (x*(k*y)-y*(k*x))^2+(x*(k*z)-z*(k*x))^2+
      (y*(k*z)-z*(k*y))^2 = 0 := by ring

end DASHI.YM.ScalarScoreTime


namespace DASHI.YM.ScalarScoreTime

/-- Population bridge expectations have the same unnormalized overlap. -/
theorem windingBridgeBalance (a b z0 z1 c : ℝ)
    (ha : a*z0 = c) (hb : b*z1 = c) : a*z0 = b*z1 :=
  ha.trans hb.symm

/-- Denominator-cleared harmonic overlap chord remainder. -/
theorem windingHarmonicChord (l r u : ℝ) :
    r*(1+l)*(1+u)-(r+l*u)*(1+r) = (r-l)*(u-r) := by ring

/-- The chord residual is nonnegative on the likelihood range. -/
theorem windingHarmonicChordNonneg (l r u : ℝ)
    (hl : l ≤ r) (hu : r ≤ u) :
    0 ≤ r*(1+l)*(1+u)-(r+l*u)*(1+r) := by
  rw [windingHarmonicChord]
  exact mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)

/-- Sharp symmetric range bound after writing x=sqrt(l*u). -/
theorem windingHarmonicSharp (x k : ℝ) :
    (1+x^2)*(2+k)-2*(1+x^2+x*k) = k*(x-1)^2 := by ring

/-- Equal endpoint log normalizers have no post-marginal interpolation cost. -/
theorem windingPostMarginalFlat (l s : ℝ) : (1-s)*l+s*l = l := by ring

/-- Both even corners and both odd corners give the complete signed pressure. -/
theorem windingFourCorner (a b c d : ℝ) (he : d = a) (ho : c = b) :
    a+d-b-c = 2*(a-b) := by rw [he,ho]; ring

end DASHI.YM.ScalarScoreTime


namespace DASHI.YM.ScalarScoreTime

/-- The denominator-free sharp comparison used for the shared-half
likelihood bound, with x the square root of the normalized purity. -/
theorem sharedHalfPuritySquare (x : ℝ) :
    2*x^3 ≤ x^2*(1+x^2) := by
  nlinarith [mul_nonneg (sq_nonneg x) (sq_nonneg (1-x))]

/-- Arithmetic of the actual shared-half chi-square bound. The trace
identity and moment inequality are in the analytical owner. -/
theorem sharedHalfLikelihoodBound (s2 s3 : ℝ) (hs : 0 < s2)
    (h : 2*s3 ≤ s2*(1+s2)) :
    s3/s2^2 - 1 ≤ (1-s2)/(2*s2) := by
  have hd : 0 < 2*s2^2 := by positivity
  apply (mul_le_mul_right hd).mp
  calc
    (s3/s2^2-1)*(2*s2^2) = 2*s3-2*s2^2 := by
      field_simp [ne_of_gt hs] <;> ring
    _ ≤ s2*(1-s2) := by nlinarith [h]
    _ = ((1-s2)/(2*s2))*(2*s2^2) := by
      field_simp [ne_of_gt hs] <;> ring

/-- Complete pointwise score residual: neither nonlinear score error nor
marked derivative error is discarded. One colour; sum in the analytical owner. -/
theorem sharedHalfBulkResidual (f x v es ed j : ℝ) :
    f^2/2+j = v/2+(x*(x+es)-(v+ed))/2+
      (j+(f^2-x^2-x*es+ed)/2) := by ring

end DASHI.YM.ScalarScoreTime


namespace DASHI.YM.ScalarScoreTime

/-- Scalar coefficient of the fibre-graph Hessian at flat, where the
cross block vanishes. Matrix trace and coarea are in WholeCut §66. -/
theorem forwardConstraintGraphJet (a a2 b c k : ℝ) :
    (a2-4*b*c+2*c^2*k-a^2)/2 =
      (a2-a^2)/2-2*b*c+k*c^2 := by ring

/-- The two-relative-leg third-order source vanishes when the linear
relative direction has died and the commuting repeated jet is zero.
This is the scalar coefficient identity, not the native map proof. -/
theorem repeatedRelativeDeposit (a b c u w m n : ℝ)
    (hw : w = 0) (hn : n = 0) :
    a*u*w^2 + 2*b*w*m + c*u*n = 0 := by rw [hw, hn]; ring

/-- Per-column fourth-power gain is exactly spent by shell multiplicity. -/
theorem forwardShellPopulation (s L : ℝ) (hs : s ≠ 0) (hL : L ≠ 0) :
    (s/L)^4*(L/s)^4 = 1 := by field_simp [hs,hL] <;> ring

end DASHI.YM.ScalarScoreTime


namespace DASHI.YM.ScalarScoreTime

/-- Scalar instance of the same-saddle Schur determinant multiplication;
the actual matrix/coarea identity is in WholeCut §67. -/
theorem adjacentSchurScalar (a h e : ℝ) (ha : a ≠ 0) :
    a*(h-e^2/a) = a*h-e^2 := by
  field_simp [ha] <;> ring

/-- The common fine Haar factor cancels in the logarithmic subtraction. -/
theorem adjacentCommonDensity (d1 d2 jf jy jq : ℝ) :
    (d2-jf+jq)-(d1-jf+jy) = d2-d1-jy+jq := by ring

/-- The sign of the topology difference, not the separate signs, determines
the conditional log-weight contribution. -/
theorem adjacentWindingLogSign (s l : ℝ) (h : 2*s < l) :
    0 < -(2*s-l) := by linarith

end DASHI.YM.ScalarScoreTime


namespace DASHI.YM.ScalarScoreTime

/-- Bounded conditional difference: convert its L1 estimate to the
L2 estimate used with the exact shared-half likelihood. -/
theorem sharedRetainedSquareCap (x M : ℝ) (hx : |x| ≤ 2*M) :
    x^2 ≤ 2*M*|x| := by
  calc
    x^2 = |x|^2 := by rw [sq_abs]
    _ = |x|*|x| := by ring
    _ ≤ 2*M*|x| := mul_le_mul_of_nonneg_right hx (abs_nonneg x)

/-- Consume the actual L1-to-L2 estimate in a squared likelihood bound. -/
theorem sharedRetainedLikelihoodCap (d chi e M eps : ℝ)
    (hc : 0 ≤ chi) (hd : d^2 ≤ chi*e) (he : e ≤ 2*M*eps) :
    d^2 ≤ chi*(2*M*eps) :=
  hd.trans (mul_le_mul_of_nonneg_left he hc)

/-- Cover difference is the odd-deck trace; equal low-order traces cancel. -/
theorem sharedRetainedDeckCancel (p m : ℝ) (h : p = m) :
    2*p-(p+m) = 0 := by rw [h]; ring

end DASHI.YM.ScalarScoreTime


namespace DASHI.YM.ScalarScoreTime

/-- Scalar first-crossing barrier in the Bessel ratio proof.
The analytic Riccati argument is in thermal E2. -/
theorem electricRatioBarrier (alpha invbeta c : ℝ)
    (ha : 0 ≤ alpha) (ha2 : alpha ≤ 2)
    (hb : invbeta ≤ 1/4) (hc : 1 ≤ c) :
    -8*c + alpha^2 + 4*invbeta ≤ -3 := by
  have hs : 0 ≤ (2-alpha)*(2+alpha) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

end DASHI.YM.ScalarScoreTime


namespace DASHI.YM.ScalarScoreTime

/-- Oriented electric jump split: the connected gradient does not account
for the entire mixed insertion unless the skew is also retained. -/
theorem electricBridgeOrientedSplit (fx fy gx gy : ℝ) :
    fx*gx+fy*gy-2*fx*gy =
      (fx-fy)*(gx-gy)+(fy*gx-fx*gy) := by ring

/-- Single ordered edge of the electric conditional-intensity dissipation. -/
theorem electricBridgeSquareDifference (fx fy : ℝ) :
    (fx^2-fy^2)+2*fy*(fy-fx) = (fx-fy)^2 := by ring

theorem electricBridgeSlowBudget (rho : ℝ) :
    1-rho^2 ≤ 2*(1-rho) := by
  nlinarith [sq_nonneg (1-rho)]

end DASHI.YM.ScalarScoreTime


namespace DASHI.YM.ScalarScoreTime

/-- Combine the magnetic log-ratio current, electric skew and mixed
gradient before bounding. The real log-ratio identity t=(v-w)/(v+w)
is supplied by the analytic bridge; this is the denominator-free split. -/
theorem jointElectricMagneticEdge
    (w v fx fy gx gy c d ja je s t : ℝ)
    (hs : s = w + v) (ht : s*t = v-w) :
    ja*d*(v*(fy*gx-c)-w*(fx*gy-c))/4
       + je*(w-v)*(fy*gx-fx*gy)/4
       + je*s*(fx-fy)*(gx-gy)/4 =
    ja*d*(v-w)*(fx*gx+fy*gy-2*c)/8
       + (s*ja*d-2*je*(s*t))*(fy*gx-fx*gy)/8
       + (s*je/4-ja*d*(s*t)/8)*(fx-fy)*(gx-gy) := by
  rw [ht, hs]
  ring

/-- Two adjacent electric intensity losses consume the same intermediate
value; the magnetic multiplier leaves that conditional intensity unchanged. -/
theorem jointElectricArcTelescopes (a b c : ℝ) :
    (a-b)+(b-c)=a-c := by ring

/-- The combined second jump-moment constants yield the Taylor bound. -/
theorem jointElectricMomentCoefficient (b : ℝ) (hb : 0 < b) :
    (20/b^3+20/(3*b^3))/2 ≤ 14/b^3 := by
  have hh : 0 < b^3 := by positivity
  have h : (20/b^3+20/(3*b^3))/2 = (40/3 : ℝ)/b^3 := by
    field_simp [ne_of_gt hb] <;> ring
  rw [h]
  exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hh)

end DASHI.YM.ScalarScoreTime


namespace DASHI.YM.ScalarScoreTime

theorem reciprocalTangentNumerator (x u : ℝ) :
    (x+1)^2-(x+u)*(x+1)+(u-1)*(x+u)=(u-1)^2 := by ring

end DASHI.YM.ScalarScoreTime


namespace DASHI.YM.ScalarScoreTime

theorem mismatchDiagonalGradient (z l f g df dg : ℝ) :
    z*l^2+(g*df-f*dg)*(-l)+(g*df-f*dg)*(-l) =
      z*l^2-2*l*(g*df-f*dg) := by ring

end DASHI.YM.ScalarScoreTime


namespace DASHI.YM.ScalarScoreTime

/-- BC3: the shared initial conditional intensity is absent from the
signed relative loss. The conditional projection argument is in TG65. -/
theorem balancedPhysicalCellLoss (n d p m : ℝ) :
    2*(n-d)-(n-p)-(n-m)=p+m-2*d := by ring

/-- Common and relative cell motion have different squared multipliers. -/
theorem balancedPhysicalCellMultiplier (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (x-y)^2/(x*y)=x/y+y/x-2 := by
  field_simp [ne_of_gt hx, ne_of_gt hy] <;> ring

/-- The midpoint defect includes both endpoint terms, not just a local
middle fluctuation. This is the scalar polarized expansion. -/
theorem physicalCellMidpointSquare (x y z : ℝ) :
    (x+y-2*z)^2=(x-y)^2+4*(x-z)*(y-z) := by ring

end DASHI.YM.ScalarScoreTime


namespace DASHI.YM.ScalarScoreTime

/-- TG68: the combined time and spatial reflection reverses the
curvature contrast and preserves the first contrast. -/
theorem midpointReflectionParity (a b c d e : ℝ) :
    (-e)-2*(-c)+(-a) = -(a-2*c+e) ∧ (-d)-(-b) = b-d := by
  constructor <;> ring

/-- Paired equally weighted histories cancel the signed midpoint defect. -/
theorem midpointReflectionCancellation (w U : ℝ) :
    w*U+w*(-U)=0 := by ring

/-- Scalar endpoint contrast in the frozen regular tangent geometry. -/
theorem midpointEndpointNormalForm (m d s : ℝ) :
    -((m+d-s)^2-(m-d-s)^2)/2 = -2*(m-s)*d := by ring

/-- Raw midpoint fluctuation and squared conditional mean are distinct. -/
theorem midpointVarianceSubtraction (q mean variance : ℝ)
    (h : q = variance+mean^2) : mean^2=q-variance := by linarith

end DASHI.YM.ScalarScoreTime


namespace DASHI.YM.ScalarScoreTime

/-- TG69: quartic angular energy is a sum of squared transverse areas. -/
theorem homogeneousAngularEnergy (a b c d e f : ℝ) :
    (a*e-b*d)^2+(a*f-c*d)^2+(b*f-c*e)^2 =
    (a^2+b^2+c^2)*(d^2+e^2+f^2)-(a*d+b*e+c*f)^2 := by ring

/-- The normalized radial trial off-diagonal vanishes at the variational scale.
This is the denominator-free identity, not a spectral theorem. -/
theorem homogeneousRadialOffDiagonal (z : ℝ) (hz : z^3 = 2) :
    -3*z^3+6=0 := by rw [hz]; norm_num

theorem homogeneousRadialUpper (z : ℝ) :
    13*z/4+21*z/8=47*z/8 := by ring

/-- Exact coherent transition multiplication (TG68 receiver). -/
theorem homogeneousCoherentTransition (x y : ℝ) :
    x*y*(x-y)^2*(x-y)^2=(x*y)*(x-y)^4 := by ring

/-- Physical scaling of the quartic term in the reduced model. -/
theorem homogeneousDilation (s a : ℝ) (hs : s ≠ 0) :
    a*s^4/s^3=a*s := by field_simp [hs] <;> ring

end DASHI.YM.ScalarScoreTime


namespace DASHI.YM.ScalarScoreTime

/-- TG70: determinant of the two-axis transverse restriction. -/
theorem adjointTwoAxisDiscriminant (a b d : ℝ) :
    (a+b)^2-((a-b)^2+4*a*b*d^2)=4*a*b*(1-d^2) := by ring

/-- Numerator of the strict Riccati subsolution residual t/(t+4). -/
theorem adjointRiccatiSubsolution (t : ℝ) :
    (t+4)^2-3*(t+4)-t^2-4=5*t := by ring

/-- Conditional adaptation cost, after Minkowski and before integration. -/
theorem adjointAdaptiveYoung (x y : ℝ) :
    (x+2*y)^2 ≤ 2*x^2+8*y^2 := by
  nlinarith [sq_nonneg (x-2*y)]

/-- Conditional-mean estimate plus orthogonal fluctuation. -/
theorem adjointAdaptiveVariance (eta n m v d : ℝ)
    (hn : n=m+v) (h : eta*m ≤ 2*d+8*v) :
    eta*n ≤ 2*d+(8+eta)*v := by
  rw [hn, mul_add]
  linarith

/-- Spatial loop assembly with the actual xy multiplicity. -/
theorem adjointSpatialAssembly (eta n d g v : ℝ)
    (hv : 0 ≤ v) (he : eta ≤ 2)
    (h : eta*n ≤ 2*d+(8+eta)*v) (hd : d ≤ 8*g) :
    eta*n ≤ 16*g+10*v := by
  have hprod : eta*v ≤ 2*v := mul_le_mul_of_nonneg_right he hv
  linarith [h,hd,hprod]

end DASHI.YM.ScalarScoreTime


namespace DASHI.YM.ScalarScoreTime

/-- TG71: at the putative Riccati crossing s=1, the squared
root is strictly above (t-1/2)^2. Analytic first crossing in TG71. -/
theorem neutralScoreCrossingSquare (t : ℝ) :
    t^2-t+1-(t-1/2)^2=3/4 := by ring

/-- At a critical point of s, the actual scalar curvature is positive
under the established strict 0<s<1 bounds. -/
theorem neutralScoreCriticalCurvature (s t : ℝ)
    (hs0 : 0 ≤ s) (hs1 : s < 1) (ht : 0 < t) :
    0 < 2*(1-s^2)/t := by
  have h : 0 < (1-s)*(1+s) :=
    mul_pos (sub_pos.mpr hs1) (by linarith)
  have h' : 0 < 1-s^2 := by nlinarith [h]
  exact div_pos (mul_pos (by norm_num) h') ht

/-- Full local mark after subtracting the aligned reference. The
same scalar identity applies to s=(t*m)' for the log-coupling tangent. -/
theorem neutralAlignedMarkSplit (beta m M alpha : ℝ) :
    beta*(1-m*alpha)-beta*(1-M) =
      m*(beta*(1-alpha))+beta*(M-m) := by ring

/-- The full generated isotropic score keeps the constant reference
separate from the actual retained classical deficit and Xi correction. -/
theorem neutralGeneratedScoreSplit (T t m M : ℝ) :
    T-t*m=(T-t)-(T*(1-M)-t*(1-m))+T*(1-M) := by ring

/-- Moving marks: common explicit scaling cancels in the ratio after
the centered expectation. This is the local product-rule algebra of NS1. -/
theorem neutralPairedMovingMark (a b c d qa qb qc qd ea eb ec ed R : ℝ) :
    (a-qa+ea)*b+a*(b-qb+eb)-
      R*((c-qc+ec)*d+c*(d-qd+ed)) =
    2*(a*b-R*c*d)-(qa*b+a*qb-R*(qc*d+c*qd))+
      (ea*b+a*eb-R*(ec*d+c*ed)) := by ring

end DASHI.YM.ScalarScoreTime


namespace DASHI.YM.ScalarScoreTime

/-- TG72: the Gaussian radial moment insertion cancels the leading
amplitude and multiplies the degree 2k contribution by -k.
The moment recurrence and compact integration are in the analytical owner. -/
theorem componentGaussianInsertion (d k m next : ℝ)
    (h : next = (d/2+k)*m) :
    (d/2)*m-next = -k*m := by rw [h]; ring

/-- The weighted component derivative partitions the score into the
classical part and its signed remainder; the common center disappears. -/
theorem componentCenteredScore (a b r s mu : ℝ)
    (h : a = mu*b) :
    a*r+b*s-mu*b*r = b*s := by rw [h]; ring

/-- TG72 paired mark product: the common explicit scale cancels, but
both geometry-dependent mark offsets survive. -/
theorem componentMovingMark (u v q r e f : ℝ) :
    (u-q+e)*v+u*(v-r+f)-2*u*v =
      -(q*v+u*r)+(e*v+u*f) := by ring

/-- Rough budget absorption at order two, after the analytic log estimate. -/
theorem componentRoughScoreAbsorption (b l x : ℝ)
    (hb : 0 < b) (hl : b ≤ l) (hx : 0 ≤ x) :
    b^2*x ≤ l^2*x := by
  have hl0 : 0 ≤ l := le_trans (le_of_lt hb) hl
  have hsq : b^2 ≤ l^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (add_nonneg hl0 (le_of_lt hb))]
  exact mul_le_mul_of_nonneg_right hsq hx

end DASHI.YM.ScalarScoreTime


namespace DASHI.YM.ScalarScoreTime

/-- TG73: the exact primal-dual scalar energy, once the block constraints
and saturation have been established in the analytical owner. -/
theorem antipodalStarDualSaturation (m s q : ℝ)
    (h : q = s) : m-q/2 = m-s/2 := by rw [h]

/-- Complete neighbouring classical profile, including every affected
singleton and untouched plaquette. -/
theorem antipodalCompleteProfile (c t : ℝ) :
    32*(1-c)*(c+2)+24*(1-c)+24*(1-t) =
      (1-c)*(32*c+88)+24*(1-t) := by ring

/-- Even branch simplification. -/
theorem antipodalEvenProfile (c : ℝ) :
    (1-c)*(32*c+88)+24*(1-c) = (1-c)*(32*c+112) := by ring

/-- Odd branch cannot lower the complete profile on the admitted curve. -/
theorem antipodalOddSlope (c s : ℝ)
    (hc : 0 ≤ c) (hs : 0 < s) (hcs : c ≤ s) :
    0 < (64*c+56)*s-24*c := by
  nlinarith [mul_nonneg hc (le_of_lt hs)]

/-- Replacing a smooth classical trial by its true minimum moves the
difference into the same signed residual, not a second score. -/
theorem antipodalScoreReplacement (u a m r : ℝ) :
    u-a-r = u-m-(r+a-m) := by ring

end DASHI.YM.ScalarScoreTime


namespace DASHI.YM.ScalarScoreTime

/-- TG74: the two real coordinates of a cubic-root character retain
the full norm; zero is not the unit neutral phase. -/
theorem cyclicThreeWeightNorm (a b c : ℝ) :
    (a-c)^2-(a-c)*(b-c)+(b-c)^2 =
      ((a-b)^2+(a-c)^2+(b-c)^2)/2 := by ring

/-- Multiplication of conjugate-character coordinates in R[zeta]. -/
theorem cyclicEisensteinNormProduct (a b c d : ℝ) :
    (a*c-b*d)^2-(a*c-b*d)*(a*d+b*c-b*d)+(a*d+b*c-b*d)^2 =
      (a^2-a*b+b^2)*(c^2-c*d+d^2) := by ring

/-- Sharp three-weight contraction after clearing the positive
denominators. The original cut measure is handled in TG74/ZC1. -/
theorem cyclicSharpCutNumerator (R t : ℝ)
    (hR : 1 ≤ R) (ht : 1 ≤ t) (htR : t ≤ R) :
    (R+2)^2*(R^2+1+t^2-R-t-R*t) ≤ (R-1)^2*(R+1+t)^2 := by
  have h1 : 0 ≤ (R-1)^2*(R+1) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  have h2 : 0 ≤ (2*R+1)*(R-t) :=
    mul_nonneg (by linarith) (sub_nonneg.mpr htR)
  have h3 : 0 ≤ 3*(t-1)*((R-1)^2*(R+1)+(2*R+1)*(R-t)) :=
    mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr ht))
      (add_nonneg h1 h2)
  have he :
      (R-1)^2*(R+1+t)^2-(R+2)^2*(R^2+1+t^2-R-t-R*t) =
      3*(t-1)*((R-1)^2*(R+1)+(2*R+1)*(R-t)) := by ring
  apply sub_nonneg.mp
  rw [he]
  exact h3

end DASHI.YM.ScalarScoreTime


namespace DASHI.YM.ScalarScoreTime

/-- TG75: sorted square-root orbit polynomial, before normalization. -/
theorem cyclicEndpointLowerPolynomial (u v z : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : 0 ≤ z) :
    0 ≤ u^4+5*u^3*v+6*u^3*z+5*u^2*v^2+14*u^2*v*z+
      5*u^2*z^2+6*u*v^2*z+5*u*v*z^2+4*v^3*z+5*v^2*z^2 := by
  positivity

/-- Weighted Cauchy identity for the upper phase bound. -/
theorem cyclicEndpointUpper (a c : ℝ) :
    (2*a+c)^2 ≤ (9/2)*(a^2+2*c^2) := by
  nlinarith [sq_nonneg (a-4*c)]

/-- Convert the original two and three thermal moments into defects. -/
theorem cyclicEndpointDefect (p q : ℝ)
    (hlo : p^2 ≤ q) (hhi : q ≤ p) :
    1-p ≤ 1-q ∧ 1-q ≤ 2*(1-p)-(1-p)^2 := by
  constructor
  · linarith
  · nlinarith

/-- Excited score coefficient bound in the exact signed comparison. -/
theorem cyclicEndpointScoreCoefficient (e w c : ℝ)
    (hw : 0 ≤ w) (hw' : w ≤ e) (hc : 0 ≤ c) (hc' : c ≤ e) :
    |w-c| ≤ e := by
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end DASHI.YM.ScalarScoreTime


namespace DASHI.YM.ScalarScoreTime

/-- TG76: weighted complete profile is exactly linear in the two bare
couplings after the original constrained component minima. -/
theorem weightedAntipodalProfile (b s c m : ℝ) :
    b*(24*(1-c)+12*(1-c)+12*(1-m))+
      s*(8*(1-c)*(4*c+5)+12*(1-c)+12*(1-m)) =
    b*(36*(1-c)+12*(1-m))+s*((1-c)*(32*c+52)+12*(1-m)) := by ring

/-- Complete odd-branch spatial slope, not the isolated root-star slope. -/
theorem weightedAntipodalSpatialSlope (c t : ℝ)
    (hc : 0 ≤ c) (ht : 0 < t) (hct : c ≤ t) :
    0 < (64*c+20)*t-12*c := by
  nlinarith [mul_nonneg hc (le_of_lt ht)]

theorem weightedAntipodalTemporalSlope (c t : ℝ)
    (ht : 0 < t) (hct : c ≤ t) :
    0 < 36*t-12*c := by linarith

/-- Numerator factor on the strict regular even branch. -/
theorem anisotropicEntropyFactor (u y : ℝ)
    (hu : 0 ≤ u) (hu' : u < 1) (hy : 0 ≤ y) (hy' : y ≤ 1/3) :
    0 < 4*u^2*y-3*u*y-u+2 := by
  have h1 : 0 ≤ u^2*y := mul_nonneg (sq_nonneg _) hy
  have h2 : 0 ≤ u*(1-3*y) := mul_nonneg hu (by linarith)
  nlinarith

/-- Complete leading small-angle coefficient numerator is strictly negative. -/
theorem anisotropicCompleteWeakAngle (x : ℝ) (hx : 0 ≤ x) :
    2*(1-x)-(9/2)*(1+2*x) < 0 := by linarith

end DASHI.YM.ScalarScoreTime


namespace DASHI.YM.ScalarScoreTime

/-- TG77: polynomial upper envelope of the purity-weighted likelihood norm. -/
theorem thermalPurityLikelihoodEnvelope (u : ℝ) (hu : 0 ≤ u) :
    u^3*(1-u) ≤ 27/256 := by
  have h : 0 ≤ (u-3/4)^2*(u^2+u/2+3/16) :=
    mul_nonneg (sq_nonneg _) (by positivity)
  calc
    u^3*(1-u) = 27/256-(u-3/4)^2*(u^2+u/2+3/16) := by ring
    _ ≤ 27/256 := by linarith

/-- CE1: normalization correction is retained in the vacuum score evolution. -/
theorem vacuumConnectedNormalization (t m e r : ℝ) :
    t*(e-t*m^2-r)+(t*m)^2 = t*(e-r) := by ring

/-- CE3: short/long normalization after conversion to the actual purity defect. -/
theorem topologyConnectedNormalization (t q m e r : ℝ) :
    q*(2*t*(e-t*m^2-r)-(2*t*m)^2) =
      2*t*q*(e-r)-(3/2)*q*(2*t*m)^2 := by ring

/-- Both longer-time and normalization terms are favorable in the upper curvature. -/
theorem topologyCompensatingTails (t q r v : ℝ)
    (ht : 0 ≤ t) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    -2*t*q*r-(3/2)*q*v^2 ≤ 0 := by
  have h1 : 0 ≤ 2*t*q*r := by positivity
  have h2 : 0 ≤ (3/2 : ℝ)*q*v^2 := by positivity
  linarith

end DASHI.YM.ScalarScoreTime


namespace DASHI.YM.ScalarScoreTime

/-- TG78: squared mixed quaternion derivative, after imaginary norm identity. -/
theorem mixedWardQuaternionLower (c v : ℝ)
    (h : c^2+v=1) : 2 ≤ 3*c^2+2*v := by
  nlinarith [sq_nonneg c]

/-- Exact product lower bound for a vacuum-excited coefficient. -/
theorem vacuumMixedCompensation (p q e Q : ℝ)
    (he : 0 ≤ e) (he' : e ≤ 1/2)
    (hp : p = 1-e) (hq : 0 ≤ q) (hq' : q ≤ e)
    (hQ : e*(1-2*e) ≤ p-Q) :
    e*(1-2*e)^2 ≤ (p-q)*(p+q-Q) := by
  have h1 : 0 ≤ 1-2*e := by linarith
  have h2 : 1-2*e ≤ p-q := by linarith
  have h3 : e*(1-2*e) ≤ p+q-Q := by linarith
  calc
    e*(1-2*e)^2 = (1-2*e)*(e*(1-2*e)) := by ring
    _ ≤ (p-q)*(e*(1-2*e)) := mul_le_mul_of_nonneg_right h2 (mul_nonneg he h1)
    _ ≤ (p-q)*(p+q-Q) := mul_le_mul_of_nonneg_left h3 (le_trans h1 h2)

end DASHI.YM.ScalarScoreTime


namespace DASHI.YM.ScalarScoreTime

/-- TG79: fourth coefficient of a scalar log of a trace-exponential series. -/
theorem thermalFourthConnectedCoefficient (t j m1 m2 : ℝ) :
    24*(t*j/24+t^2*m2/8-(t*m1/2)^2/2) =
      t*j+3*t^2*(m2-m1^2) := by ring

/-- Exact variance coefficient from the original degree-twelve adjacency. -/
theorem thermalBandFourthCoefficient :
    (3:ℝ)*(12/84^2)=1/196 := by norm_num

/-- Fast pair remainder with actual ordered thermal weights. -/
theorem thermalFastPairRemainder (hi lo rem cap : ℝ)
    (hl : 0 ≤ lo) (hord : lo ≤ hi) (hr : 0 ≤ rem)
    (hcap : rem ≤ cap) :
    0 ≤ (hi-lo)*rem ∧ (hi-lo)*rem ≤ hi*cap := by
  have hhi : 0 ≤ hi := le_trans hl hord
  constructor
  · exact mul_nonneg (sub_nonneg.mpr hord) hr
  · calc
      (hi-lo)*rem ≤ hi*rem := mul_le_mul_of_nonneg_right (by linarith) hr
      _ ≤ hi*cap := mul_le_mul_of_nonneg_left hcap hhi

/-- TB3 keeps the signs of both fast tails. -/
theorem thermalFastSignedRemainder (p n u : ℝ)
    (hp : 0 ≤ p) (hp' : p ≤ 2*u)
    (hn : 0 ≤ n) (hn' : n ≤ 4*u) :
    -4*u ≤ p-n ∧ p-n ≤ 2*u := by constructor <;> linarith

/-- TB5 scalar coefficient in the mixed derivative of the squared density. -/
theorem thermalMixedDensityCoefficient (b x : ℝ) :
    2*(2*b*x)^2+2*(5*b^2*x)=b^2*(8*x^2+10*x) := by ring

end DASHI.YM.ScalarScoreTime


namespace DASHI.YM.ScalarScoreTime

/-- TG80: exact removal of a shared contact variance from a quadratic score. -/
theorem commonWardContactResidual (v w k a : ℝ) (h : a*k = 1) :
    v - 2*a*w^2 + a^2*k*w^2 = v - a*w^2 := by
  calc
    v - 2*a*w^2 + a^2*k*w^2 =
      v - 2*a*w^2 + (a*k)*(a*w^2) := by ring
    _ = v - a*w^2 := by rw [h]; ring

theorem commonWardContactCancellation (v₁ v₂ c : ℝ) :
    (v₁-c)-(v₂-c) = v₁-v₂ := by ring

/-- Multiplication of the two doubled-period weighted upper bounds. -/
theorem doubledWardWeightedProduct (l w L W : ℝ)
    (hl : 0 ≤ l) (hw : 0 ≤ w) (hL : l ≤ L) (hW : w ≤ W) :
    l*w ≤ L*W := by
  calc
    l*w ≤ L*w := mul_le_mul_of_nonneg_right hL hw
    _ ≤ L*W := mul_le_mul_of_nonneg_left hW (le_trans hl hL)

end DASHI.YM.ScalarScoreTime


namespace DASHI.YM.ScalarScoreTime

/-- TG81: compare on the adjacent retained slice before squaring.
The exterior-measurable term cancels in the actual conditional integral. -/
theorem starBridgeSquareDifference (x y : ℝ) :
    x^2-y^2 = 2*y*(x-y)+(x-y)^2 := by ring

theorem starBridgeSquareEnvelope (x g : ℝ) :
    (x-g)^2 ≤ 2*x^2+2*g^2 := by
  nlinarith [sq_nonneg (x+g)]

/-- Scalar three-term conditional Gram envelope. -/
theorem starConditionalGramEnvelope (x y z : ℝ) :
    (x+y+z)^2 ≤ 3*(x^2+y^2+z^2) := by
  nlinarith [sq_nonneg (x-y), sq_nonneg (x-z), sq_nonneg (y-z)]

/-- Actual slice-variance splitting; the conditional centering belongs
to the original stationary bridge, not the excited diagonal lift. -/
theorem starVarianceResidual (x c m v : ℝ) :
    (x-m)^2-(v+(c-m)^2) =
      ((x-c)^2-v)+2*(c-m)*(x-c) := by ring

/-- Nonnegative occupation times the forward loss has no inverse r. -/
theorem starForwardLoss (p r : ℝ)
    (hp : 0 ≤ p) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    0 ≤ p*(1-r) ∧ p*(1-r) ≤ p := by
  constructor
  · exact mul_nonneg hp (sub_nonneg.mpr hr')
  · simpa using mul_le_mul_of_nonneg_left (show 1-r ≤ 1 by linarith) hp

/-- The weighted doubled loss after the elementary geometric bound. -/
theorem starDoubledLoss (p p0 l cap : ℝ)
    (hp : 0 ≤ p) (hp0 : 0 ≤ p0) (hl : 0 ≤ l) (h : l ≤ cap) :
    p*p0*l ≤ p*p0*cap :=
  mul_le_mul_of_nonneg_left h (mul_nonneg hp hp0)

end DASHI.YM.ScalarScoreTime

namespace DASHI.YM.ScalarScoreTime

/-- TG82. Moving the reference predictor costs its distance d.
u is the accumulated squared loss, x the previous residual norm. -/
theorem switchBudget (u x d b y : ℝ) (hu : 0 ≤ u) (hb : 0 ≤ b)
    (hd : 0 ≤ d) (hy : 0 ≤ y) (hxy : y ≤ x+d)
    (h : u+x^2 ≤ b^2) : u+y^2 ≤ (b+d)^2 := by
  have hx : x ≤ b := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) hd,
    mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ x+d+y by linarith)]

/-- Scalar spectral integrand of twice the initial prediction error
minus squared predictor separation, t the m-step multiplier. -/
theorem endpointSeparation (t : ℝ) :
    2*(1-t^2)-2*t^2*(1-t^2) = 2*(1-t^2)^2 := by ring

/-- Removing the inverse transfer powers leaves a positive difference square. -/
theorem endpointTilt (y z : ℝ) :
    (y^2+z^2)/2 - (y-z)^2/2 = y*z := by ring

/-- Two equal-mass positive corrections tested on a bounded observable. -/
theorem forwardRange (a j l b c : ℝ)
    (hj : 0 ≤ j) (hl : 0 ≤ l) (hj' : j ≤ b) (hl' : l ≤ b)
    (h : c = a+l-j) : |c-a| ≤ b := by
  rw [abs_le]
  constructor <;> linarith

end DASHI.YM.ScalarScoreTime

namespace DASHI.YM.ScalarScoreTime

/-- TG84. Tangent modulus squared of either nonconstant spatial Fourier
coefficient on the centred three-coordinate plane, with denominators cleared. -/
theorem spatialTangent (x y z : ℝ) (h : x+y+z = 0) :
    (2*x-y-z)^2 + 3*(y-z)^2 = 6*(x^2+y^2+z^2) := by
  have hz : z = -x-y := by linarith
  rw [hz]
  ring

/-- The first-order term survives the quadratic remainder on the unit ball. -/
theorem spatialFrameFloor (r a b : ℝ) (hr : 0 ≤ r) (h1 : r ≤ 1)
    (ha : 2*r/5 ≤ a) (hb : b ≤ r^2/6) :
    r/5 ≤ a-b := by
  nlinarith [mul_nonneg hr (sub_nonneg.mpr h1)]

end DASHI.YM.ScalarScoreTime


namespace DASHI.YM.ScalarScoreTime

/-- TG85: a positive product moment dominates the weight of a band.
Here r and s denote the already-powered nonnegative lower multipliers. -/
theorem jointTransferBandProduct (r s y z w : ℝ)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hw : 0 ≤ w)
    (hy : r ≤ y) (hz : s ≤ z) :
    r*s*w ≤ y*z*w := by
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hy hz hs (le_trans hr hy)) hw

/-- Adding the positive folded return cannot reduce the moment. -/
theorem jointTransferFoldPositive (y z w : ℝ)
    (hz : 0 ≤ z) (hw : 0 ≤ w) :
    y*w ≤ (y+z)*w := by
  exact mul_le_mul_of_nonneg_right (by linarith) hw

/-- Transverse pair differences in the centred physical chart. -/
theorem jointTransverseSquares (x y z : ℝ) (h : x+y+z=0) :
    (x-y)^2+(y-z)^2+(z-x)^2=3*(x^2+y^2+z^2) := by
  have hz : z = -x-y := by linarith
  rw [hz]
  ring

end DASHI.YM.ScalarScoreTime

namespace DASHI.YM.ScalarScoreTime

/-- TG86. Signed overlap after the whole collar chain.
w is the inner projection norm and t the retained outer norm. -/
theorem tubeOuterRetention (w t e a b : ℝ) (hw : 0 < w)
    (he : 0 ≤ e) (hb : b ≤ w) (ha : a ≤ t)
    (hloss : w^2 - a ≤ e*b) : w-e ≤ t/w := by
  apply (le_div_iff₀ hw).2
  nlinarith [mul_le_mul_of_nonneg_left hb he]

/-- Orthogonal shell splitting with the spatial cost already squared. -/
theorem tubeUnpaidMass (d inner shell q c energy : ℝ)
    (hs : inner = shell + q) (hq : q ≤ c * energy) :
    d - c * energy ≤ (d - inner) + shell := by
  linarith

end DASHI.YM.ScalarScoreTime


namespace DASHI.YM.ScalarScoreTime

/-- TG87: exponential-tail second-moment envelope. -/
theorem privateStarScoreEnvelope (L : ℝ) (hL : 0 ≤ L) :
    L^2 + 2*L + 2 ≤ (L+2)^2 := by nlinarith

/-- Normalized coefficient norm for the complete U,V response. -/
theorem normalizedContrastCoefficient (E D N r : ℝ)
    (hN : N = E+D) (hr : r*N = E) :
    (1-r)^2*E+r^2*D = N*r*(1-r) := by
  calc
    (1-r)^2*E+r^2*D = E-2*r*E+r^2*(E+D) := by ring
    _ = E-2*r*E+r^2*N := by rw [hN]
    _ = N*r*(1-r) := by rw [← hr]; ring

/-- A classifier taking values between zero and one has second moment
bounded by its first; the scalar variance bound after integration. -/
theorem normalizedClassifierVariance (r s : ℝ) (hs : s ≤ r) :
    s-r^2 ≤ r*(1-r) := by nlinarith

end DASHI.YM.ScalarScoreTime


namespace DASHI.YM.ScalarScoreTime

/-- TG88: weighted bad-event transport, after the original shared-law
probability bound, is at most the allocated squared error. -/
theorem sharedWitnessEventBudget (p P c e : ℝ)
    (hc : 0 ≤ c) (hp : p ≤ P) (h : c*P ≤ e^2) :
    c*p ≤ e^2 := by
  exact le_trans (mul_le_mul_of_nonneg_left hp hc) h

/-- TG88: divide the adaptive animal envelope by its strictly positive
bad-flag log cost. This is the undivided size form of SBW4. -/
theorem sharedWitnessAnimalBudget (ell b c m j : ℝ)
    (he : 0 < ell) (h : ell*b-c*m ≤ j) :
    b ≤ (c*m+j)/ell := by
  apply (le_div_iff₀ he).2
  linarith

/-- The combined common boundary score cancels in the normalized direction. -/
theorem sharedWitnessRadialCancellation (u v N r s : ℝ)
    (hN : N=u+v) (hr : r*N=u) :
    (1-r)*u*s-r*v*s=0 := by
  have h : (1-r)*u-r*v=0 := by nlinarith
  calc
    (1-r)*u*s-r*v*s = ((1-r)*u-r*v)*s := by ring
    _ = 0 := by rw [h]; ring

end DASHI.YM.ScalarScoreTime

namespace DASHI.YM.ScalarScoreTime

/-- TG89 CB1, after removing beta. u and v are the two original plaquette chords. -/
theorem cubeBypassCost (d u v : ℝ) :
    d*(d+u+v) ≤ 2*d^2+u^2+v^2 := by
  nlinarith [sq_nonneg (d-u), sq_nonneg (d-v), sq_nonneg u, sq_nonneg v]

/-- Positive links left on the separator per complete pitch cell. -/
theorem cubeSeparatorCount (L : ℕ) :
    4*(L+1)^3 = 3*(L+1)*L^2+L^3+(9*L^2+12*L+4) := by ring

/-- TG89, one common normalization for the two signed derivative errors. -/
theorem cubeResponseBudget (r x y a b : ℝ) (hr : 0 ≤ r) (hs : r ≤ 1)
    (hx : |x| ≤ a) (hy : |y| ≤ b) :
    |(1-r)*x-r*y| ≤ (1-r)*a+r*b := by
  have h : 0 ≤ 1-r := sub_nonneg.mpr hs
  calc
    _ ≤ |(1-r)*x| + |r*y| := abs_sub _ _
    _ ≤ _ := by
      rw [abs_mul, abs_mul, abs_of_nonneg h, abs_of_nonneg hr]
      exact add_le_add (mul_le_mul_of_nonneg_left hx h) (mul_le_mul_of_nonneg_left hy hr)

end DASHI.YM.ScalarScoreTime

namespace DASHI.YM.ScalarScoreTime

/-- TG90. Boundary normalization cancels before splitting the half score. -/
theorem tubeBoundaryCancel (e d r c b : ℝ) (hr : r*(e+d)=e) :
    (1-r)*e*b-r*d*b-((1-r)*e-r*d)*(b-c)=0 := by
  linear_combination -c * hr

/-- TG90. Exact real shift of the local score, with a = squared norm. -/
theorem tubeLocalMinimum (a b c y : ℝ) (ha : 0 < a) :
    y-b^2/a ≤ y+2*c*b+c^2*a := by
  have h : 0 ≤ (b+c*a)^2/a := div_nonneg (sq_nonneg _) ha.le
  have he : y+2*c*b+c^2*a = y-b^2/a+(b+c*a)^2/a := by
    field_simp
    <;> ring
  rw [he]
  exact le_add_of_nonneg_right h

end DASHI.YM.ScalarScoreTime


namespace DASHI.YM.ScalarScoreTime

/-- TG91: the scalar dyadic positive-band difference. -/
theorem dyadicReflectionBand (q c n s : ℝ)
    (h : 1-c=2*n^2*s*q) :
    q-q*(1+c)/2=n^2*s*q^2 := by
  linear_combination (q/2)*h

/-- Scalar form of the exact dyadic splitting of a unitary reflection. -/
theorem dyadicReflectionSplit (x y : ℝ) (h : x^2=y^2) :
    ((x-y)/2)^2+((x+y)/2)^2=x^2 := by
  nlinarith

/-- Adding a tail of weight t to a normalized two-component ratio
changes that ratio by at most t. -/
theorem dyadicRatioTail (r p q t : ℝ) (ht : 0 ≤ t)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hr : r=(1-t)*p+t*q) : |r-p| ≤ t := by
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg ht hq, mul_nonneg ht (sub_nonneg.mpr hp')]
  · nlinarith [mul_nonneg ht hp, mul_nonneg ht (sub_nonneg.mpr hq')]

end DASHI.YM.ScalarScoreTime


namespace DASHI.YM.ScalarScoreTime

/-- TG92: full-law endpoint density contributes half the conditional
score after the conditional-amplitude derivative. Scalar identity only. -/
theorem generatedEndpointScore (w dw sr sb : ℝ) :
    dw - w * (sr - sb) - w * sb / 2 =
      dw - w * (sr - sb / 2) := by ring

/-- TG92: squared perpendicular distance to the generated norm-vector
line is bounded by squared displacement times its squared norm. -/
theorem generatedAngleDistance (x y u v : ℝ) :
    (x*v-y*u)^2 ≤ ((x-u)^2+(y-v)^2)*(u^2+v^2) := by
  have h : 0 ≤ ((x-u)*u+(y-v)*v)^2 := sq_nonneg _
  nlinarith only [h, show
    ((x-u)^2+(y-v)^2)*(u^2+v^2)-(x*v-y*u)^2 =
      ((x-u)*u+(y-v)*v)^2 by ring]

end DASHI.YM.ScalarScoreTime


namespace DASHI.YM.ScalarScoreTime

/-- TG93. Common radial factor cancellation in the derivative of
a normalized squared-norm ratio; the analytic continuation is separate. -/
theorem commonRadialTangent (f df e de n dn : ℝ) :
    (f*n)*(df*e+f*de)-(f*e)*(df*n+f*dn)=f^2*(n*de-e*dn) := by
  ring

end DASHI.YM.ScalarScoreTime


namespace DASHI.YM.ScalarScoreTime

/-- TG94: combine moving-mark and endpoint terms before pairing.
The conditional independence and locality arguments are analytical. -/
theorem jointCubeScorePairing (a b h : ℝ) :
    a*h+b*h=(a+b)*h := by ring

/-- Charging the two source contributions separately loses cancellation. -/
theorem jointCubeScoreEnvelope (a b : ℝ) :
    (a+b)^2 ≤ 2*(a^2+b^2) := by
  nlinarith [sq_nonneg (a-b)]

end DASHI.YM.ScalarScoreTime


namespace DASHI.YM.ScalarScoreTime

/-- TG95: scalar joint/marginal subtraction for conditionalization.
Measure disintegration and total variation estimates are analytical. -/
theorem fullGridConditionalSubtraction (m n mu lam : ℝ) :
    m*(mu-lam) = (m*mu-n*lam)+(n-m)*lam := by ring

/-- TG95: differentiated subtraction, with the original marginal weight
on both conditional tangents. -/
theorem fullGridConditionalTangent (m n dm dn mu lam dmu dlam : ℝ) :
    m*(dmu-dlam) =
      (dm*mu+m*dmu)-(dn*lam+n*dlam)+(n-m)*dlam
        -(dm-dn)*lam-dm*(mu-lam) := by ring

end DASHI.YM.ScalarScoreTime


namespace DASHI.YM.ScalarScoreTime

/-- TG96: exact two-boundary cut plus residual decomposition. -/
theorem twoBoundaryCut (k c : ℝ) : c+(k-c)=k := by ring

/-- TG96: independent two-copy cut complement, scalar arithmetic. -/
theorem twoBoundaryUnionWeight (r : ℝ) :
    (1-r*r)*(1+r*r/2)=1-r*r/2-r^4/2 := by ring

end DASHI.YM.ScalarScoreTime


namespace DASHI.YM.ScalarScoreTime

/-- TG97: changing the three bit conventions does not change the triangle
sign product. This is arithmetic, not gauge invariance. -/
theorem replicaTriangleSwitch (a b c x y z : ℝ)
    (hx : x^2=1) (hy : y^2=1) (hz : z^2=1) :
    (a*x*y)*(b*x*z)*(c*y*z)=a*b*c := by
  calc
    _ = a*b*c*(x^2*y^2*z^2) := by ring
    _ = a*b*c := by rw [hx,hy,hz]; ring

end DASHI.YM.ScalarScoreTime

namespace DASHI.YM.ScalarScoreTime

/-- TG98 TC6. Numerator of the normalized balanced-sector response,
with three reversal classes and their actual logarithmic derivatives. -/
theorem balancedSectorResponse (a b c x y z u v w : ℝ) :
    (a+b+c)*(a*x*u+b*y*v+c*z*w) -
      (a*x+b*y+c*z)*(a*u+b*v+c*w) =
    a*b*(x-y)*(u-v)+a*c*(x-z)*(u-w)+b*c*(y-z)*(v-w) := by
  ring

end DASHI.YM.ScalarScoreTime

namespace DASHI.YM.ScalarScoreTime

/-- TG99 OS5–6. Pointwise slack between affinity and the posterior
variance integrand for equal sign priors, after clearing p+q.
Here x and y are the square roots of the two exterior densities. -/
theorem sheetSignVarianceSlack (x y : ℝ) :
    x*y*(x^2+y^2) - 2*x^2*y^2 = x*y*(x-y)^2 := by ring

theorem sheetBernoulliAffinity (a b c d : ℝ)
    (h : a^2+b^2=1) (k : c^2+d^2=1) :
    (a*c+b*d)^2 + (a*d-b*c)^2 = 1 := by
  calc
    _ = (a^2+b^2)*(c^2+d^2) := by ring
    _ = 1 := by rw [h,k]; ring

end DASHI.YM.ScalarScoreTime

namespace DASHI.YM.ScalarScoreTime

/-- TG101 EG2. Clearing the two-value conditional denominator. -/
theorem paddedLinkMinor (a b p q : ℝ) :
    (a^2+b^2)*(p^2+q^2) - (a*p+b*q)^2 = (a*q-b*p)^2 := by ring

/-- TG101 EG3. The replica difference has the positive cross term. -/
theorem swapDifferenceCross (x y w : ℝ) :
    w*(x+y)^2 - w*(x-y)^2 = 4*w*x*y := by ring

/-- TG101 EG8. Weighted reveal increment with denominators cleared. -/
theorem revealIncrement (l r p q : ℝ) :
    (l+r)*(r*p^2+l*q^2)-l*r*(p+q)^2=(r*p-l*q)^2 := by ring

end DASHI.YM.ScalarScoreTime

namespace DASHI.YM.ScalarScoreTime

/-- TG102 HR1. Four-channel signed fibre inversion/Parseval (unnormalized). -/
theorem repairWalshParseval (a b c d : ℝ) :
    (a+b+c+d)^2+(a-b+c-d)^2+(a+b-c-d)^2+(a-b-c+d)^2 =
      4*(a^2+b^2+c^2+d^2) := by ring

/-- TG102 HR4. Scalar shifted return square completion, with the pivot
denominator cleared. Operator positivity and source attachment are analytical. -/
theorem repairShiftedReturnSquare (c b d e x y : ℝ) :
    (d-e)*((c-e)*x^2+2*b*x*y+(d-e)*y^2) =
      ((d-e)*(c-e)-b^2)*x^2+((d-e)*y+b*x)^2 := by ring

/-- Physical clock threshold arithmetic after clearing positive denominator. -/
theorem repairPhysicalThreshold (g r : ℝ) :
    g*r*(g+r-r) = g*(g*r) := by ring

end DASHI.YM.ScalarScoreTime

namespace DASHI.YM.ScalarScoreTime

/-- TG103 WA4. The two determinant bounds meet at d = 1-c+c*r. -/
theorem wallLowerDet (c d r : ℝ) :
    (c-c*r)*(d-c*r)-c*(d-r) = c*r*(1-c+c*r-d) := by ring

theorem wallUpperDet (c d r : ℝ) :
    (c-c*r)*(d-c*r)-(1-c)*(1-d) = (1-c*r)*(d-1+c-c*r) := by ring

end DASHI.YM.ScalarScoreTime

namespace DASHI.YM.ScalarScoreTime

/-- TG104 CD2: weighted prediction error, with denominator cleared.
The measure coupling and the full-space operator comparison are analytical. -/
theorem coupledDetailSquare (p q x y z : ℝ) :
    (p+q)*(p*(x-z)^2+q*(y-z)^2)-p*q*(x-y)^2 =
      (p*(x-z)+q*(y-z))^2 := by ring

/-- Scalar shared physical clock denominator (CD6). -/
theorem sharedDetailClockDenominator (b B : ℝ) :
    B+(b-1)=b-1+B := by ring

end DASHI.YM.ScalarScoreTime

namespace DASHI.YM.ScalarScoreTime

/-- TG105 ST3: the radial rescaling bound implies the deficit difference
bound. Stochastic order and SU2 heat-bath integration remain analytical. -/
theorem separatorRadialRescaling (s sp eps : ℝ)
    (h : (1-eps)*s ≤ sp) : s-sp ≤ eps*s := by
  linarith

/-- TG105 ST4: signed centre displacement identity for a scalar inner
product with squared norm of each direction one (denominator-free). -/
theorem separatorCentreDisplacement (r t c : ℝ) :
    r^2+t^2-2*r*t*c = (r-t)^2+r*t*(2-2*c) := by ring

/-- TG105 ST6: single exact coordinate quadratic-energy completion.
The positive matrix, geometric chart and full sweep norm are analytical. -/
theorem separatorCoordinateEnergy (h x b : ℝ) (hh : h ≠ 0) :
    h*x^2+2*b*x = h*(x+b/h)^2-b^2/h := by
  field_simp
  <;> ring

end DASHI.YM.ScalarScoreTime

namespace DASHI.YM.ScalarScoreTime

/-- TG107 CU6. Scalar absorption with a positive remaining coefficient.
The cubical Hodge and quaternion derivative estimates are analytical. -/
theorem coherentCurlAbsorb (x h k r t : ℝ)
    (hx : x ≤ h + k*r + t*x) : (1-t)*x ≤ h+k*r := by
  linarith

/-- TG107 CU7. Truncated good and bad amplitudes retain the cross term
through the triangle/Young estimate. Conditional coupling is analytical. -/
theorem truncatedOverlapYoung (g e : ℝ) :
    (g+e)^2 ≤ 2*g^2+2*e^2 := by
  nlinarith [sq_nonneg (g-e)]

end DASHI.YM.ScalarScoreTime

namespace DASHI.YM.ScalarScoreTime

/- DASHI extension of TG106 PF5, Docs/physics/YMClayP408PerronFlux20261213.md
at b678a7bda. Real channels. The score Gram entries M,s,t may include
the polarized Fisher cost divided by b. The mark pairings d,e do not.
The source law and admissibility of each test field remain analytical. -/

/-- Correcting the first score by h changes both the Gram and the pairing.
The cross term survives unless the two scores are orthogonal. -/
theorem fluxDetChange (C M s t d e : ℝ) :
    C*(M+2*s+t)-(d+e)^2 - (C*M-d^2) =
      2*(C*s-d*e) + (C*t-e^2) := by ring

/-- Residual squared cost for a pair of test fields with coefficients a,z. -/
def fluxResidual (C M s t d e a z : ℝ) : ℝ :=
  C - 2*(a*d+z*e) + M*a^2 + 2*s*a*z + t*z^2

/-- Completing both squares with no divisions also handles singular Grams.
The new field contributes through the residual pairing M*e-s*d. -/
theorem fluxResidualSquares (C M s t d e a z : ℝ) :
    M*(M*t-s^2)*fluxResidual C M s t d e a z =
      (M*t-s^2)*(C*M-d^2) - (M*e-s*d)^2 +
        (M*t-s^2)*(M*a+s*z-d)^2 + ((M*t-s^2)*z-(M*e-s*d))^2 := by
  unfold fluxResidual
  ring

/-- The minimum is attained. The exact gain over one score is positive
precisely when the residual pairing is nonzero, for a positive Gram. -/
theorem fluxResidualMinimum (C M s t d e : ℝ) (hM : 0 < M) (hD : 0 < M*t-s^2) :
    IsLeast (Set.range fun p : ℝ × ℝ => fluxResidual C M s t d e p.1 p.2)
      (C-d^2/M-(M*e-s*d)^2/(M*(M*t-s^2))) := by
  have scale : 0 < M*(M*t-s^2) := mul_pos hM hD
  have base : M*(M*t-s^2)*(C-d^2/M-(M*e-s*d)^2/(M*(M*t-s^2))) =
      (M*t-s^2)*(C*M-d^2) - (M*e-s*d)^2 := by
    field_simp [hM.ne', hD.ne', scale.ne']
    <;> ring
  constructor
  · let z := (M*e-s*d)/(M*t-s^2)
    let a := (d-s*z)/M
    have first : M*a+s*z-d = 0 := by
      dsimp only [a]
      field_simp [hM.ne']
      <;> ring
    have second : (M*t-s^2)*z-(M*e-s*d) = 0 := by
      dsimp only [z]
      field_simp [hD.ne']
      <;> ring
    refine ⟨(a,z), ?_⟩
    change fluxResidual C M s t d e a z = _
    apply mul_left_cancel₀ scale.ne'
    rw [base, fluxResidualSquares, first, second]
    ring
  · rintro _ ⟨⟨a,z⟩, rfl⟩
    change _ ≤ fluxResidual C M s t d e a z
    apply (mul_le_mul_iff_right₀ scale).mp
    rw [base, fluxResidualSquares]
    exact le_trans (le_add_of_nonneg_right (mul_nonneg hD.le (sq_nonneg _)))
      (le_add_of_nonneg_right (sq_nonneg _))

end DASHI.YM.ScalarScoreTime

namespace DASHI.YM.ScalarScoreTime

/-- TG108 SV2 after multiplying by (βd)², with x=βd and y=2/β. -/
theorem packedFluxConstant (x y : ℝ) (hx : 3/2 ≤ x) (hy : y ≤ 1) :
    48 + (18+y)*x ≤ 34*x^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ 34*x+32 by linarith),
             mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ x by linarith)]

/-- CU7 with symmetrized row failure r. The factor two in the
lower estimate comes from two independent retained labels. -/
theorem exceptionalRowStep (r detail previous damped good mixed cost loss : ℝ)
    (hr : r < 1/2)
    (lower : 2*(1-2*r)^2*detail ≤ damped)
    (upper : damped ≤ 2*(good+mixed))
    (hgood : good ≤ 4*cost*loss) (hmixed : mixed ≤ 4*r*previous) :
    previous + detail ≤ previous + (4*cost*loss + 4*r*previous)/(1-2*r)^2 := by
  refine add_le_add le_rfl ?_
  apply (le_div_iff₀ (pow_pos (show 0 < 1-2*r by linarith) 2)).mpr
  nlinarith

end DASHI.YM.ScalarScoreTime

namespace DASHI.YM.ScalarScoreTime

/-- TG109 periodic spectral kernel monotonicity, cross multiplied.
The nonnegative numerator is fixed across the cosine variables. -/
theorem spatialKernelMonotone (A r x y : ℝ)
    (hA : 0 ≤ A) (hr : 0 ≤ r) (hxy : x ≤ y) :
    A * (1 - 2*r*y + r^2) ≤ A * (1 - 2*r*x + r^2) := by
  have h : 0 ≤ (2*r)*(y-x) := mul_nonneg (by positivity) (sub_nonneg.mpr hxy)
  have h' := mul_nonneg hA h
  nlinarith

end DASHI.YM.ScalarScoreTime

namespace DASHI.YM.ScalarScoreTime

/-- TG110 MC3. Site positivity on the cubic after Hölder. -/
theorem reflectedCubicBound (u e : ℝ) (hu : 0 ≤ u) (he : 0 ≤ e)
    (h : u^6 ≤ 3*u^5*e) : u ≤ 3*e := by
  rcases hu.eq_or_lt with h0 | hp
  · linarith
  apply (mul_le_mul_iff_right₀ (pow_pos hp 5)).mp
  nlinarith

/-- TG110 MC5. Conditional products minus their constant contacts. -/
theorem exteriorQuadratic (xx xr rx rr b a c s : ℝ)
    (h₁ : |xx-b| ≤ s) (h₂ : |xr-a| ≤ s) (h₃ : |rx-c| ≤ s) :
    |(xx+xr+rx+rr)-(b+a+c)-rr| ≤ 3*s := by
  rw [abs_le] at *
  constructor <;> linarith

end DASHI.YM.ScalarScoreTime

namespace DASHI.YM.ScalarScoreTime

/-- TG111 scalar receiver for the independently proved Hilbert form
and microscopic contact cap. Does not supply either physical premise. -/
theorem softContactBudget (soft damp contact cap : ℝ)
    (hdamp : 0 ≤ damp) (hsoft : soft ≤ damp * contact)
    (hcontact : contact ≤ cap) : soft ≤ damp * cap :=
  le_trans hsoft (mul_le_mul_of_nonneg_left hcontact hdamp)

end DASHI.YM.ScalarScoreTime

namespace DASHI.YM.ScalarScoreTime

/-- TG112 scalar form of the history-shift contraction. The actual
conditional product and physical transfer premises are in the analytical owner. -/
theorem columnInnovationBound (v c d eta : ℝ)
    (hEta : c ≤ eta*v) (hDiff : v-c ≤ d) :
    (1-eta)*v ≤ d := by
  nlinarith

end DASHI.YM.ScalarScoreTime

namespace DASHI.YM.ScalarScoreTime

/-- TG113 signed generated Hessian numerator at a positive partition.
Source differentiation and weighted forest estimates are in the analytical owner. -/
theorem generatedHessianNumerator (z za zb zab eh : ℝ) (hz : z ≠ 0) :
    -(z*zab-za*zb)/z^2 = eh/z-((zab+eh)/z-za*zb/z^2) := by
  field_simp [hz]
  <;> ring

end DASHI.YM.ScalarScoreTime

namespace DASHI.YM.ScalarScoreTime

/-- TG114 SM3 signed subtraction on the common BC5 denominator.
The weighted conditional score Gram and endpoint differentiation are
analytical premises, not asserted by this scalar lemma. -/
theorem separatorSignedSchur (hu hv cu cv r : ℝ) :
    (hu-r*hv)-(cu-r*cv) = (hu-cu)-r*(hv-cv) := by
  ring

/-- A relative tail budget with a common positive normalization. -/
theorem separatorRelativeTail (x y d r a b : ℝ)
    (hd : 0 < d) (hr : 0 ≤ r)
    (hx : |x| ≤ a*d) (hy : |y| ≤ b*d) :
    |x-r*y|/d ≤ a+r*b := by
  apply (div_le_iff₀ hd).2
  calc
    |x-r*y| ≤ |x| + |r*y| := by
      simpa [sub_eq_add_neg, abs_neg] using abs_add_le x (-(r*y))
    _ = |x| + r*|y| := by rw [abs_mul, abs_of_nonneg hr]
    _ ≤ a*d + r*(b*d) := add_le_add hx (mul_le_mul_of_nonneg_left hy hr)
    _ = (a+r*b)*d := by ring

end DASHI.YM.ScalarScoreTime

namespace DASHI.YM.ScalarScoreTime

/-- TG115 BW4 scalar Ward receiver. The original conditional covariance,
mixed Haar integration by parts, and derivative premises belong to
the analytical owner, not this arithmetic lemma. -/
theorem bidirectionalWardCombine (c k g s : ℝ)
    (h : c + s = 2 * (g + k)) :
    c - 2 * k = 2 * g - s := by
  linarith

/-- Exactly common response drops from the signed normalized pairing.
The unit-mass hypotheses must be supplied on the same source. -/
theorem signedCommonResponse (u v r z : ℝ) :
    (u + r * z) - r * (v + z) = u - r * v := by
  ring

end DASHI.YM.ScalarScoreTime

namespace DASHI.YM.ScalarScoreTime

/-- TG116 WT8 scalar tangent to the convex BC5 multiplier.
The actual HS spectral measure and its normalization are analytical
premises. This is the pointwise nonnegative remainder. -/
theorem boundedBC5Tangent (t q : ℝ) (ht : t < 1) (hq : q < 1) :
    0 ≤ (t-q)^2 / ((1-t)*(1-q)^2) := by
  exact div_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _))

/-- WT11 lower certificate: retained mismatch minus witness leakage. -/
theorem weightedWitnessLeakage (a b c : ℝ)
    (ha : 0 ≤ a) (hab : b-c ≤ a) :
    (max 0 (b-c))^2 ≤ a^2 := by
  have h₁ : 0 ≤ max 0 (b-c) := le_max_left _ _
  have h₂ : max 0 (b-c) ≤ a := max_le ha hab
  nlinarith [mul_nonneg (sub_nonneg.mpr h₂) (add_nonneg ha h₁)]

end DASHI.YM.ScalarScoreTime

namespace DASHI.YM.ScalarScoreTime

/-- TG117 MR7 pointwise symmetric divergence expansion after removing W².
Haar integration and transfer bounds are analytical. -/
theorem markedRowDivergence (m mx my mxy a b : ℝ) :
    m*mxy-m^2*a*b+(mx+a*m)*(my+b*m) =
      ((2*a*m*my+mx*my+m*mxy)+(2*b*m*mx+my*mx+m*mxy))/2 := by
  ring

theorem markedRowDetail (x y g : ℝ) :
    2*(x*g+(g+x)*y) = 2*g*(x+y)+2*x*y := by
  ring

end DASHI.YM.ScalarScoreTime

namespace DASHI.YM.ScalarScoreTime

/-- SD4 scalar receiver for the nonnegative gain of a new transported
feature. The Gram orthogonalization and physical measure are external
analytical premises. -/
theorem shortBridgeDualGain (old g n : ℝ) (hn : 0 < n) :
    old ≤ old + g^2/n := by
  have h : 0 ≤ g^2/n := div_nonneg (sq_nonneg _) (le_of_lt hn)
  linarith

/-- SD1: a positive sum transport controls the baseline certificate. -/
theorem shortBridgeBaselinePositive (d s : ℝ) (hd : 0 < d)
    (hs : 0 < s) : 0 < d/s := div_pos hd hs

end DASHI.YM.ScalarScoreTime

namespace DASHI.YM.ScalarScoreTime

/-- EL3 scalar receiver: squared projection loss bounded by the
relative earlier signed-contrast error. The Hilbert-space projection
identity and Chebyshev transport bound are analytical premises. -/
theorem equalLengthDualLower (q cert err cap : ℝ)
    (hc : 0 ≤ cert) (h : q - cert ≤ err) (he : err ≤ cap) :
    max 0 (q-cap) ≤ cert := by
  exact max_le hc (by linarith)

end DASHI.YM.ScalarScoreTime

namespace DASHI.YM.ScalarScoreTime

/-- TI6 scalar receiver: after the near-static relative norm is bounded,
the remaining spectral mass carries the complementary contrast floor.
The actual periodic spectral decomposition is an analytical premise. -/
theorem thermalLinkComplement (q c mass bound : ℝ)
    (hq : 0 ≤ q) (hc : 0 ≤ c)
    (h : c * (1-mass) ≤ q) (hm : mass ≤ bound) :
    c * max 0 (1-bound) ≤ q := by
  rw [mul_max_of_nonneg_left _ _ hc, mul_zero]
  exact max_le hq (le_trans (mul_le_mul_of_nonneg_left (by linarith : 1-bound ≤ 1-mass) hc) h)

end DASHI.YM.ScalarScoreTime

namespace DASHI.YM.ScalarScoreTime

/-- GS6 scalar receiver; the actual full-period HS triangle and
near-band bound are analytical premises, not assumed Wilson estimates. -/
theorem generatedSlabNearBandReassembly (actual principal f err : ℝ)
    (ha : 0 ≤ actual) (hp : 0 ≤ principal) (hf : 0 ≤ f)
    (he : 0 ≤ err) (h : actual ≤ principal + f * err) :
    actual ^ 2 ≤ (principal + f * err) ^ 2 := by
  have hsum : 0 ≤ principal + f * err := add_nonneg hp (mul_nonneg hf he)
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg ha hsum)]

end DASHI.YM.ScalarScoreTime

namespace DASHI.YM.ScalarScoreTime

/-- CTW2 scalar receiver. The original-period spectral comparison
and Jensen estimate are separate analytical premises. -/
theorem signedWindowRelative (dnear d g s variance : ℝ)
    (hd : 0 < d) (hg : 0 < g) (hs : 0 < s)
    (h : (g*s)^2*dnear ≤ 2*variance) :
    dnear / d ≤ 2*variance / ((g*s)^2*d) := by
  have hp : 0 < (g*s)^2 := sq_pos_of_pos (mul_pos hg hs)
  apply (le_div_iff₀ (mul_pos hp hd)).2
  calc
    dnear / d * ((g*s)^2*d) = (g*s)^2*dnear := by
      field_simp
      <;> ring
    _ ≤ 2*variance := h

end DASHI.YM.ScalarScoreTime

namespace DASHI.YM.ScalarScoreTime

/-- TG124 RL2. Reciprocal shifts preserve both thermal arcs.
The two arc amplitudes are independent scalar inputs here. -/
theorem reflectedLaurentPair (a b u v : ℝ) :
    (a*u+b*v)+(a*v+b*u) = (a+b)*(u+v) := by
  ring

/-- TG124 RL5. Central second difference applied twice. -/
theorem reflectedFourthContact (a b c d e : ℝ) :
    (a-2*b+c)-2*(b-2*c+d)+(c-2*d+e) =
      a-4*b+6*c-4*d+e := by
  ring

end DASHI.YM.ScalarScoreTime

namespace DASHI.YM.ScalarScoreTime

/-- TG126 SW2. Two neighbouring projection losses per arc. -/
theorem staggeredTwoNeighbours (a b : ℝ) :
    (a+b)^2 ≤ 2*(a^2+b^2) := by
  nlinarith [sq_nonneg (a-b)]

/-- TG126 SW6. Spectral cost on the upper band. -/
theorem staggeredUpperBand (x eta : ℝ)
    (he : eta < 1) (hx : 1-eta ≤ x) :
    1-x ≤ eta*x/(1-eta) := by
  apply (le_div_iff₀ (sub_pos.mpr he)).2
  nlinarith

end DASHI.YM.ScalarScoreTime

namespace DASHI.YM.ScalarScoreTime

/-- TG127 SC1. The regularized signed product has a residual mean.
The ratio equation is cross-multiplied before any differentiation. -/
theorem shiftedScoreCenter (e d r eps : ℝ)
    (hr : r*(d+e/4+eps) = e+eps) :
    (1-r/4)*e-r*d = eps*(r-1) := by
  nlinarith

/-- TG127 SC2. Keep the three allocations together. -/
theorem shiftedScoreTangent (a b c r : ℝ) :
    (a+c-2*b)-r*(b+(a+c-2*b)/4) =
      (1-r/4)*(a+c-2*b)-r*b := by
  ring

end DASHI.YM.ScalarScoreTime

namespace DASHI.YM.ScalarScoreTime

/-- TG128 CP2. Common midpoint centering for two reflected products.
x and y are the uncentered expectations, a and b the mark means. -/
theorem cutPairMidpoint (x y a b : ℝ) :
    (y - 2*((a+b)/2)*b + ((a+b)/2)^2) -
    (x - 2*((a+b)/2)*a + ((a+b)/2)^2) =
    (y-b^2)-(x-a^2) := by
  ring

/-- CP3 in denominator-cleared form. -/
theorem cutPairSecant (u v u' v' e r r' : ℝ)
    (h : r*(v+e)=u+e) (h' : r'*(v'+e)=u'+e) :
    (r'-r)*(v'+e) = (u'-u)-r*(v'-v) := by
  linear_combination h' - h

end DASHI.YM.ScalarScoreTime

namespace DASHI.YM.ScalarScoreTime

/-- TG129 MC8. New swap ratio times direct density, before clipping. -/
theorem matchedCutSwap (d c r : ℝ) (hd : 0 < d) :
    d * max (1 - r*c/d) 0 = max (d - r*c) 0 := by
  have h : d * (1 - r*c/d) = d - r*c := by
    field_simp
    <;> ring
  rw [← h]
  by_cases hx : 0 ≤ 1 - r*c/d
  · rw [max_eq_left hx, max_eq_left (mul_nonneg hd.le hx)]
  · have hn := le_of_not_ge hx
    rw [max_eq_right hn, max_eq_right (mul_nonpos_of_nonneg_of_nonpos hd.le hn), mul_zero]

/-- MC10. Complementary routing under the old swap involution. -/
theorem matchedCutRoute (r : ℝ) (hr : 0 < r) :
    1/(1+r) + 1/(1+1/r) = 1 := by
  have hp : 0 < 1+r := by positivity
  have hq : 0 < 1+1/r := by positivity
  field_simp
  <;> ring

/-- TG129 MC9. Exterior likelihood drift including the mean correction. -/
theorem matchedCutDrift (a g b : ℝ) (hb : 0 < b) :
    (a+g)^2/b - a^2 =
    2*a*g - (b-1)*a^2 + (g-(b-1)*a)^2/b := by
  field_simp
  <;> ring

end DASHI.YM.ScalarScoreTime

namespace DASHI.YM.ScalarScoreTime

/-- TG130 CH2. Cancellation after integrating the common heat derivative by parts. -/
theorem cutHeatCancellation (p f dp df : ℝ) :
    -2*df*(dp*f+p*df) + 2*f*df*dp = -2*p*df^2 := by
  ring

/-- TG130 CH5. Fourth-moment slack for the single-edge contraction. -/
theorem cutHeatFourth (a d : ℝ) :
    a^4+6*a^2*d^2/16+4*a*d^3/64+d^4/256 ≤ (a^2+d^2)^2 := by
  have h : (a^2+d^2)^2 - (a^4+6*a^2*d^2/16+4*a*d^3/64+d^4/256) =
      (a*d-d^2/32)^2 + 5/8*(a*d)^2 + 1019/1024*d^4 := by ring
  apply sub_nonneg.mp
  rw [h]
  positivity

end DASHI.YM.ScalarScoreTime

namespace DASHI.YM.ScalarScoreTime

/-- TG131 SP6. Log of the triple likelihood relative to the common tilt.
Apply coordinatewise and sum before bounding any absolute values. -/
theorem cutTripleLog (x y z m : ℝ) :
    ((x+y+z-2*m)^2 - x^2 - y^2 - z^2 + 2*m^2)/2 =
      (x-m)*(y-m) + (x-m)*(z-m) + (y-m)*(z-m) := by
  ring

/-- TG131 SP5. The two likelihood rows and the triple control the
small-denominator event under each fixed input. -/
theorem cutTripleRow (triple pair e : ℝ)
    (ht : triple ≤ 1+e) (hp : 1-e ≤ pair) :
    triple - 2*pair + 1 ≤ 3*e := by
  linarith

theorem cutSmallDensity (p : ℝ) (hp : p ≤ 1/2) :
    1 ≤ 4*(p-1)^2 := by
  nlinarith [sq_nonneg (p-1/2)]

end DASHI.YM.ScalarScoreTime

namespace DASHI.YM.ScalarScoreTime

/-- TG132 HJ9. Expand the two prefix losses before the conditional score
identity is applied. Real scalar component of the actual gradient. -/
theorem cutPrefixLoss (d z : ℝ) :
    -2*(d+z)^2 + 2*d^2 = -2*z^2 - 4*d*z := by ring

/-- TG132 HJ3. Denominator correction in the second derivative of h²/p,
multiplied by p³. Inputs a,b and u,v are the first and second derivatives. -/
theorem cutHeatSecondJet (p h a b u v : ℝ) :
    2*(b^2+h*v)*p^2 - 4*h*b*a*p - h^2*u*p + 2*h^2*a^2 =
      (2*h*v*p - h^2*u)*p + 2*(b*p-h*a)^2 := by ring

end DASHI.YM.ScalarScoreTime

namespace DASHI.YM.ScalarScoreTime

/-- TG133 CJ4. Polarized mixed update before taking a norm. -/
theorem coherentCutPair (x y u v : ℝ) :
    (x+u)*(y+v)-x*y = u*v+x*v+y*u := by ring

/-- TG133 CJ10. The parallel temporal extension minus its Schur cost. -/
theorem cutCollarSchur (c d b x y : ℝ) (h : 0 < c+d+b) :
    c*(x-y)^2 + (d+b)*y^2 - c*(d+b)*x^2/(c+d+b) =
    (c+d+b)*(y-c*x/(c+d+b))^2 := by
  field_simp
  <;> ring

/-- TG133 CJ9. Same-tail spatial contact for one Lie component. -/
theorem cutOutgoingContact (x y z : ℝ) :
    (x-y)^2+(y-z)^2+(z-x)^2+2*(x^2+y^2+z^2) =
      5*(x^2+y^2+z^2)-(x+y+z)^2 := by ring

end DASHI.YM.ScalarScoreTime

namespace DASHI.YM.ScalarScoreTime

/-- TG135 RP2. Loss in the open-box quadratic comparison. -/
theorem openBoxTaylorLoss (x y r : ℝ) (hr : 0 < r) :
    (1-r)*x^2 - y^2/r ≤ (x+y)^2 := by
  apply sub_nonneg.mp
  have h : 0 ≤ (r*x+y)^2/r := div_nonneg (sq_nonneg _) hr.le
  have he : (x+y)^2 - ((1-r)*x^2 - y^2/r) =
      (r*x+y)^2/r + y^2 := by
    field_simp
    <;> ring
  rw [he]
  exact add_nonneg h (sq_nonneg _)

/-- TG135 RP9. Signed posterior coefficient after the Haar contraction. -/
theorem posteriorFacePair (z u v d : ℝ) :
    2*12*((-2*z^4*u)^2-d*(-2*z^4*v)^2) =
      96*z^8*(u^2-d*v^2) := by ring

end DASHI.YM.ScalarScoreTime

namespace DASHI.YM.ScalarScoreTime

/-- TG138 PS7. Loss accumulated under repeated conditional redraws. -/
theorem slabRedrawLoss (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 1) (m : ℕ) :
    (1-x^m)^2 ≤ (m : ℝ)*(1-x) := by
  have step : ∀ n : ℕ, 1-x^n ≤ (n : ℝ)*(1-x) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Nat.cast_succ]
      have hn : x^n ≤ 1 := pow_le_one₀ hx hu
      have h := mul_le_mul_of_nonneg_right hn
        (sub_nonneg.mpr hu)
      nlinarith
  have lo := pow_nonneg hx m
  have hi : x^m ≤ 1 := pow_le_one₀ hx hu
  nlinarith [step m, mul_nonneg lo (sub_nonneg.mpr hi)]

/-- TG138 PS7. Independent posterior pair with subtraction retained. -/
theorem slabSignedPair (a b c d : ℝ) :
    (a-b)*(c-d) = a*c+b*d-a*d-b*c := by ring

end DASHI.YM.ScalarScoreTime

namespace DASHI.YM.ScalarScoreTime

/-- TG163 EJ3 scalar concave-tangent receiver. The exact Brownian bridge
entropy and occupation estimates are in the analytical owner. -/
theorem excursionSlopeBound (b f m : ℝ) (hb : 0 < b)
    (hf : f ≤ 400*b) (hm : b^2*m ≤ f) :
    2*b*m ≤ 800 := by
  by_contra! h
  have hp := mul_pos hb (sub_pos.mpr h)
  nlinarith [hf, hm]

/-- EJ2: reciprocal coupling integral after the mean-one exponential
Jensen step. The positive measure inequality is analytical. -/
theorem excursionDensityCap (b kE kA : ℝ) (hb : 1 ≤ b)
    (h : kE / (800*b+1) ≤ kA) :
    kE ≤ (800*b+1)*kA := by
  have hp : 0 < 800*b+1 := by linarith
  have h' := (div_le_iff₀ hp).mp h
  simpa [mul_comm] using h'

/-- EJ5: remove the artificial Brownian-time cutoff from the scalar
mixed-gradient budget, conditional on the actual full-arc telescope. -/
theorem excursionMixedBudget (b k d c l z : ℝ)
    (hb : 1 ≤ b) (hl : 0 ≤ l)
    (hk : k ≤ 800*b+1) (hd : d ≤ c*b)
    (hz : |z| ≤ (k/2+d/4)*l) :
    |z| ≤ ((801/2 : ℝ)+c/4)*b*l := by
  have hcap : k/2+d/4 ≤ ((801/2 : ℝ)+c/4)*b := by
    linarith
  exact le_trans hz (mul_le_mul_of_nonneg_right hcap hl)

end DASHI.YM.ScalarScoreTime

namespace DASHI.YM.ScalarScoreTime

/-- TG165. The analytic logarithmic tangent supplies the actual skew
correction. This ring identity transports it through both original arcs;
a cyclic trace kills the final commutator. No operator domain claim here. -/
theorem modularContactTransport {A : Type*} [Ring A]
    (h a g b q : A) :
    h*(a*q-q*a)*g*b+h*a*g*(b*q-q*b) -
      ((q*h-h*q)*a*g*b+h*a*(q*g-g*q)*b) =
      (h*a*g*b)*q-q*(h*a*g*b) := by
  noncomm_ring

/-- Transfer the double commutator to a complete marked product. -/
theorem modularDoubleProduct {A : Type*} [Ring A] (l x y : A) :
    l*(l*(x*y)-(x*y)*l)-(l*(x*y)-(x*y)*l)*l =
      (l*(l*x-x*l)-(l*x-x*l)*l)*y +
      (l*x-x*l)*(l*y-y*l)+(l*x-x*l)*(l*y-y*l) +
      x*(l*(l*y-y*l)-(l*y-y*l)*l) := by
  noncomm_ring

/-- Actual signed ratio derivative after the common partition subtraction. -/
theorem modularRatioCommon (e d r z ze zd : ℝ) (h : e = r*d) :
    (ze-z*e)-r*(zd-z*d) = ze-r*zd := by
  rw [h]
  ring

end DASHI.YM.ScalarScoreTime

namespace DASHI.YM.ScalarScoreTime
/- TG166. Local polar transport and original-period increment.
   Docs/physics/YMClayP408LocalPolarContact20261214.md §§1,3,5.
   Operator domains, the SU(2) tensor rule and Haar integrals are analytical. -/
theorem polarSandwich {A : Type*} [Ring A] (m j r : A)
    (hl : m*r = 1) (hr : r*m = 1) :
    m*(r*j*m - m*j*r)*m = j*(m*m) - (m*m)*j := by
  calc
    _ = (m*r)*j*(m*m) - (m*m)*j*(r*m) := by noncomm_ring
    _ = _ := by rw [hl, hr, one_mul, mul_one]

theorem polarMultiplier (d s g p a e : ℝ)
    (hs : s*p = a) (hd : d = g*s) : d*e*p = e*g*a := by
  rw [hd, ← hs]
  ring

theorem polarIncrementFactor (x y : ℝ) :
    (1+x*y)-x-y = (1-x)*(1-y) := by ring

theorem polarIncrementBound (x y q : ℝ)
    (hx : 0 ≤ x) (hu : x ≤ 1) (hy : y ≤ x)
    (hq : |q| ≤ 1-x) :
    (1+x*y)*q^2 ≤ 2*((1+x*y)-x-y) := by
  have hp : x*y ≤ 1 := by
    calc
      x*y ≤ x*1 := mul_le_mul_of_nonneg_left (hy.trans hu) hx
      _ ≤ 1 := by simpa using hu
  have hq2 : q^2 ≤ (1-x)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg q) hq 2
  rw [polarIncrementFactor]
  calc
    _ ≤ 2*q^2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg q)
    _ ≤ 2*(1-x)^2 := mul_le_mul_of_nonneg_left hq2 (by norm_num)
    _ ≤ _ := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hu)) (by norm_num)

end DASHI.YM.ScalarScoreTime

namespace DASHI.YM.ScalarScoreTime

/-- TG167 PI1: doubled polar increment plus the full skew square.
The actual Wilson domain and thermal trace are in the analytical owner. -/
theorem polarIncrementCancellation {A : Type*} [Ring A] (t u : A) :
    (t*t+u*u-(u*t+u*t))+(u-t)*(t-u)=t*u-u*t := by
  noncomm_ring

/-- PI2: disjoint conjugated factors contribute zero cross commutator. -/
theorem polarDisjointCross {A : Type*} [Ring A] (t u v w : A)
    (h₁ : t*w=w*t) (h₂ : v*u=u*v) :
    t*w-w*t+v*u-u*v=0 := by
  rw [h₁, h₂]
  noncomm_ring

/-- PI6: retain the positive square when using a sparse Gram cap. -/
theorem polarGramBudget (d g j cap : ℝ) (hd : 0 ≤ d) (hg : 0 ≤ g)
    (h : d+g/2=j) (hj : j ≤ cap) :
    d ≤ cap ∧ g ≤ 2*cap := by
  constructor <;> linarith

end DASHI.YM.ScalarScoreTime

namespace DASHI.YM.ScalarScoreTime

/-- TG168 CC3, complete signed magnetic/electric reallocation.
The original Fourier filters, domains and trace transport are analytical. -/
theorem smoothBulkReallocation (w m e d t p : ℝ) :
    t-p+w^2*(m*t+e*p) =
      (1-w^2*d)*(t-p)+w^2*((m+d)*t+(e-d)*p) := by
  ring

/-- TG168 CC12: both ordered products consume the same period. -/
theorem collectiveContactPadShare (a d n : ℝ) (hn : n ≠ 0)
    (h : a+d=n/2) : a/n+d/n=1/2 := by
  rw [← add_div, h]
  field_simp

/-- CC14: the central placement uses the original first and second differences. -/
theorem collectiveContactCentral (a b : ℝ) :
    (a-b)^2 = a^2+b^2-2*a*b := by ring

end DASHI.YM.ScalarScoreTime

namespace DASHI.YM.ScalarScoreTime

/-- TG169 CS1: commute the original spatial score through the mark
before separating its source. The analytic domains are in the owner. -/
theorem contrastSlotCommute {A : Type*} [Ring A] (h k t : A)
    (ht : h*t=t*h) :
    h*(t*k+k*t)-(t*k+k*t)*h =
      t*(h*k-k*h)+(h*k-k*h)*t := by
  calc
    _ = (h*t)*k+h*k*t-t*k*h-k*(t*h) := by noncomm_ring
    _ = (t*h)*k+h*k*t-t*k*h-k*(h*t) := by rw [ht]
    _ = _ := by noncomm_ring

/-- CS4 doubled crossing identity, without division in a ring. -/
theorem contrastSlotCrossing {A : Type*} [Ring A] (u v l r : A) :
    (u*r-l*v)+(u*r-l*v) =
      l*(u-v)+(u-v)*r+(u+v)*r-l*(u+v) := by
  noncomm_ring

/-- CS2: common scalar derivative cancels from the signed ratio. -/
theorem contrastSlotScalar (d e r n c : ℝ) (h : e=r*d) :
    (-n*c*e)-r*(-n*c*d)=0 := by rw [h]; ring

end DASHI.YM.ScalarScoreTime

namespace DASHI.YM.ScalarScoreTime

/-- TG170 GD6–7: the period-linear normalization cancels and the
reference deficit must be paid with the correct signed correction. -/
theorem terminalReferenceBudget (w g r₁ r₂ eps : ℝ)
    (h : w = g + 2*r₁-r₂) (hw : w ≤ eps) :
    g-eps ≤ r₂-2*r₁ := by
  linarith

/-- GD3: 78 independent first-shell singlet states in the reference.
The Fock multiplicity and oscillator spectrum are analytical inputs. -/
theorem terminalSingletWeight (z q : ℝ)
    (hq : (1/576 : ℝ) ≤ q) (hz : 1+78*q ≤ z) :
    (109/96 : ℝ) ≤ z := by
  linarith

theorem terminalSingletPurity (p z : ℝ) (hp : 0 ≤ p)
    (hz : (109/96 : ℝ) ≤ z) (h : p*z ≤ 1) :
    p ≤ (96/109 : ℝ) := by
  have h' := mul_le_mul_of_nonneg_left hz hp
  linarith

end DASHI.YM.ScalarScoreTime

namespace DASHI.YM.ScalarScoreTime

/-- TG171 FA2: polynomial factor in the positive second derivative of the
logarithmic comparison. The analytic log/exp inequalities are in the owner. -/
theorem fractionalAscentCurvature (k : ℝ) :
    12*(2*k-1)^2+24*k*(2*k-1)-36*k*(2*k-1) =
      12*(2*k-1)*(k-1) := by ring

/-- FA4: exact starting defect comparison for the larger initial datum. -/
theorem fractionalAscentStart :
    (1/207 : ℝ) < 2*(1/410)/(1+1/410)^2 := by norm_num

/-- FA2: exact affine recurrence certificate, without dividing by k-1.
The logarithmic comparison is the separate analytical input. -/
theorem fractionalAscentIterate (k c : ℝ) (u : ℕ → ℝ)
    (hk : 1 ≤ k) (hu : 0 ≤ u 0)
    (step : ∀ j : ℕ, k*u j+c ≤ u (j+1)) (n : ℕ) :
    c*(k^n-1) ≤ (k-1)*u n := by
  have hk0 : 0 ≤ k := by linarith
  have hk1 : 0 ≤ k-1 := by linarith
  induction n with
  | zero =>
    simpa using mul_nonneg hk1 hu
  | succ j ih =>
    calc
      c*(k^(j+1)-1) = k*(c*(k^j-1))+(k-1)*c := by
        rw [pow_succ]
        ring
      _ ≤ k*((k-1)*u j)+(k-1)*c :=
        add_le_add_right (mul_le_mul_of_nonneg_left ih hk0) _
      _ = (k-1)*(k*u j+c) := by ring
      _ ≤ (k-1)*u (j+1) := mul_le_mul_of_nonneg_left (step j) hk1

end DASHI.YM.ScalarScoreTime

namespace DASHI.YM.ScalarScoreTime

/-- TG177 OS4 scalar diagonal of the complete shell-product increment.
The two remaining terms cancel in expectation by the original
conditional martingale orthogonality, not pointwise. -/
theorem outerShellProduct (a v w u : ℝ) :
    (a+v)*(w+u)^2-a*w^2 =
      (a+v)*u^2+2*v*w*u+2*a*w*u+v*w^2 := by ring

/-- Polarized shell-product increment; both moving marks are retained. -/
theorem outerShellProductPolarized (a v f g u t : ℝ) :
    (a+v)*(f+u)*(g+t)-a*f*g =
      (a+v)*u*t+v*(f*t+g*u)+a*(f*t+g*u)+v*f*g := by ring

/-- OS5 signed endpoint credit. The nonnegative endpoint trace inputs
come from the positive and negative parts of the same symmetric form.
No dynamical estimate is proved by this arithmetic lemma. -/
theorem outerShellEndpointBudget (p₀ n₀ p₁ n₁ : ℝ)
    (hp₀ : 0 ≤ p₀) (hn₁ : 0 ≤ n₁) :
    (p₁-n₁)-(p₀-n₀) ≤ p₁+n₀ := by linarith

end DASHI.YM.ScalarScoreTime

namespace DASHI.YM.ScalarScoreTime

/-- TG178 EB2: the characteristic polynomial after the two-mark
endpoint congruence. The PSD trace minimization is analytical. -/
theorem outerEndpointCharacteristic (a b c x : ℝ) :
    (2*x-c)^2-a*b = 4*(x^2-c*x-(a*b-c^2)/4) := by ring

/-- The optimized upper envelope retains the actual signed difference.
Its dominating variance product is a separate analytical premise. -/
theorem outerEndpointEnvelope (c₀ c₁ root : ℝ)
    (h : c₁-c₀ ≤ root) :
    c₁-c₀ ≤ (c₁-c₀+root)/2 := by linarith

end DASHI.YM.ScalarScoreTime

namespace DASHI.YM.ScalarScoreTime

/-- TG180 LC2: the per-size connected-set ratio in the lower-tail bound.
The analytic classwise Schatten estimate and counting are separate. -/
theorem lowElectricConnectedRatio (l : ℕ) :
    (200 / 10000 : ℝ)^l = (1 / 50 : ℝ)^l := by
  norm_num

/-- LC3: two exact positive bridge predictions differ even when the
remote coefficient is very small. No sigma-field localization follows
from uniform closeness of those predictions. -/
theorem localPredictionLeakageNumerator (r z : ℝ) :
    (r+z)*(1-r*z)-(r-z)*(1+r*z) = 2*z*(1-r^2) := by ring

/-- LC4: an absolute covariance tail estimate can be consumed at the
original signed endpoint without claiming a separate positive anchor. -/
theorem localizedEndpointBound (C localCov error : ℝ)
    (h : C-localCov ≤ error) : C ≤ localCov+error := by linarith

end DASHI.YM.ScalarScoreTime

namespace DASHI.YM.ScalarScoreTime

/-- TG181 MB1: factorization of the thermal lower bound for p <= 1/2. -/
theorem magneticBlockThermalFactor (p e : ℝ) :
    p*(1-p)-(1-2*p)*e-e^2 = (p-e)*(1-p+e) := by ring

/-- MB3 denominator-cleared relative saturation.
The Schatten and polar-decomposition estimates are analytical inputs. -/
theorem magneticBlockRelativeSaturation (u c : ℝ)
    (hu : 0 ≤ u) (h : 1-u ≤ (1+u)*c) :
    (1-u)/(1+u) ≤ c := by
  apply (div_le_iff₀ (show 0 < 1+u by linarith)).2
  simpa [mul_comm] using h

end DASHI.YM.ScalarScoreTime

namespace DASHI.YM.ScalarScoreTime

/-- TG182 NP3: dimensionless Mehler ratio polynomial on a complete
coupled mode, not a physical continuum spectral estimate. -/
theorem neutralPatchMehlerPolynomial (d r : ℝ) :
    2*r*(1+d/2)-(1+r^2) = d*r-r^2+2*r-1 := by ring

/-- TG182 NP4: three independent colour components in the limiting
Gaussian kernel. The actual Wick moment identities are analytic inputs. -/
theorem neutralPatchWickCoefficient (v w c : ℝ) :
    (3*(v*w+2*c^2)+6*v*w)/4-9*v*w/4 = 3*c^2/2 := by ring

end DASHI.YM.ScalarScoreTime

namespace DASHI.YM.ScalarScoreTime

/-- TG183 CT1: compact transverse square completion, after the
spherical gradient and Laplacian have been supplied analytically. -/
theorem compactToronSquare (a w : ℝ) :
    a*(4-8*w)-4*a^2*w*(1-w)+(4*a^2+8*a)*w =
    4*a+4*a^2*w^2 := by ring

/-- CT4: the second difference annihilates the static mixture term. -/
theorem centerMixtureSecondDifference (x y z c : ℝ) :
    (x+c)-2*(y+c)+(z+c) = x-2*y+z := by ring

/-- CT4: the fourth difference annihilates the same term. -/
theorem centerMixtureFourthDifference (a b c d e k : ℝ) :
    (a+k)-4*(b+k)+6*(c+k)-4*(d+k)+(e+k) =
    a-4*b+6*c-4*d+e := by ring

end DASHI.YM.ScalarScoreTime


namespace DASHI.YM.ScalarScoreTime

/-- TG184 WC3: three-edge periodic sign expansion with one sign fixed
by the global flip. The general cycle incidence argument is analytical. -/
theorem windingSignTriangle (a b c x y z : ℝ) :
    (a+x)*(b+y)*(c+z) + (a+x)*(b-y)*(c-z) +
    (a-x)*(b-y)*(c+z) + (a-x)*(b+y)*(c-z) =
    4*(a*b*c+x*y*z) := by ring

/-- TG184 WC4: denominator-cleared log-partition mixed Hessian.
The integral differentiation and the physical bound are separate. -/
theorem windingInducedHessian (Z X Y XY H : ℝ) :
    (-X)*(-Y)-Z*(XY-H) = Z*H-(Z*XY-X*Y) := by ring

/-- On a nonadjacent slice pair the bare mixed derivative vanishes.
Only the connected reaction remains; no sign of that reaction is assumed. -/
theorem windingNonadjacentReaction (Z X Y XY : ℝ) :
    (-X)*(-Y)-Z*XY = -(Z*XY-X*Y) := by ring

end DASHI.YM.ScalarScoreTime

namespace DASHI.YM.ScalarScoreTime

/-- TG185 FT3. The constrained longitudinal correction has zero
angular average. The scalar and spin traces give this coefficient. -/
theorem fastToronAngular (s t : ℝ) :
    -s/2 + s - 4*(2*s+t)/24 + (2*t-2*s) =
      11/12*(2*t-2*s) := by ring

/-- TG185 FT2. Secant control after removing the homogeneous factor. -/
theorem fastToronSecant (a b x : ℝ) (hx : 0 < x)
    (ha : a ≤ 1) (hb : 0 < b) (hg : x/4 ≤ b-a) :
    (a/b-1)/x ≤ -(1/(4+x)) := by
  have h : 0 < 4+x := by linarith
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right ha hx.le]

/-- TG185 FT4. Compare the two quartic contributions at matched slope. -/
theorem fastToronSlope (b l p : ℝ) :
    b*p/8 - 11*l*p/24 = (b-11*l/3)*p/8 := by ring

end DASHI.YM.ScalarScoreTime

namespace DASHI.YM.ScalarScoreTime

/-- FT7, angular scalar bubble and the two curvature orientations. -/
theorem fastToronKinetic :
    (8:ℝ)/24 - 2/4 + 2 = 11/6 := by norm_num

end DASHI.YM.ScalarScoreTime
