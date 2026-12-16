import Mathlib

/-! Scalar identities for PM1–5 on the original marked physical carrier.
The actual transfer spectral and finite-period pressure proofs are in
Docs/physics/YMClayP408PhysicalMarkedScore20261215.md.
No physical mass-gap premise is discharged by this module. -/
set_option autoImplicit false
namespace DASHI.YM.PhysicalMarkedScore

theorem shiftedPair (x a b : ℝ) (h : a*b = 1) :
    (a*x)*(b*x) = x^2 := by
  calc
    (a*x)*(b*x) = (a*b)*x^2 := by ring
    _ = x^2 := by rw [h, one_mul]

theorem shiftedAcceleration (I0 I1 I2 : ℝ) :
    (I0-I1)-(I1-I2)=I0-2*I1+I2 := by ring

theorem centeredScore (raw Abar D : ℝ) :
    raw-Abar*D = raw-D*Abar := by ring

theorem centeredRatio (D E R dD dE : ℝ) (hD : D ≠ 0)
    (hR : R=E/D) :
    (dE*D-E*dD)/D^2=(dE-R*dD)/D := by
  rw [hR]
  field_simp
  <;> ring

theorem scorePairDifference (x xm xp B : ℝ) :
    xp*B*xm-x*B*x=(xp-x)*B*xm+x*B*(xm-x) := by ring

theorem pressureBudget (h z2 M ep em epBound emBound score2 : ℝ)
    (hh : 0 < h)
    (h1 : epBound ≤ ep*M) (h2 : emBound ≤ em*M)
    (hs : h^2*score2 ≤ epBound+emBound-2*z2) :
    score2 ≤ ((ep+em)*M-2*z2)/h^2 := by
  apply (le_div_iff₀ (sq_pos_of_pos hh)).2
  nlinarith only [hs,h1,h2]

theorem velocityRelativeBudget (D E R alpha d2 : ℝ)
    (hD : 0 < D) (hR : R=E/D)
    (h : d2 ≤ alpha^2*E) :
    d2/D ≤ alpha^2*R := by
  rw [hR, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h hD.le

theorem noDivisionByAcceleration (D E : ℝ) (hD : 0 < D)
    (hE : E=0) : E/D=0 := by rw [hE, zero_div]

/-- Scalar expansion underlying the real symmetric bilinear PM7 identity. -/
theorem evenSignedPair (x U V B : ℝ) :
    (x+U+V)*B*(x+U-V)-x*B*x =
      2*U*B*x+U*B*U-V*B*V := by ring

theorem evenRemainderFactor (c s : ℝ) (hc : 1 ≤ c)
    (h : c^2-s^2=1) : 2*(c-1) ≤ s^2 := by
  nlinarith [sq_nonneg (c-1)]

/-- Exchanging one marked slot cancels the signed pair with its
unchanged full score sum.  The actual centre-cochain involution
and its probability estimate are analytical RP7–9. -/
theorem centerExchange (f1 f2 g1 g2 a : ℝ) :
    (f1-f2)*(g1-g2)*a + (f2-f1)*(g1-g2)*a = 0 := by ring

theorem pairedScoreCentering (a1 a2 aq a : ℝ) :
    (a1+a2-2*aq)+(aq-a)=a1+a2-aq-a := by ring

/-- RP10: scalar duality budget after differentiating the original
partial-shared replica pair. Continuous disintegration and topology
are in the analytical owner; this is not the physical gap. -/
theorem movingCenterLocalityBudget (d t c BF BA eps : ℝ)
    (h : d = t-c) (ht : |t| ≤ 8*BF*BA*eps)
    (hc : |c| ≤ 4*BF*BA*eps) :
    |d| ≤ 12*BF*BA*eps := by
  rw [h]
  calc
    |t-c| ≤ |t| + |c| := abs_sub_le _ _
    _ ≤ 12*BF*BA*eps := by linarith

theorem partialSharedPairScore (a1 a2 ar a : ℝ) :
    (a1+a2-2*ar)+(ar-a)=a1+a2-ar-a := by ring

theorem movingMarkProduct (f g df dg : ℝ) :
    df*g+f*dg = g*df+dg*f := by ring

/-- Scalar complete star Ward compensation, with B total staple
strength, t squared resultant norm and z radial projection.
The Haar and full incidence arguments are analytical PM10. -/
theorem compensatedStarWard (B t z : ℝ) :
    (B-z)^2+(B^2-t)+(t-z^2-3*z)+3*B =
      (2*B+3)*(B-z) := by ring

theorem temporalCompensation (u v : ℝ) :
    u+v+2*(-(u+v)/2)=0 := by ring

theorem starEnergyUpper (B t z : ℝ) (h : z^2 ≤ t) :
    (B-z)^2+(B^2-t) ≤ 2*B*(B-z) := by nlinarith

theorem homogeneousContactCancellation (D E r c : ℝ)
    (h : E=r*D) : c*E-r*(c*D)=0 := by rw [h]; ring

/-- PM13 moving-product ratio numerator; conditional integration
and the physical bound remain separate analytical obligations. -/
theorem conditionalRatioNumerator (R a b da db c e : ℝ) :
    (e + db) - R*(c + da) = (e-R*c)+(db-R*da) := by ring


/-- PM14: the constant regularizer leaves this contact. -/
theorem fixedRegularizerContact (E M R eps h : ℝ)
    (hr : E + eps = R * (M + eps)) :
    h*E-R*(h*M)=h*eps*(R-1) := by
  have hbase : E - R*M = eps*(R-1) := by
    calc
      E-R*M = (E+eps)-R*M-eps := by ring
      _ = eps*(R-1) := by rw [hr]; ring
  calc
    h*E-R*(h*M)=h*(E-R*M) := by ring
    _ = h*eps*(R-1) := by rw [hbase]; ring

/-- Let epsilon' carry the common contact factor. -/
theorem varyingRegularizerContact (E M R eps h : ℝ)
    (hr : E + eps = R * (M + eps)) :
    (h*E+h*eps)-R*(h*M+h*eps)=0 := by
  calc
    (h*E+h*eps)-R*(h*M+h*eps)
      = h*((E+eps)-R*(M+eps)) := by ring
    _ = 0 := by rw [hr, sub_self, mul_zero]

theorem wardRegularizedNumerator (E M R eps h kE kM : ℝ)
    (hr : E + eps = R * (M + eps)) :
    (-kE+h*E+h*eps)-R*(-kM+h*M+h*eps)=-(kE-R*kM) := by
  have hc := varyingRegularizerContact E M R eps h hr
  calc
    (-kE+h*E+h*eps)-R*(-kM+h*M+h*eps)
      = -(kE-R*kM)+((h*E+h*eps)-R*(h*M+h*eps)) := by ring
    _ = -(kE-R*kM) := by rw [hc, add_zero]


/-- PM16 scalar comparison constants. The continuous block coupling
    and character spectrum are established in the analytical owner. -/
theorem blockColumnRowBudget (m s : ℝ)
    (hm : 1 ≤ m) (hs : 0 ≤ s) (hsm : s*m ≤ 1/256) :
    12*s*(1+8*m) ≤ 108/256 := by
  have h1 : s ≤ s*m := by nlinarith [mul_nonneg hs (sub_nonneg.mpr hm)]
  nlinarith

theorem blockColumnStrict (q : ℝ) (hq : q ≤ 108/256) :
    q < 1/2 := by linarith

theorem blockColumnPinBudget (q : ℝ) (hq : q ≤ 108/256) :
    4+q ≤ 9*(1-q) := by linarith

theorem weakCrossingExcluded (D E eps : ℝ)
    (hD : D ≤ eps) (hE : 0 ≤ E) :
    (D+E/4+eps)/2 ≤ E+eps := by linarith



/-- PM17 weighted complete compact-group stress. Geometric normal
projection and the representation Casimir bound are analytical. -/
theorem completeCasimirWard (B X force Z dim lam Q0 h : ℝ)
    (hq : Q0 = 2*B*X-force)
    (hh : h = force-dim*B+Z) :
    (Q0+lam*X-Z)+h+dim*B=(2*B+lam)*X := by
  rw [hq, hh]
  ring

theorem completeCasimirStressBudget (B X force Z lam Q0 : ℝ)
    (hq : Q0 = 2*B*X-force) (h0 : 0 ≤ Q0)
    (hf : 0 ≤ force) (hz : 0 ≤ Z) (hz1 : Z ≤ lam*X) :
    0 ≤ Q0+lam*X-Z ∧ Q0+lam*X-Z ≤ (2*B+lam)*X := by
  constructor
  · linarith
  · rw [hq]
    linarith

/-- PM18 scalar product-contact cancellation with different Casimirs.
The disjoint-link product rule and moving finite-span transport are
analytical; no uniform physical attenuation follows. -/
theorem movingDistinctContact (f g lf lg wf wg k : ℝ) :
    -k*(wf*lf*f*g+wg*lg*f*g) +
      k*(wf*lf*f*g+wg*lg*g*f) = 0 := by ring



/-- PM20: temporal Casimir damping cannot increase the
backward scalar exponent. -/
theorem backwardCasimirBudget (csp ct isp it : ℝ)
    (hct : 0 ≤ ct) (hit : 0 ≤ it) :
    csp*isp-ct*it ≤ csp*isp := by
  linarith [mul_nonneg hct hit]

/-- PM21: if the resultant pairing is at most one,
the four spatial deficits cost at least three.
Quaternion realization and conditional law are analytical. -/
theorem cancellingStapleDeficit (z : ℝ) (hz : z ≤ 1) :
    3 ≤ 4-z := by linarith



/-- PM22: symmetric transverse covariance yields balanced angular
response weights. Continuous conditional Ward and sign identities
are analytical, not supplied by this scalar lemma. -/
theorem angularDetailedBalance (b c m n v : ℝ)
    (hm : m ≠ 0) (hn : n ≠ 0) :
    (b*m)*(c*v/m) = (c*n)*(b*v/n) := by
  field_simp
  <;> ring

/-- The scalar spatial Fourier loss of the static four-neighbour
angular mean linearization. Not a physical transfer loss. -/
theorem angularFourierLoss (c : ℝ) :
    1-(c+1)/2=(1-c)/2 := by ring



/-- PM25: a coherent two-quarter-turn orbit retains the cross term.
Here g is any upper bound on the two actual gains.
The conditional SU2 orbit and Haar comparison are analytical. -/
theorem coherentQuarterTurnBound (g B C L M : ℝ)
    (hp : -L+C-B+M ≤ g) (hn : -L+C-B-M ≤ g) :
    C-B-L+|M| ≤ g := by
  rcases le_total 0 M with h | h
  · rw [abs_of_nonneg h]
    linarith
  · rw [abs_of_nonpos h]
    linarith

/-- Signed raw stress difference remains paid by the same
positive regularizer; this scalar lemma is not a physical gap. -/
theorem screenedRelativeError (e eps p b : ℝ)
    (he : 0 ≤ e) (hp : 0 ≤ p) (hb : 0 ≤ b)
    (h : 0 < eps) :
    (p*b)/(e+eps) ≤ (p*b)/eps := by
  apply div_le_div_of_nonneg_left (mul_nonneg hp hb) h
  linarith



/-- PM29: keep the complete two-copy signed covariance product.
The measure-theoretic expectation identity is analytical. -/
theorem pairedSignedProduct (w1 w2 k1 k2 : ℝ) :
    (w1-w2)*(k1-k2) = w1*k1+w2*k2-w1*k2-w2*k1 := by ring

/-- PM28: quadratic dependence on the shared angle. -/
theorem pairedQuadraticHarmonic (a b d c s : ℝ)
    (h : c*c+s*s=1) :
    a*c*c+b*s*s+d*c*s =
      (a+b)/2+(a-b)/2*(c*c-s*s)+d*(2*c*s)/2 := by
  nlinarith [congrArg (fun x : ℝ => ((a+b)/2)*x) h]



/-- PM33: signed peak-jet regrouping. The SU2 five-mode
degree and conditional Gibbs integration are analytical. -/
theorem orbitStressPeakJet (k0 k1 l1 k2 l2 c s : ℝ) :
    (k0+k1*c+l1*s+k2*(2*c*c-1)+l2*(2*c*s))
      -(k0+k1+k2)
    = -(k1+4*k2)*(1-c)+(l1+2*l2)*s
       +2*k2*(1-c)^2-2*l2*(1-c)*s := by ring



/-- PM34: scalar four-slot even replica expansion. The
noncommuting multilinear Wilson extension and affine
conditional integration are analytical, not kernel claims. -/
theorem replicaFourSlotEven
    (a b c d p q r t : ℝ) :
    (a+p)*(b+q)*(c+r)*(d+t) +
      (a-p)*(b-q)*(c-r)*(d-t) =
    2*(a*b*c*d+p*q*c*d+p*b*r*d+p*b*c*t+
      a*q*r*d+a*q*c*t+a*b*r*t+p*q*r*t) := by ring



/-- PM39: the signed product-reference covariance cancels whenever
the common-coordinate factor is one. The physical affine
disintegration and normalized return are analytical. -/
theorem affineChargeReturnFactor (a b c : ℝ) :
    a*b-(a*c)*(b*c)=a*b*(1-c*c) := by ring

/-- SP9: complete signed BC5 pair population; x = cosh(d) - 1. -/
theorem resonantSignedPair (x R : ℝ) :
    4*x^2 - R*(x^2+2*x) = x*((4-R)*x-2*R) := by ring

/-- SP9: the gap-velocity curvature has negative sign in the stated
near-diagonal window. This is not a bound on the motion of the mark. -/
theorem resonantGapCurvature (x R : ℝ)
    (hx : 0 ≤ x) (hR : 0 ≤ R) (hR4 : R ≤ 4)
    (hwin : 32*x ≤ R) :
    8*(3*x+2*x^2)-2*R*(1+4*x+2*x^2) ≤ -R := by
  have hx8 : x ≤ 1/8 := by linarith
  have hx2 : 2*x^2 ≤ x/4 := by
    nlinarith [mul_nonneg hx (show 0 ≤ 1/4-2*x by linarith)]
  have hprod : 0 ≤ R*(4*x+2*x^2) :=
    mul_nonneg hR (by positivity)
  nlinarith

/-- SP10: at a coincident band the numerator has no second-order
population while the denominator acquires squared bridge velocity. -/
theorem coincidentSignedPopulation (R w v : ℝ)
    (hR : 0 ≤ R) (hw : 0 ≤ w) :
    0 - R*(2*w*v^2) ≤ 0 := by
  have h : 0 ≤ R*(2*w*v^2) := mul_nonneg hR (by positivity)
  linarith

end DASHI.YM.PhysicalMarkedScore
