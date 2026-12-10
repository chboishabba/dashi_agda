module DASHI.Physics.Plasma.SolarEarthModalWorkWeldExact where

-- Scalar rational coordinate polynomial owners. These do not assert
-- a physical source, positivity, complex matrix diagonalisation or stability.
-- Ring solver donor: SmithFilsingerLocalCayleyMidpointExact.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Rational.Base as Rat using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; _≤_)
import Data.Rational.Properties as QP
open import Relation.Binary.PropositionalEquality using (cong; trans; sym; subst)
import Data.Rational.Tactic.RingSolver as R

-- Scaled available-work identity: no division or hidden nonzero premise.
-- Sum over energy-orthogonal coordinates only after metric weld.
availableWorkScaled : (h j v : ℚ) →
  (h + h + h + h) * (j * v - h * v * v)
    ≡ j * j - (j - (h + h) * v) * (j - (h + h) * v)
availableWorkScaled h j v = R.solve-∀ h j v

-- A scalar eliminated block with certified inverse. This is the exact
-- source-affine Schur row after multiplication by the original D.
schurSourceScaled : (a b c d x y : ℚ) →
  d * (a * x + b * y) - b * (c * x + d * y)
    ≡ (d * a - b * c) * x
schurSourceScaled a b c d x y = R.solve-∀ a b c d x y

-- No interpolation of a missing field: explicit signed input and residual.
-- Pedersen upper envelope: 1+x² - 2x = (x-1)².
pedersenGap : (x : ℚ) →
  1ℚ + x * x - (x + x) ≡ (x - 1ℚ) * (x - 1ℚ)
pedersenGap x = R.solve-∀ x

-- Difference of the two exact, source-owned first-law ledgers.
-- U is final-minus-initial stored energy; C is controller net input.
-- P is useful work, D environmental loss. Other cost K stays separate.
netDifferencePolynomial : (n0 n1 c0 c1 d0 d1 u0 u1 k0 k1 : ℚ) →
  ((n1 + c1 - d1 - u1) - c1 - k1)
    - ((n0 + c0 - d0 - u0) - c0 - k0)
    ≡ (n1 - n0) - (d1 - d0) - (u1 - u0) - (k1 - k0)
netDifferencePolynomial n0 n1 c0 c1 d0 d1 u0 u1 k0 k1 =
  R.solve-∀ n0 n1 c0 c1 d0 d1 u0 u1 k0 k1

-- Restricted terminal current, complex scalar in real quadratures.
-- r is the real part of the terminal impedance, not the full planetary H.
-- Strict positivity and weighted matrix lifting are separate obligations.
terminalQuadratureWorkScaled : (r u w i k : ℚ) →
  (r + r + r + r) * (u * i + w * k - r * (i * i + k * k))
    ≡ u * u + w * w
      - ((u - (r + r) * i) * (u - (r + r) * i)
         + (w - (r + r) * k) * (w - (r + r) * k))
terminalQuadratureWorkScaled r u w i k = R.solve-∀ r u w i k

-- Real quadrature of (a+ib)* (a+ib) and terminal loss congruence
-- in one scalar coordinate: Re(1/(h+ij)) = h/(h²+j²).
-- The inverse and positive denominator must be supplied separately.
terminalCongruenceScaled : (h j x y : ℚ) →
  h * ((h * x + j * y) * (h * x + j * y)
       + (h * y - j * x) * (h * y - j * x))
    ≡ h * (h * h + j * j) * (x * x + y * y)
terminalCongruenceScaled h j x y = R.solve-∀ h j x y

-- Same power-conjugate coefficient in both oriented interface equations.
interfaceCancellation : (x y t : ℚ) →
  x * (0ℚ - t * y) + y * (t * x) ≡ 0ℚ
interfaceCancellation x y t = R.solve-∀ x y t

-- Four times the storage difference with doubled midpoint x+y.
-- The actual midpoint equation supplies the force/dissipation factor.
midpointStorageScaled : (m x y : ℚ) →
  m * (y * y - x * x) ≡ (x + y) * (m * (y - x))
midpointStorageScaled m x y = R.solve-∀ m x y

-- Causal load's internal transfer is not environmental loss.
-- In the aggregate ledger it cancels, retaining receiver dissipation.
causalLoadExchange : (x z b t g : ℚ) →
  x * (0ℚ - b * (g * b * x + t * z))
    + z * (t * b * x - z)
  ≡ 0ℚ - (g * (b * x) * (b * x) + z * z)
causalLoadExchange x z b t g = R.solve-∀ x z b t g

-- Local lab-frame work is neutral-frame work less mechanical transfer.
neutralFrameWork : (e w j : ℚ) →
  e * j ≡ (e + w) * j - w * j
neutralFrameWork e w j = R.solve-∀ e w j

-- Pullback by the SAME physical trace coefficient, with cell volume.
cellWorkPullback : (v p s x : ℚ) →
  x * (v * p * s * p * x) ≡ v * (p * x) * s * (p * x)
cellWorkPullback v p s x = R.solve-∀ v p s x

-- Antisymmetric Hall exchange cancels between two coordinates.
hallWorkCancellation : (h x y : ℚ) →
  x * (h * y) - y * (h * x) ≡ 0ℚ
hallWorkCancellation h x y = R.solve-∀ h x y

-- Oriented triangle boundary applied to a vertex gradient.
triangleCurlGradient : (a b c : ℚ) →
  (c - b) - (c - a) + (b - a) ≡ 0ℚ
triangleCurlGradient a b c = R.solve-∀ a b c

-- Oriented tetrahedron boundary applied to edge circulation.
tetrahedronDivCurl : (ab ac ad bc bd cd : ℚ) →
  ((cd - bd + bc) - (cd - ad + ac)
    + (bd - ad + ab)) - (bc - ac + ab) ≡ 0ℚ
tetrahedronDivCurl ab ac ad bc bd cd =
  R.solve-∀ ab ac ad bc bd cd

-- Gauss continuity from identical signed current on both updates.
gaussResidualTransport : (d q i : ℚ) →
  (d - i) - (q - i) ≡ d - q
gaussResidualTransport d q i = R.solve-∀ d q i

-- Charge continuity must use the same environmental, receiver and source current.
loadedGaussTransport : (d q env load src : ℚ) →
  (d - (env + load - src)) - (q - (env + load - src)) ≡ d - q
loadedGaussTransport d q env load src = R.solve-∀ d q env load src

-- Signed receiver input equals dissipation plus internal storage rate.
receiverStorageRate : (v z g t : ℚ) →
  v * (g * v + t * z) ≡
    (g * v * v + z * z) + z * (t * v - z)
receiverStorageRate v z g t = R.solve-∀ v z g t

-- Along a zero-loss terminal direction, the quadratic gain vanishes
-- in a scalar coordinate; its linear source work survives.
nullDirectionWork : (u i : ℚ) →
  u * i - 0ℚ * i * i ≡ u * i
nullDirectionWork u i = R.solve-∀ u i

-- The lab-frame and mechanical efforts both consume the same current.
-- w denotes the signed neutral-motion electric contribution.
neutralCoupledWork : (e w j : ℚ) →
  e * j + w * j ≡ (e + w) * j
neutralCoupledWork e w j = R.solve-∀ e w j

-- Joint electric and material trace, including cross dissipation.
jointTraceLoss : (s e w : ℚ) →
  s * (e + w) * (e + w)
    ≡ s * e * e + (s * e * w + s * w * e) + s * w * w
jointTraceLoss s e w = R.solve-∀ s e w


-- W4 exact scalar heating-fibre completion, before positive division.
heatingFibreScaled : (h g k z : ℚ) →
  h * (h * z * z + (g + g) * z + k)
    ≡ h * k - g * g + (h * z + g) * (h * z + g)
heatingFibreScaled h g k z = R.solve-∀ h g k z

-- Whitened observation coordinate. For lambda >= 0 the multiplier
-- 1+lambda*c*c is positive; a feasible residual gives the lower bound
-- after division. Orthogonal residual and sum are separate lifts.
heatingDualScaled : (x c y l r : ℚ) →
  (1ℚ + l * c * c) * (x * x + l * ((c * x - y) * (c * x - y) - r * r))
    ≡ (l * y * y - l * r * r * (1ℚ + l * c * c))
      + ((1ℚ + l * c * c) * x - l * c * y)
        * ((1ℚ + l * c * c) * x - l * c * y)
heatingDualScaled x c y l r = R.solve-∀ x c y l r


-- Thermal storage and signed environmental export are the same original
-- heat row, not a second copy of collisional dissipation.
thermalStorageWeld : (c k h t u e q p : ℚ) →
  (c + h * k) * u - (c * t + q + h * p + h * k * e)
    ≡ c * (u - t) - q - h * p + h * k * (u - e)
thermalStorageWeld c k h t u e q p = R.solve-∀ c k h t u e q p

-- Receiver useful and parasitic losses are disjoint shares.
receiverPartition : (η w : ℚ) → η * w + (1ℚ - η) * w ≡ w
receiverPartition η w = R.solve-∀ η w


-- Source backreaction in one real power-normalized incident/outgoing mode.
-- Complex quadratures and weighted vector lifting are separate obligations.
incidentOutgoingWork : (a k x : ℚ) →
  a * a - (a - k * x) * (a - k * x)
    ≡ x * ((k * a + k * a) - k * k * x)
incidentOutgoingWork a k x = R.solve-∀ a k x

-- Critical coupling comparison after clearing positive denominators.
-- When m²=t²+d² and m>0 the right side is a nonnegative square.
criticalCouplingGap : (m g t d : ℚ) →
  m * ((t + g) * (t + g) + d * d)
    - g * ((t + m) * (t + m) + d * d)
    ≡ m * (m - g) * (m - g)
      + (m - g) * (t * t + d * d - m * m)
criticalCouplingGap m g t d = R.solve-∀ m g t d


-- Reverse source-admission disk: coherent real input a, outgoing quadratures
-- b,c. After substituting t=a²-b²-c² and d=2ac, the residual is 4a²b².
-- Positive division, complex/vector lifting, physical coupling membership
-- and interval enclosure are separate obligations.
reverseAdmissionDisk : (a b c : ℚ) →
  (a * a + a * a + a * a + a * a)
    * (a * a - (a * a - b * b - c * c))
    - ((a * c + a * c) * (a * c + a * c))
  ≡ (a * a + a * a + a * a + a * a) * b * b
reverseAdmissionDisk a b c = R.solve-∀ a b c

-- Directional maximal-radius polynomial, with the separate premise
-- m²=1+d². This identity retains the premise as an explicit residual.
reverseRadiusScaled : (m d : ℚ) →
  (1ℚ + m) * (1ℚ + m) - (1ℚ + m + 1ℚ + m) - d * d
  ≡ m * m - 1ℚ - d * d
reverseRadiusScaled m d = R.solve-∀ m d


-- Structured coherent coupling: the squared denominator of the rank-one
-- reverse witness. If t = a²-b²-c², this is 2a²-t+2ab.
structuredCouplingDenominator : (a b c : ℚ) →
  (a + b) * (a + b) + c * c
    ≡ (a * a + a * a) - (a * a - b * b - c * c) + (a * b + a * b)
structuredCouplingDenominator a b c = R.solve-∀ a b c

-- Finite material resolvent difference after multiplication by the
-- two nonzero denominators. Matrix lift uses the ordered resolvent identity.
materialDifferenceScaled : (n m a b : ℚ) →
  m * a - n * b ≡ (m - n) * a + n * (a - b)
materialDifferenceScaled n m a b = R.solve-∀ n m a b


-- Exterior elimination: real scalar self-energy after clearing the
-- common positive complex denominator. g is the wave coupling, h the
-- external competing loss; matrix lifting requires ordered adjoints.
exteriorLossPartitionScaled : (l h g : ℚ) →
  l * l * (h + g * g) ≡ (l * g) * (l * g) + l * l * h
exteriorLossPartitionScaled l h g = R.solve-∀ l h g

-- Real power waves: b=a-k*x, source current=2*k*a-k²*x.
-- This is the original boundary source balance, with external storage
-- and losses still owned by the coupled dynamics.
boundaryWavePower : (a k x : ℚ) →
  a * a - (a - k * x) * (a - k * x)
    ≡ x * (k * a + k * a - k * k * x)
boundaryWavePower = incidentOutgoingWork


-- Variable inverse storage metric: four times the energy difference.
-- Endpoint metric and field changes must both be charged in the work ledger.
variableMetricStorageScaled : (n m x y : ℚ) →
  (m * y * y - n * x * x) + (m * y * y - n * x * x)
    ≡ (n + m) * (x + y) * (y - x)
      + (m - n) * (x * x + y * y)
variableMetricStorageScaled n m x y = R.solve-∀ n m x y

-- Time allocation for the constant-drag out-and-back lower bound.
-- Positive time division and metric Cauchy-Schwarz are separate premises.
roundTripTimeGap : (a b : ℚ) →
  (a + b) * (a + b) - (a * b + a * b + a * b + a * b)
    ≡ (a - b) * (a - b)
roundTripTimeGap a b = R.solve-∀ a b


-- Equal-and-opposite species/neutral drag forces consume the relative
-- kinetic energy once. Thermal deposition must use this same loss.
multifluidRelativeDrag : (a b d : ℚ) →
  a * (d * (a - b)) + b * (d * (b - a))
    ≡ d * (a - b) * (a - b)
multifluidRelativeDrag a b d = R.solve-∀ a b d

-- Ionization of one neutral into one positive ion and one electron.
-- Species/element conservation and reaction energetics are separate premises.
ionPairChargeExchange : (i e r q : ℚ) →
  q * (i + r) - q * (e + r) ≡ q * i - q * e
ionPairChargeExchange i e r q = R.solve-∀ i e r q


-- Conservative packet mixing: clearing the positive total mass yields
-- the exact relative-velocity square. Vector summation and a positive
-- total-mass premise remain separate; no assertion of physical flux law.
transportMixingSquare : (a b u v : ℚ) →
  (a + b) * (a * u * u + b * v * v)
    - (a * u + b * v) * (a * u + b * v)
  ≡ a * b * (u - v) * (u - v)
transportMixingSquare a b u v = R.solve-∀ a b u v


-- Source-supported semidefinite terminal completion. The ordered matrix
-- factorisation R=T T*, U=T c is a separate interface hypothesis; once
-- it is supplied, these identities sum over *all* real quadratures,
-- including exact zero-loss directions, without a rank assumption.
open import Data.List.Base using (List; []; _∷_)
open import Data.Product using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (cong₂)

sourceCoordinateWorkScaled : (c y : ℚ) →
  (c * y - y * y) + (c * y - y * y)
    + ((c * y - y * y) + (c * y - y * y))
  ≡ c * c - (c - (y + y)) * (c - (y + y))
sourceCoordinateWorkScaled c y = R.solve-∀ c y

sourceWork4 : List (ℚ × ℚ) → ℚ
sourceWork4 [] = 0ℚ
sourceWork4 ((c , y) ∷ xs) =
  ((c * y - y * y) + (c * y - y * y)
    + ((c * y - y * y) + (c * y - y * y))) + sourceWork4 xs

sourceCap4 : List (ℚ × ℚ) → ℚ
sourceCap4 [] = 0ℚ
sourceCap4 ((c , y) ∷ xs) = c * c + sourceCap4 xs

sourceGap4 : List (ℚ × ℚ) → ℚ
sourceGap4 [] = 0ℚ
sourceGap4 ((c , y) ∷ xs) =
  (c - (y + y)) * (c - (y + y)) + sourceGap4 xs

sourceRegroup : (a b c d : ℚ) →
  (a - b) + (c - d) ≡ (a + c) - (b + d)
sourceRegroup a b c d = R.solve-∀ a b c d

zeroMinusSelf : (x : ℚ) → x - x ≡ 0ℚ
zeroMinusSelf x = R.solve-∀ x

-- All finite quadrature counts, not just the scalar or two-port fixture.
-- The nonnegativity of sourceGap4 and positive division by four use the
-- ordered-rational lift, not asserted by this polynomial identity alone.
sourceCompletionAllCoordinates :
  (xs : List (ℚ × ℚ)) →
  sourceWork4 xs ≡ sourceCap4 xs - sourceGap4 xs
sourceCompletionAllCoordinates [] = sym (zeroMinusSelf 0ℚ)
sourceCompletionAllCoordinates ((c , y) ∷ xs) =
  trans
    (cong₂ _+_ (sourceCoordinateWorkScaled c y)
      (sourceCompletionAllCoordinates xs))
    (sourceRegroup (c * c) ((c - (y + y)) * (c - (y + y)))
      (sourceCap4 xs) (sourceGap4 xs))


-- Weighted trace/transpose work for any finite real coordinate row.
-- The sampled trace and its lift use the same entries and quadrature weight.
-- Complex Hermitian lifting and integration limits are separate obligations.
traceDot : List (ℚ × ℚ) → ℚ
traceDot [] = 0ℚ
traceDot ((a , x) ∷ xs) = a * x + traceDot xs

traceLiftWork : ℚ → ℚ → List (ℚ × ℚ) → ℚ
traceLiftWork w h [] = 0ℚ
traceLiftWork w h ((a , x) ∷ xs) =
  x * (w * h * a) + traceLiftWork w h xs

traceWorkZero : (w h : ℚ) → w * h * 0ℚ ≡ 0ℚ
traceWorkZero w h = R.solve-∀ w h

traceWorkStep : (w h a x t : ℚ) →
  w * h * (a * x + t) ≡ x * (w * h * a) + w * h * t
traceWorkStep w h a x t = R.solve-∀ w h a x t

traceAdjointAllCoordinates : (w h : ℚ) (xs : List (ℚ × ℚ)) →
  w * h * traceDot xs ≡ traceLiftWork w h xs
traceAdjointAllCoordinates w h [] = traceWorkZero w h
traceAdjointAllCoordinates w h ((a , x) ∷ xs) =
  trans (traceWorkStep w h a x (traceDot xs))
    (cong (λ v → x * (w * h * a) + v)
      (traceAdjointAllCoordinates w h xs))


-- Endpoint effort metric, including symmetric off-diagonal storage.
-- The physical storage is one half of the quadratic form.
endpointMetricDiagonal : (a b x y : ℚ) →
  b * y * y - a * x * x
  ≡ (x + y) * (b * y - a * x) - (b - a) * x * y
endpointMetricDiagonal a b x y = R.solve-∀ a b x y

endpointMetricSymmetricPair : (a b x u y v : ℚ) →
  (b * y * v - a * x * u) + (b * y * v - a * x * u)
  ≡ (x + y) * (b * v - a * u)
    + (u + v) * (b * y - a * x)
    - (b - a) * (x * v + u * y)
endpointMetricSymmetricPair a b x u y v = R.solve-∀ a b x u y v

-- Summing diagonal and unordered off-diagonal pair identities gives
-- the finite symmetric matrix endpoint metric work identity. The
-- matrix enumeration, positivity, physical material and actuator
-- realization are separate lifts, not asserted by these ring lemmas.


-- A weak Gauss moment is propagated only if material charge and the
-- separately tagged nonmaterial boundary charge pay the same current.
-- d, m, b are initial displacement/material/other charge moments.
-- i, j are integrated signed material and other outward currents.
-- f is the particle-transport charge increment, not a fitted current.
weakGaussResidualStep : (d m b i j f : ℚ) →
  ((d - i - j) - (m + f) - (b - j))
  ≡ (d - m - b) - (i + f)
weakGaussResidualStep d m b i j f = R.solve-∀ d m b i j f

-- With f = -i the initial residual is preserved, for each weak row.
-- An actual compatible gradient/charge/flux complex must supply f=-i.
weakGaussSameCurrent : (d m b i j : ℚ) →
  ((d - i - j) - (m - i) - (b - j))
  ≡ d - m - b
weakGaussSameCurrent d m b i j = R.solve-∀ d m b i j

-- Drag heat is internal transfer, not an additional external loss.
-- A subsequent conservative reaction remap exchanges kinetic,
-- thermal and chemical storage while adding only its tagged input.
materialRemapLedger : (n l h k u c r a z : ℚ) →
  (n - l - h - k) + (h - u - c) + (r - a - z)
  ≡ n + r - l - ((k + a) + (u + z) + c)
materialRemapLedger n l h k u c r a z = R.solve-∀ n l h k u c r a z


-- Finite path composition in the scalar-potential chart. The continuous
-- line-integral / gradient identity supplies each edge difference.
pathPotentialWork : ℚ → List ℚ → ℚ → ℚ
pathPotentialWork a [] b = b - a
pathPotentialWork a (v ∷ vs) b = (v - a) + pathPotentialWork v vs b

pathPotentialRegroup : (a v b : ℚ) →
  (v - a) + (b - v) ≡ b - a
pathPotentialRegroup a v b = R.solve-∀ a v b

pathPotentialTelescopes : (a : ℚ) (vs : List ℚ) (b : ℚ) →
  pathPotentialWork a vs b ≡ b - a
pathPotentialTelescopes a [] b = R.solve-∀ a b
pathPotentialTelescopes a (v ∷ vs) b =
  trans (cong (λ t → (v - a) + t) (pathPotentialTelescopes v vs b))
    (pathPotentialRegroup a v b)

-- Weak Gauss convention: grad psi is the electric test field;
-- integration by parts deposits minus psi times material charge.
pathChargeSign : (a b q : ℚ) →
  (0ℚ - (b - a) * q) ≡ (0ℚ - b) * q - (0ℚ - a) * q
pathChargeSign a b q = R.solve-∀ a b q


-- Passive path drift: number transfer is dt * beta * q * V.
-- Its field work is the same signed charge transfer times path voltage.
-- Nonnegative dt and beta, ordered sum, and physical mobility are
-- independent hypotheses, not asserted by the polynomial identity.
pathDriftWork : (dt beta q v : ℚ) →
  (dt * beta * q * v) * q * v ≡ dt * beta * (q * v) * (q * v)
pathDriftWork dt beta q v = R.solve-∀ dt beta q v

-- Heat receives the same work removed from field storage, so it is
-- internal exchange rather than a second external loss.
pathDriftInternalHeat : (field0 field1 heat0 heat1 loss work : ℚ) →
  (field1 - field0 + loss + work) + (heat1 - heat0 - work)
  ≡ (field1 - field0) + (heat1 - heat0) + loss
pathDriftInternalHeat field0 field1 heat0 heat1 loss work =
  R.solve-∀ field0 field1 heat0 heat1 loss work


-- Inertial path force and current use one bilinear pairing. Summation
-- over the same field/velocity coordinates gives skew block exchange;
-- traceAdjointAllCoordinates supplies the finite-row owner.
pathInertialExchange : (x b v : ℚ) →
  (0ℚ - x * b * v) + v * (b * x) ≡ 0ℚ
pathInertialExchange x b v = R.solve-∀ x b v

-- Scalar midpoint kinetic difference with frozen mass, scaled by two.
pathInertialMidpoint : (m x y : ℚ) →
  m * y * y - m * x * x ≡ (x + y) * (m * (y - x))
pathInertialMidpoint m x y = R.solve-∀ m x y

-- Drift reduction of a single positive drag coordinate, without division:
-- d*v=f and force/flux pairing imply the same quadratic work.
pathStaticDragWork : (d v : ℚ) → (d * v) * v ≡ d * (v * v)
pathStaticDragWork d v = R.solve-∀ d v

-- Momentum remap retains kinetic energy by depositing mixing heat.
-- The nonnegative mixing result itself requires the positive mass and
-- convexity lift (not proved by this rational cancellation identity).
pathInertialRemapLedger : (k0 k1 u0 u1 h : ℚ) →
  (k1 - k0) + (u1 - u0 - h) ≡ (k1 + u1) - (k0 + u0) - h
pathInertialRemapLedger k0 k1 u0 u1 h = R.solve-∀ k0 k1 u0 u1 h


-- Quadratic density-energy store, scaled by two.  Reference inventory r
-- is fixed during transport; alpha is the declared positive stiffness.
pathDensityDiscreteGradient : (a r n0 n1 : ℚ) →
  a * (n1 - r) * (n1 - r) - a * (n0 - r) * (n0 - r)
  ≡ (a * (n1 - r) + a * (n0 - r)) * (n1 - n0)
pathDensityDiscreteGradient a r n0 n1 = R.solve-∀ a r n0 n1

-- Thermodynamic work is the negative of the storage increment when the
-- same flux supplies the discrete-gradient pairing. The identity is
-- independent of the quadratic choice if the chain rule is supplied.
pathDensityExchange : (mu f dt : ℚ) →
  (0ℚ - dt * mu * f) + mu * (dt * f) ≡ 0ℚ
pathDensityExchange mu f dt = R.solve-∀ mu f dt

-- Internal heat and density stores must not be counted twice.
pathDensityLedger : (e k u c l w : ℚ) →
  (e + k + l - w) + (u + c + w) ≡ e + k + u + c + l
pathDensityLedger e k u c l w = R.solve-∀ e k u c l w


-- Two packet kinetic variance, scaled by total mass and twice energy.
-- Positive mass, division, all-packet sum and vector positivity are
-- separate lifts. Avoid subtracting nearly equal kinetic stores.
packetMixingVariance : (a b u v : ℚ) →
  (a + b) * (a * u * u + b * v * v)
    - (a * u + b * v) * (a * u + b * v)
  ≡ a * b * (u - v) * (u - v)
packetMixingVariance a b u v = R.solve-∀ a b u v

-- Given an exact discrete thermodynamic chain rule, the two effort
-- pairings cancel the reversible force work. No analytic EOS asserted.
entropyPathExchange : (mu t dn ds : ℚ) →
  (0ℚ - (mu * dn + t * ds)) + (mu * dn + t * ds) ≡ 0ℚ
entropyPathExchange mu t dn ds = R.solve-∀ mu t dn ds


-- Whole-system two-arm comparison: the same incident budget is retained.
-- This is a rational ledger identity; matrix PSD and physical source
-- covariance admission are separate lifts, not asserted here.
wholeSameIncidentLedger : (a b0 b1 d0 d1 l0 l1 : ℚ) →
  ((a - b1 - d1 - l1) - (a - b0 - d0 - l0))
  ≡ (b0 - b1) + (d0 - d1) + (l0 - l1)
wholeSameIncidentLedger a b0 b1 d0 d1 l0 l1 =
  R.solve-∀ a b0 b1 d0 d1 l0 l1

wholeCovarianceDifference : (a b c d w v : ℚ) →
  (w * c + v * d) - (w * a + v * b)
  ≡ w * (c - a) + v * (d - b)
wholeCovarianceDifference a b c d w v = R.solve-∀ a b c d w v

wholeUsefulDifference : (e0 e1 w0 w1 c0 c1 : ℚ) →
  (e1 * w1 - c1) - (e0 * w0 - c0)
  ≡ (e1 * w1 - e0 * w0) - (c1 - c0)
wholeUsefulDifference e0 e1 w0 w1 c0 c1 = R.solve-∀ e0 e1 w0 w1 c0 c1


-- Internal power cancellation on the same linked wave coordinates.
-- Unitary coordinate lift, positivity and matrix sums remain separate.
branchInternalWorkCancel : (a b i o : ℚ) →
  ((a + i) - (b + o)) + (o - i) ≡ a - b
branchInternalWorkCancel a b i o = R.solve-∀ a b i o


-- Common voltage-wave convention: b = e - a, i = a - b.
-- e and i are normalized by reciprocal square roots of the SAME positive
-- admittance. A sign flip of b preserves its square, but not feedback.
voltageWaveWork : (a b : ℚ) →
  (a + b) * (a - b) ≡ a * a - b * b
voltageWaveWork a b = R.solve-∀ a b

-- Exact all-coordinate RMS power lift, no restriction on list length.
waveWorkSum : List (ℚ × ℚ) → ℚ
waveWorkSum [] = 0ℚ
waveWorkSum ((a , b) ∷ xs) = (a + b) * (a - b) + waveWorkSum xs

waveNormDifference : List (ℚ × ℚ) → ℚ
waveNormDifference [] = 0ℚ
waveNormDifference ((a , b) ∷ xs) = (a * a - b * b) + waveNormDifference xs

voltageWaveWorkAll : (xs : List (ℚ × ℚ)) →
  waveWorkSum xs ≡ waveNormDifference xs
voltageWaveWorkAll [] = refl
voltageWaveWorkAll ((a , b) ∷ xs) =
  cong₂ _+_ (voltageWaveWork a b) (voltageWaveWorkAll xs)

-- A return perturbation changes the receiver amplitude, not independently
-- its power. The mixed term is essential when the phase is coherent.
receiverAmplitudeDifference : (v d : ℚ) →
  (v + d) * (v + d) - v * v ≡ (v + v) * d + d * d
receiverAmplitudeDifference v d = R.solve-∀ v d

-- Common-source covariance moment dual: F = R + lambda H in each trace
-- coordinate. Lifting over all entries and PSD pairing is separate.
sourceMomentDualCoordinate : (r l h c : ℚ) →
  (r + l * h) * c ≡ r * c + l * (h * c)
sourceMomentDualCoordinate r l h c = R.solve-∀ r l h c

-- Exact two-arm restored net identity, independent of boundary resolution.
-- Each arm's source, useful work, all external charges and restoration
-- must come from the same produced state.
restoredNetDifference : (a b p q k l s t : ℚ) →
  ((a - p - k - s) - (b - q - l - t))
  ≡ (a - b) - (p - q) - (k - l) - (s - t)
restoredNetDifference a b p q k l s t = R.solve-∀ a b p q k l s t


-- Longitudinal elimination: pair with the reopened coordinate. If the
-- longitudinal current is zero, its work term disappears; the remaining
-- tensor work is the SAME transverse contraction, not a fitted scalar.
longitudinalWorkSplit : (ex ey ez jx jy jz : ℚ) →
  ex * jx + ey * jy + ez * jz ≡ (ex * jx + ey * jy) + ez * jz
longitudinalWorkSplit ex ey ez jx jy jz = R.solve-∀ ex ey ez jx jy jz

longitudinalZeroWork : (ex ey ez jx jy : ℚ) →
  ex * jx + ey * jy + ez * 0ℚ ≡ ex * jx + ey * jy
longitudinalZeroWork ex ey ez jx jy = R.solve-∀ ex ey ez jx jy

-- Physical face metric: both wave effort and flow scaled by same sqrt
-- area. Its square must be the independently owned SI area.
faceMetricWork : (r e i : ℚ) →
  (r * e) * (r * i) ≡ (r * r) * (e * i)
faceMetricWork r e i = R.solve-∀ r e i


-- Actual external wave forcing and its matched damping must use the
-- same midpoint effort. The internal material/receiver terms are not
-- independently optimized or counted as extra natural-source energy.
waveMidpointSource : (a k x : ℚ) →
  x * ((k * a + k * a) - k * k * x)
  ≡ a * a - (a - k * x) * (a - k * x)
waveMidpointSource a k x = R.solve-∀ a k x

-- A signed heat exchange is a boundary input, not an internal drag
-- loss. Same-window energy balance retains it independently of natural
-- EM input and useful/parasitic receiver output.
externalHeatLedger : (s n h r d : ℚ) →
  ((s + r + d) - n) - h ≡ (s + r + d) - (n + h)
externalHeatLedger s n h r d = R.solve-∀ s n h r d

-- Entropy production and external exchange telescope on the same
-- history, with no fictitious sink. A positive production requires a
-- compensating negative external entropy flow at exact restoration.
entropyStepRegroup : (a b c : ℚ) →
  (b - a) + (c - b) ≡ c - a
entropyStepRegroup a b c = R.solve-∀ a b c

entropyRestoredBalance : (s p e : ℚ) →
  s ≡ s + (p + e) → e ≡ 0ℚ - p
entropyRestoredBalance s p e eq =
  trans (expand s p e)
    (trans (cong (λ t → t - (s + p)) (sym eq))
      (cancel s p))
  where
  expand : (s p e : ℚ) → e ≡ (s + (p + e)) - (s + p)
  expand s p e = R.solve-∀ s p e
  cancel : (s p : ℚ) → s - (s + p) ≡ 0ℚ - p
  cancel s p = R.solve-∀ s p



-- Reverse midpoint material row: the required generalized force is
-- determined by the desired midpoint on the actual evolution, not a
-- second independent state update. dt/inverse mass and vector lifts
-- are owned by the actual assembled system.
reverseMidpointForce : (m v v0 a h f : ℚ) →
  f ≡ m * (v - v0) - a - h →
  m * (v - v0) ≡ a + h + f
reverseMidpointForce m v v0 a h f eq =
  trans (expand m v v0 a h)
    (cong (λ z → a + h + z) (sym eq))
  where
  expand : (m v v0 a h : ℚ) →
    m * (v - v0) ≡ a + h + (m * (v - v0) - a - h)
  expand m v v0 a h = R.solve-∀ m v v0 a h

-- The incident work is the SAME common positive incoming wave norm.
-- Signed natural = incident - outgoing. Positive heat injection and
-- signed actuator work are charged once; heat export and unrecovered
-- mechanical work are the residual costs.
restoredLeakageIdentity :
  (i o d p qin qout w lost c : ℚ) →
  (((i - o) + (qin - qout) + w - d - p) - qin - (w + lost) - c)
  ≡ i - (o + d + p + qout + lost + c)
restoredLeakageIdentity i o d p qin qout w lost c =
  R.solve-∀ i o d p qin qout w lost c

-- Both arms share the incident budget, so it cancels identically in
-- the incremental work. Neither common history nor restoration
-- is inferred from the algebraic identity.
sharedIncidentLeakageDifference : (i l0 l1 : ℚ) →
  (i - l1) - (i - l0) ≡ l0 - l1
sharedIncidentLeakageDifference i l0 l1 = R.solve-∀ i l0 l1

-- Charge recovery never pays more than the supplied signed work
-- when an independently justified nonnegative unrecovered gap is used.
actuatorChargeGap : (w l : ℚ) → (w + l) - w ≡ l
actuatorChargeGap w l = R.solve-∀ w l


-- Coarse temporal averaging removes a nonnegative within-bin moment.
-- Centered first moment must vanish on the SAME weighted sample support.
-- This is the scalar coordinate expansion, not an assertion that the
-- instrument resolves sub-sample or aliased natural-source power.
temporalMomentSplit : (w m x : ℚ) →
  w * x * x ≡ w * m * m + (w * (x - m) * (x - m) + (w + w) * m * (x - m))
temporalMomentSplit w m x = R.solve-∀ w m x

-- Two fields with identical mean on a bin can have arbitrary variance.
-- This exact pair is a nullspace of the equal-duration averaging map.
temporalMeanNullPair : (m d : ℚ) →
  (m + d) + (m - d) ≡ m + m
temporalMeanNullPair m d = R.solve-∀ m d

temporalNullPairEnergy : (m d : ℚ) →
  (m + d) * (m + d) + (m - d) * (m - d)
  ≡ (m * m + m * m) + (d * d + d * d)
temporalNullPairEnergy m d = R.solve-∀ m d


-- Static-envelope gap, all finite duration-weighted catalogue choices.
-- Given nonnegative duration and pointwise nonnegative gap, summation
-- yields a nonnegative total gap; this identity supplies the algebraic
-- lift, with ordered positivity owned separately. No assertion of
-- attainable static states, common forcing or memoryless physics.
staticEnvelopeDuration : List (ℚ × ℚ) → ℚ
staticEnvelopeDuration [] = 0ℚ
staticEnvelopeDuration ((w , v) ∷ xs) = w + staticEnvelopeDuration xs

staticEnvelopeWork : List (ℚ × ℚ) → ℚ
staticEnvelopeWork [] = 0ℚ
staticEnvelopeWork ((w , v) ∷ xs) = w * v + staticEnvelopeWork xs

staticEnvelopeGap : ℚ → List (ℚ × ℚ) → ℚ
staticEnvelopeGap m [] = 0ℚ
staticEnvelopeGap m ((w , v) ∷ xs) = w * (m - v) + staticEnvelopeGap m xs

staticEnvelopeSplit : (m : ℚ) (xs : List (ℚ × ℚ)) →
  m * staticEnvelopeDuration xs - staticEnvelopeWork xs ≡ staticEnvelopeGap m xs
staticEnvelopeSplit m [] = R.solve-∀ m
staticEnvelopeSplit m ((w , v) ∷ xs) =
  trans (step m w v (staticEnvelopeDuration xs) (staticEnvelopeWork xs))
        (cong (λ z → w * (m - v) + z) (staticEnvelopeSplit m xs))
  where
  step : (m w v t p : ℚ) →
    m * (w + t) - (w * v + p) ≡ w * (m - v) + (m * t - p)
  step m w v t p = R.solve-∀ m w v t p

-- Reverse decomposition for adaptation vs genuine dynamical benefit.
-- b: best fixed passive work; a: ideal adaptive static work; d: dynamic
-- excess above that ceiling; c: all extra charged work.
adaptiveDynamicGap : (a b d c : ℚ) →
  (a + d - c) - b ≡ (a - b - c) + d
adaptiveDynamicGap a b d c = R.solve-∀ a b d c


-- Ordered lift of the actual existing duration-weighted envelope.
-- Standard library order operations reused from the master owner
-- NSTriadKNRationalOrderedFiniteL2 (positive multiplication and addition).
-- No claim that the supplied maximum covers physically attainable states.
StaticEnvelopeAdmitted : ℚ → List (ℚ × ℚ) → Set
StaticEnvelopeAdmitted m [] = 0ℚ ≤ 0ℚ
StaticEnvelopeAdmitted m ((w , v) ∷ xs) =
  (0ℚ ≤ w) × ((v ≤ m) × StaticEnvelopeAdmitted m xs)

staticEnvelopeBound : (m : ℚ) (xs : List (ℚ × ℚ)) →
  StaticEnvelopeAdmitted m xs →
  staticEnvelopeWork xs ≤ m * staticEnvelopeDuration xs
staticEnvelopeBound m [] ok =
  subst (λ upper → 0ℚ ≤ upper)
    (sym (QP.*-zeroʳ m)) QP.≤-refl
staticEnvelopeBound m ((w , v) ∷ xs) (wn , (vm , rest)) =
  let
    instance
      wNN = Rat.nonNegative wn
    point : w * v ≤ w * m
    point = QP.*-monoˡ-≤-nonNeg w vm
    expand : (m w t : ℚ) → m * (w + t) ≡ w * m + m * t
    expand m w t = R.solve-∀ m w t
  in subst (λ upper → staticEnvelopeWork ((w , v) ∷ xs) ≤ upper)
    (sym (expand m w (staticEnvelopeDuration xs)))
    (QP.+-mono-≤ point (staticEnvelopeBound m xs rest))

-- The sum and difference identify aggregate directed work, not the
-- directional source covariance. No inverse normalization inferred.
waveMomentIncomingTwice : (i o : ℚ) →
  (i + o) + (i - o) ≡ i + i
waveMomentIncomingTwice i o = R.solve-∀ i o

waveMomentOutgoingTwice : (i o : ℚ) →
  (i + o) - (i - o) ≡ o + o
waveMomentOutgoingTwice i o = R.solve-∀ i o

-- Counterpropagating paired work can change without changing net flux.
waveNetUnobservableCommon : (i o k : ℚ) →
  (i + k) - (o + k) ≡ i - o
waveNetUnobservableCommon i o k = R.solve-∀ i o k

-- A shared model error scale multiplies the contrast, not the sum.
pairedCommonScaleDifference : (a p0 p1 e0 e1 : ℚ) →
  (a * p1 + e1) - (a * p0 + e0) ≡ a * (p1 - p0) + (e1 - e0)
pairedCommonScaleDifference a p0 p1 e0 e1 = R.solve-∀ a p0 p1 e0 e1


-- Innovation energy change, scaled by two. The linear term vanishes
-- in conditional expectation ONLY under a predictable pre-kick state
-- and inverse storage metric, and conditionally centered impulses.
-- Matrix/conditional expectation and physical covariance premises
-- are external to this scalar ring identity.
innovationEnergySplit : (g p x : ℚ) →
  g * (p + x) * (p + x) - g * p * p
  ≡ (g * p * x + g * p * x) + g * x * x
innovationEnergySplit g p x = R.solve-∀ g p x

-- Cross-metric entry; sum over the original common momentum frame.
innovationEnergyCross : (g p q x y : ℚ) →
  g * (p + x) * (q + y) - g * p * q
  ≡ g * p * y + g * x * q + g * x * y
innovationEnergyCross g p q x y = R.solve-∀ g p q x y


-- Opposed control histories: b is the identical reference port, e the
-- even field residual, o the odd field residual. Twice the even work
-- contrast avoids division. Quadratic observation is NOT nonlinear flow.
sourceParityEvenTwice : (a b e o h : ℚ) →
  h * ((b + e + o) * (a + a - (b + e + o))
     + (b + e - o) * (a + a - (b + e - o))
     - (b * (a + a - b) + b * (a + a - b)))
  ≡ (h + h) * ((a - b + (a - b)) * e - e * e - o * o)
sourceParityEvenTwice a b e o h = R.solve-∀ a b e o h

sourceParityOddTwice : (a b e o h : ℚ) →
  h * ((b + e + o) * (a + a - (b + e + o))
     - (b + e - o) * (a + a - (b + e - o)))
  ≡ (h + h + h + h) * (a - b - e) * o
sourceParityOddTwice a b e o h = R.solve-∀ a b e o h

receiverParityEvenTwice : (b e o h : ℚ) →
  h * ((b + e + o) * (b + e + o) + (b + e - o) * (b + e - o)
       - (b * b + b * b))
  ≡ (h + h) * ((b + b) * e + e * e + o * o)
receiverParityEvenTwice b e o h = R.solve-∀ b e o h

receiverParityOddTwice : (b e o h : ℚ) →
  h * ((b + e + o) * (b + e + o) - (b + e - o) * (b + e - o))
  ≡ (h + h + h + h) * (b + e) * o
receiverParityOddTwice b e o h = R.solve-∀ b e o h

-- Even work can be nonzero for a purely odd field perturbation.
-- This identity isolates the observation-only contribution.
receiverLinearObservationEvenTwice : (b o h : ℚ) →
  h * ((b + o) * (b + o) + (b - o) * (b - o) - (b * b + b * b))
  ≡ (h + h) * o * o
receiverLinearObservationEvenTwice b o h = R.solve-∀ b o h


-- Matched midpoint defect on the SAME baseline pencil.
-- h is half the step; f,g are already duration-weighted forces.
-- This scalar entry identity lifts by finite matrix-row summation.
-- No stability, inverse norm, physical admission or nonlinear gain claim.
midpointFeedbackDefect : (m a dm da h x y b c f g : ℚ) →
  (m - h * a) * (y - c) - (m + h * a) * (x - b)
    - (f - g + h * da * (x + y) - dm * (y - x))
  ≡ ((m + dm) * (y - x) - h * (a + da) * (x + y) - f)
    - (m * (c - b) - h * a * (b + c) - g)
midpointFeedbackDefect m a dm da h x y b c f g =
  R.solve-∀ m a dm da h x y b c f g

-- The post-remap endpoint difference must not be substituted for the
-- midpoint equation's pre-remap velocity.
feedbackEndpointRemap : (y c u v : ℚ) →
  (y - c) + ((u - y) - (v - c)) ≡ u - v
feedbackEndpointRemap y c u v = R.solve-∀ y c u v


-- The donor split is an equality on the original oriented edge.
-- d must be supplied as the absolute magnitude of f by the consumer;
-- no false smooth derivative is inferred at f = 0.
donorSplitScaled : (f d a b : ℚ) →
  (f + d) * a + (f - d) * b
  ≡ f * (a + b) + d * (a - b)
donorSplitScaled f d a b = R.solve-∀ f d a b

-- Exact first-order product plus the paid quadratic remainder for a
-- fixed donor branch. With f = 0 the directional donor is selected
-- by the sign of the increment, not by differentiating |f| as smooth.
donorProductResidual : (f df a da : ℚ) →
  (f + df) * (a + da) - f * a
  ≡ df * a + f * da + df * da
donorProductResidual f df a da = R.solve-∀ f df a da

-- Shared mean/difference reopens the two directed payloads before
-- any unsigned observation; distinct donors can have the same net flux.
donorMeanDifferenceScaled : (f d a b : ℚ) →
  (f * (a + b) + d * (a - b)) + (f * (a + b) - d * (a - b))
  ≡ (f + f) * (a + b)
donorMeanDifferenceScaled f d a b = R.solve-∀ f d a b

-- Exact derivative polynomial of the EOS energy scalar at the
-- reference point after clearing the positive inventory denominator:
-- u changes with inventory and entropy on their original common cell.
-- The actual exponential EOS and positive domain are separate owners.
eosLogEnergyNumerator : (c n e dn de : ℚ) →
  ((c + 1ℚ) * n - e) * dn + n * de
  ≡ (c + 1ℚ) * n * dn - e * dn + n * de
eosLogEnergyNumerator c n e dn de = R.solve-∀ c n e dn de


-- Full midpoint directional expansion in one original scalar row.
-- h is half the original step duration. The remainder is an actual
-- product of the changes in M/A and in endpoint coordinates, not an
-- invented quadratic field observation. Sum common indexed rows for
-- the matrix version; the nonlinear pressure and donor branch remain
-- the separately retained physical owners.
midpointDirectionalProductRemainder :
  (m a dm da h x y dx dy : ℚ) →
  (((m + dm) * ((y + dy) - (x + dx))
      - h * (a + da) * ((y + dy) + (x + dx)))
     - (m * (y - x) - h * a * (y + x)))
     - (m * (dy - dx) + dm * (y - x)
        - h * (a * (dy + dx) + da * (y + x)))
  ≡ dm * (dy - dx) - h * da * (dy + dx)
midpointDirectionalProductRemainder m a dm da h x y dx dy =
  R.solve-∀ m a dm da h x y dx dy

-- Same original signed-work pair, including the mixed residual that
-- survives when both source and field midpoint are varied.
sourceWorkMixedRemainder : (p a dp da h : ℚ) →
  h * ((p + dp) * ((a + da) + (a + da) - (p + dp))
      - p * (a + a - p))
    - h * ((dp * (a + a - (p + p))) + (p + p) * da)
  ≡ h * ((dp + dp) * da - dp * dp)
sourceWorkMixedRemainder p a dp da h = R.solve-∀ p a dp da h


-- The original switched nonlinear polarization uses the SAME physical
-- Maxwell effort T^T x_mid and displacement current T (p1-p0).
-- Four-times storage change is the discrete-gradient work plus the
-- signed parameter-change port. No division, hidden actuator, or
-- physical gain premise. Original dielectric donor:
-- check_ternary_nonlinear_forward.py / SmithFilsinger dispersive work.
nonlinearPolarizationSwitchScaled :
  (a0 a1 p0 p1 beta : ℚ) →
  ((a1 + a1) * p1 * p1 - (a0 + a0) * p0 * p0
    + beta * (p1 * p1 * p1 * p1 - p0 * p0 * p0 * p0))
  ≡ (p1 - p0) *
       ((a0 + a1) * (p0 + p1)
          + beta * (p0 + p1) * (p0 * p0 + p1 * p1))
    + (a1 - a0) * (p0 * p0 + p1 * p1)
nonlinearPolarizationSwitchScaled a0 a1 p0 p1 beta =
  R.solve-∀ a0 a1 p0 p1 beta

-- The same trace coefficient is paired on both sides of the shared
-- source/material interface; the exchange is internal, not extra supply.
nonlinearPolarizationTraceCancellation : (effort trace dp : ℚ) →
  effort * (0ℚ - trace * dp) + (trace * effort) * dp ≡ 0ℚ
nonlinearPolarizationTraceCancellation effort trace dp =
  R.solve-∀ effort trace dp

-- Signed parameter modulation must be retained in the complete energy
-- ledger. Dissipation is not a gain from an already stored polarization.
polarizationWholeWorkLedger :
  (fieldStart fieldEnd materialStart materialEnd
   source load loss relax modulation : ℚ) →
  (fieldEnd - fieldStart + materialEnd - materialStart)
    + load + loss + relax - source - modulation ≡
  (fieldEnd + materialEnd) - (fieldStart + materialStart)
    + load + loss + relax - source - modulation
polarizationWholeWorkLedger fieldStart fieldEnd materialStart materialEnd
                            source load loss relax modulation =
  R.solve-∀ fieldStart fieldEnd materialStart materialEnd
    source load loss relax modulation
