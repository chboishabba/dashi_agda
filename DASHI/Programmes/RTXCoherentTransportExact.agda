module DASHI.Programmes.RTXCoherentTransportExact where

-- Consumer of the existing finite discrete wave carrier, not a continuum
-- Maxwell/Schrodinger claim. Classical linear superposition and finite path
-- expansion; geometric state sufficiency and physical calibration separate.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Empty using (⊥)
open import Data.Integer using (ℤ; +_; -[1+_]; _+_; _*_)
open import Data.Integer.Properties using (+-assoc; +-comm; +-identityˡ; +-identityʳ; *-distribˡ-+; *-zeroʳ)
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; sym; trans)
open import DASHI.Physics.ShiftDiscreteWaveStep using
  (DiscreteWave; mkDiscreteWave; waveAdd; scaleWave; mulI)

zeroWave : DiscreteWave
zeroWave = mkDiscreteWave (+ 0) (+ 0)

waveRightZero : ∀ x → waveAdd x zeroWave ≡ x
waveRightZero (mkDiscreteWave a b) =
  cong₂ mkDiscreteWave (+-identityʳ a) (+-identityʳ b)

waveAssoc : ∀ a b c → waveAdd (waveAdd a b) c ≡ waveAdd a (waveAdd b c)
waveAssoc (mkDiscreteWave a b) (mkDiscreteWave c d) (mkDiscreteWave e f) =
  cong₂ mkDiscreteWave (+-assoc a c e) (+-assoc b d f)

sumWave : List DiscreteWave → DiscreteWave
sumWave [] = zeroWave
sumWave (x ∷ xs) = waveAdd x (sumWave xs)

sumAppend : ∀ xs ys → sumWave (xs ++ ys) ≡ waveAdd (sumWave xs) (sumWave ys)
sumAppend [] ys with sumWave ys
... | mkDiscreteWave a b = sym (cong₂ mkDiscreteWave (+-identityˡ a) (+-identityˡ b))
sumAppend (x ∷ xs) ys =
  trans (cong (waveAdd x) (sumAppend xs ys))
        (sym (waveAssoc x (sumWave xs) (sumWave ys)))

record Linear : Set where
  constructor linear
  field
    run : DiscreteWave → DiscreteWave
    preservesZero : run zeroWave ≡ zeroWave
    preservesAdd : ∀ a b → run (waveAdd a b) ≡ waveAdd (run a) (run b)
open Linear

linearSum : ∀ f xs → run f (sumWave xs) ≡ sumWave (map (run f) xs)
linearSum f [] = preservesZero f
linearSum f (x ∷ xs) =
  trans (preservesAdd f x (sumWave xs))
        (cong (waveAdd (run f x)) (linearSum f xs))

scalarLinear : ℤ → Linear
scalarLinear k = linear (scaleWave k)
  (cong₂ mkDiscreteWave (*-zeroʳ k) (*-zeroʳ k))
  (λ { (mkDiscreteWave a b) (mkDiscreteWave c d) →
      cong₂ mkDiscreteWave (*-distribˡ-+ k a c) (*-distribˡ-+ k b d) })

quarterLinear : Linear
quarterLinear = linear mulI refl
  (λ { (mkDiscreteWave a b) (mkDiscreteWave c d) →
      cong₂ mkDiscreteWave (*-distribˡ-+ (-[1+ 0 ]) b d) refl })

compose : Linear → Linear → Linear
compose f g = linear (λ x → run f (run g x))
  (trans (cong (run f) (preservesZero g)) (preservesZero f))
  (λ a b → trans (cong (run f) (preservesAdd g a b))
                (preservesAdd f (run g a) (run g b)))

swapMiddle : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
swapMiddle a b c d =
  trans (+-assoc a b (c + d))
  (trans (cong (a +_) (sym (+-assoc b c d)))
  (trans (cong (λ x → a + (x + d)) (+-comm b c))
  (trans (cong (a +_) (+-assoc c b d))
         (sym (+-assoc a c (b + d))))))

waveInterchange : ∀ a b c d →
  waveAdd (waveAdd a b) (waveAdd c d) ≡ waveAdd (waveAdd a c) (waveAdd b d)
waveInterchange (mkDiscreteWave a b) (mkDiscreteWave c d)
                (mkDiscreteWave e f) (mkDiscreteWave g h) =
  cong₂ mkDiscreteWave (swapMiddle a c e g) (swapMiddle b d f h)

addLinear : Linear → Linear → Linear
addLinear f g = linear (λ x → waveAdd (run f x) (run g x))
  (trans (cong₂ waveAdd (preservesZero f) (preservesZero g)) refl)
  (λ a b →
    trans (cong₂ waveAdd (preservesAdd f a b) (preservesAdd g a b))
          (waveInterchange (run f a) (run f b) (run g a) (run g b)))

-- Actual Gaussian-integer complex multiplication, written using original
-- scalar and quarter-turn operations. Linear in the propagated amplitude.
complexLinear : ℤ → ℤ → Linear
complexLinear re im =
  addLinear (scalarLinear re) (compose (scalarLinear im) quarterLinear)

-- Incoming edges each carry a linear transfer and a finite family of
-- histories arriving at their source. The compiled form acts on their
-- aggregate once; the expanded form acts on every history.
record Incoming : Set where
  constructor incoming
  field
    transfer : Linear
    histories : List DiscreteWave
open Incoming

expanded : List Incoming → List DiscreteWave
expanded [] = []
expanded (incoming f xs ∷ es) = map (run f) xs ++ expanded es

compiled : List Incoming → DiscreteWave
compiled [] = zeroWave
compiled (incoming f xs ∷ es) = waveAdd (run f (sumWave xs)) (compiled es)

-- The actual local dynamic-programming weld: merging a finite family at a
-- complete future-equivalent state before the next linear edge is exact.
-- Applying this at every node proves the layered recurrence by induction.
compiledEqualsExpanded : ∀ es → compiled es ≡ sumWave (expanded es)
compiledEqualsExpanded [] = refl
compiledEqualsExpanded (incoming f xs ∷ es) =
  trans (cong₂ waveAdd (linearSum f xs) (compiledEqualsExpanded es))
        (sym (sumAppend (map (run f) xs) (expanded es)))

power : DiscreteWave → ℤ
power (mkDiscreteWave a b) = a * a + b * b

positive negative : DiscreteWave
positive = mkDiscreteWave (+ 1) (+ 0)
negative = mkDiscreteWave (-[1+ 0 ]) (+ 0)

samePower : power positive ≡ power negative
samePower = refl

oppositeCancellation : waveAdd positive negative ≡ zeroWave
oppositeCancellation = refl

-- Identical intensity alone fails to predict interference with a fixed
-- reference. Distinct coherence modes must not be merged by amplitude.
referenceSeparates :
  power (waveAdd positive positive) ≡ power (waveAdd positive negative) →
  ⊥
referenceSeparates ()

-- Signed defect in additive form. newInput = oldInput + dx and
-- newOperator = oldOperator + dA. No cancellation assumption on dx or dA.
-- The native fixed-topology update computes the equivalent per-edge
-- difference of products and accumulates only affected destinations.
operatorDefect : ∀ (old dA : Linear) x dx →
  run (addLinear old dA) (waveAdd x dx) ≡
  waveAdd (run old x)
    (waveAdd (run dA x) (run (addLinear old dA) dx))
operatorDefect old dA x dx =
  trans (preservesAdd (addLinear old dA) x dx)
        (waveAssoc (run old x) (run dA x) (run (addLinear old dA) dx))

unchangedEdge : ∀ (f : Linear) x →
  run f (waveAdd x zeroWave) ≡ run f x
unchangedEdge f x = cong (run f) (waveRightZero x)

-- Reopening after cancellation requires retained operators: the zero
-- aggregate by itself has no record of the two contributing histories.
cancelledWorld : waveAdd positive negative ≡ zeroWave
cancelledWorld = oppositeCancellation

reopenedWorld : power (waveAdd positive positive) ≡ (+ 4)
reopenedWorld = refl


-- Polynomial seam of the physical regional diffraction chart, before
-- square roots, division and analytic phase remainder bounds.
-- Same Rayleigh-Sommerfeld/Fresnel convention as the optics producer.
module RegionalPhase where
  open import Data.Rational.Base using (ℚ; _-_)
    renaming (_+_ to _+q_; _*_ to _*q_)
  open import Data.Rational.Tactic.RingSolver using (solve-∀)

  -- With r²=z²+s, clearing positive denominators in
  -- z+s/(2z)-r = s²/(2z(r+z)²) gives exactly this identity.
  phaseRemainderNumerator : ∀ (r z : ℚ) →
    ((r *q r +q z *q z) - (z *q r +q z *q r)) *q
      ((r +q z) *q (r +q z))
    ≡ (r *q r - z *q z) *q (r *q r - z *q z)
  phaseRemainderNumerator r z = solve-∀

  -- The first component of k cross (k cross e). The remaining two are
  -- cyclic permutations. With k dot k = 1 and k dot e = 0 this is -e.
  -- Exact rational polynomial identity; the native complex/evanescent
  -- evaluation and analytic/machine error remain separate obligations.
  doubleCrossX : ∀ (kx ky kz ex ey ez : ℚ) →
    (ky *q (kx *q ey - ky *q ex) -
     kz *q (kz *q ex - kx *q ez))
    ≡ kx *q (kx *q ex +q ky *q ey +q kz *q ez) -
      (kx *q kx +q ky *q ky +q kz *q kz) *q ex
  doubleCrossX kx ky kz ex ey ez = solve-∀


-- Arbitrary-degree affine moment translation, on rational coefficients.
-- This is the finite Horner/binomial recurrence implemented by the native
-- radix source; see RecursiveRadixHypervoxel for the address owner and
-- BishopExponentialBinomialCoefficientExact for the existing binomial
-- coefficient route. No claim of a machine-real rounding theorem.
module MomentTranslation where
  open import Agda.Builtin.Nat using (Nat; zero; suc)
  open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ)
    renaming (_+_ to _+q_; _*_ to _*q_)
  open import Data.Rational.Tactic.RingSolver using (solve-∀)

  eval : List ℚ → ℚ → ℚ
  eval [] x = 0ℚ
  eval (c ∷ cs) x = c +q x *q eval cs x

  scaleCoeffs : ℚ → List ℚ → List ℚ
  scaleCoeffs a [] = []
  scaleCoeffs a (c ∷ cs) = a *q c ∷ scaleCoeffs a cs

  addCoeffs : List ℚ → List ℚ → List ℚ
  addCoeffs [] ys = ys
  addCoeffs (c ∷ cs) [] = c ∷ cs
  addCoeffs (c ∷ cs) (d ∷ ds) = (c +q d) ∷ addCoeffs cs ds

  addZeroLeft : ∀ (v : ℚ) → v ≡ 0ℚ +q v
  addZeroLeft v = solve-∀

  addZeroRight : ∀ (v : ℚ) → v ≡ v +q 0ℚ
  addZeroRight v = solve-∀

  scaleZero : ∀ (a : ℚ) → 0ℚ ≡ a *q 0ℚ
  scaleZero a = solve-∀

  scaleStep : ∀ (a c x v : ℚ) →
    a *q c +q x *q (a *q v) ≡ a *q (c +q x *q v)
  scaleStep a c x v = solve-∀

  addStep : ∀ (c d x u v : ℚ) →
    (c +q d) +q x *q (u +q v) ≡ (c +q x *q u) +q (d +q x *q v)
  addStep c d x u v = solve-∀

  evalScale : ∀ a cs x → eval (scaleCoeffs a cs) x ≡ a *q eval cs x
  evalScale a [] x = scaleZero a
  evalScale a (c ∷ cs) x rewrite evalScale a cs x =
    scaleStep a c x (eval cs x)

  evalAdd : ∀ cs ds x → eval (addCoeffs cs ds) x ≡ eval cs x +q eval ds x
  evalAdd [] ds x = addZeroLeft (eval ds x)
  evalAdd (c ∷ cs) [] x = addZeroRight (eval (c ∷ cs) x)
  evalAdd (c ∷ cs) (d ∷ ds) x rewrite evalAdd cs ds x =
    addStep c d x (eval cs x) (eval ds x)

  affineTimes : ℚ → ℚ → List ℚ → List ℚ
  affineTimes a b cs = addCoeffs (scaleCoeffs a cs) (0ℚ ∷ scaleCoeffs b cs)

  affineStep : ∀ (a b x v : ℚ) →
    a *q v +q (0ℚ +q x *q (b *q v)) ≡ (a +q b *q x) *q v
  affineStep a b x v = solve-∀

  evalAffine : ∀ a b cs x →
    eval (affineTimes a b cs) x ≡ (a +q b *q x) *q eval cs x
  evalAffine a b cs x
    rewrite evalAdd (scaleCoeffs a cs) (0ℚ ∷ scaleCoeffs b cs) x
          | evalScale a cs x | evalScale b cs x =
    affineStep a b x (eval cs x)

  coeffs : ℚ → ℚ → Nat → List ℚ
  coeffs a b zero = 1ℚ ∷ []
  coeffs a b (suc n) = affineTimes a b (coeffs a b n)

  powerQ : ℚ → Nat → ℚ
  powerQ x zero = 1ℚ
  powerQ x (suc n) = x *q powerQ x n

  evalOne : ∀ (x : ℚ) → 1ℚ +q x *q 0ℚ ≡ 1ℚ
  evalOne x = solve-∀

  coeffsExact : ∀ a b n x → eval (coeffs a b n) x ≡ powerQ (a +q b *q x) n
  coeffsExact a b zero x = evalOne x
  coeffsExact a b (suc n) x =
    trans (evalAffine a b (coeffs a b n) x)
      (cong ((a +q b *q x) *q_) (coeffsExact a b n x))

-- An arbitrary retained linear coordinate accepts a source defect locally.
-- This specializes the earlier linear operator defect to a fixed transfer.
momentSourceEdit : ∀ (f : Linear) x dx →
  run f (waveAdd x dx) ≡ waveAdd (run f x) (run f dx)
momentSourceEdit f x dx = preservesAdd f x dx


-- Directional phase extraction, same scalar RS target as RegionalPhase.
-- R is centre distance, p the signed longitudinal displacement, s the
-- squared displacement. With r² = R² + 2Rp + s, the distance defect
-- times (r+R+p) is exactly s-p². Positivity and the analytic phase
-- remainder bound use the physical geometry, not this polynomial alone.
module DirectionalPhase where
  open import Data.Rational.Base using (ℚ; _-_)
    renaming (_+_ to _+q_; _*_ to _*q_)
  open import Data.Rational.Tactic.RingSolver using (solve-∀)

  directionalNumerator : ∀ (r R p : ℚ) →
    (r - (R +q p)) *q (r +q R +q p) ≡
    ((r *q r - R *q R) - (R *q p +q R *q p)) - p *q p
  directionalNumerator r R p = solve-∀

  -- Split the directional plane phase before evaluating the exponential.
  -- The physical character law exp(i(a+b))=exp(ia)exp(ib) is separate.
  directionalSeparation : ∀ (kx ky sx sy rx ry : ℚ) →
    kx *q (rx - sx) +q ky *q (ry - sy) ≡
      (kx *q rx +q ky *q ry) - (kx *q sx +q ky *q sy)
  directionalSeparation kx ky sx sy rx ry = solve-∀

  -- Local Fourier character at a radix child: same affine coordinate
  -- law as MomentTranslation, now before applying the phase character.
  childPhase : ∀ (fx fy ax ay b x y : ℚ) →
    fx *q (ax +q b *q x) +q fy *q (ay +q b *q y) ≡
      (fx *q ax +q fy *q ay) +q (fx *q b *q x +q fy *q b *q y)
  childPhase fx fy ax ay b x y = solve-∀

  -- Polynomial numerators of amplitude change bounds for RS.
  amplitudeTwo : ∀ (one a : ℚ) →
    one *q one - (one - a) *q (one - a) ≡
      a *q (one +q one - a)
  amplitudeTwo one a = solve-∀

  amplitudeThree : ∀ (one a : ℚ) →
    one *q one *q one - (one - a) *q (one - a) *q (one - a) ≡
      a *q ((one *q one +q one *q one +q one *q one) -
            (one *q a +q one *q a +q one *q a) +q a *q a)
  amplitudeThree one a = solve-∀


-- Quadratic correction of the SAME directional kernel. The six source
-- coordinates (1,x,y,x²,xy,y²) are acquired with the existing character
-- and affine-moment grammar. Ring identities here are exact; analytic
-- remainder, transcendental evaluation and machine rounding are separate.
module DirectionalQuadratic where
  open import Data.Rational.Base using (ℚ; _-_)
    renaming (_+_ to _+q_; _*_ to _*q_)
  open import Data.Rational.Tactic.RingSolver using (solve-∀)

  -- Difference between exact distance residual numerator and the
  -- quadratic approximation, with the positive denominator cleared.
  residualNumerator : ∀ (e h D two : ℚ) →
    (two *q e - h) *q D ≡
      (two *q (e *q D - h)) +q h *q (two - D)
  residualNumerator e h D two = solve-∀

  -- A quadratic in displacement separates into source and receiver
  -- quadratics plus two cross terms. Here s/r are already normalized.
  transverseSeparation : ∀ (sx sy rx ry ux uy : ℚ) →
    (((rx - sx) *q (rx - sx) +q (ry - sy) *q (ry - sy)) -
      ((ux *q (rx - sx) +q uy *q (ry - sy)) *q
       (ux *q (rx - sx) +q uy *q (ry - sy)))) ≡
    (((rx *q rx +q ry *q ry) -
        ((ux *q rx +q uy *q ry) *q (ux *q rx +q uy *q ry))) -
      ((sx *q rx +q sy *q ry - (ux *q sx +q uy *q sy) *q (ux *q rx +q uy *q ry)) +q
       (sx *q rx +q sy *q ry - (ux *q sx +q uy *q sy) *q (ux *q rx +q uy *q ry)))) +q
      ((sx *q sx +q sy *q sy) -
        ((ux *q sx +q uy *q sy) *q (ux *q sx +q uy *q sy)))
  transverseSeparation sx sy rx ry ux uy = solve-∀

  -- Degree-two specialization of existing affine moment translation.
  affineSquare : ∀ (a b x : ℚ) →
    (a +q b *q x) *q (a +q b *q x) ≡
    (a *q a +q (a *q b +q a *q b) *q x) +q b *q b *q x *q x
  affineSquare a b x = solve-∀

  affineMixed : ∀ (a b c x y : ℚ) →
    (a +q c *q x) *q (b +q c *q y) ≡
    ((a *q b +q b *q c *q x) +q a *q c *q y) +q c *q c *q x *q y
  affineMixed a b c x y = solve-∀


-- Spectral material response and optical-delay consumer of the existing
-- coherent and regional owners. Sources: DashiRTXTransportRepresentationSourcesExact
-- (GMS, NeRFactor, NPRT, neural appearance, richer materials, NCV).
-- This is the exact finite algebra under a declared bin measure, not
-- training, continuum colourimetry or a proof of the external papers.
module SpectralResponse where
  open import Data.Rational.Base using (ℚ; 0ℚ; _-_)
    renaming (_+_ to _+q_; _*_ to _*q_)
  open import Data.Rational.Tactic.RingSolver using (solve-∀)

  record BinContribution : Set where
    constructor bin
    field
      weight prediction residual : ℚ
  open BinContribution

  physical predicted defect : List BinContribution → ℚ
  physical [] = 0ℚ
  physical (bin w p d ∷ xs) = w *q (p +q d) +q physical xs
  predicted [] = 0ℚ
  predicted (bin w p d ∷ xs) = w *q p +q predicted xs
  defect [] = 0ℚ
  defect (bin w p d ∷ xs) = w *q d +q defect xs

  zeroSplit : 0ℚ ≡ 0ℚ +q 0ℚ
  zeroSplit = solve-∀

  splitStep : ∀ (w p d a b : ℚ) →
    w *q (p +q d) +q (a +q b) ≡
    (w *q p +q a) +q (w *q d +q b)
  splitStep w p d a b = solve-∀

  -- Finite control variate: same source/detector measure, signed residual.
  -- Weights can include illumination, quadrature and detector sensitivity.
  -- No neural confidence or held-out error is substituted for the residual.
  spectralControlExact : ∀ xs → physical xs ≡ predicted xs +q defect xs
  spectralControlExact [] = zeroSplit
  spectralControlExact (bin w p d ∷ xs)
    rewrite spectralControlExact xs = splitStep w p d (predicted xs) (defect xs)

  -- One diagonal plus one separable excitation/emission operator term.
  -- Summing the inner excitation coordinate is independent of output bin.
  rankOneTwoInputs : ∀ (a b u v x y : ℚ) →
    a *q u *q x +q a *q v *q y +q b ≡
    a *q (u *q x +q v *q y) +q b
  rankOneTwoInputs a b u v x y = solve-∀

  -- Two-layer signed reopening; includes the mixed edit term.
  composedDefect : ∀ (a b da db x : ℚ) →
    (b +q db) *q (a +q da) *q x ≡
    b *q a *q x +q (db *q a *q x +q (b +q db) *q da *q x)
  composedDefect a b da db x = solve-∀

  -- Same wavelength coherent contributions must be added before power.
  interferenceCross : ∀ (a b c d : ℚ) →
    (a +q c) *q (a +q c) +q (b +q d) *q (b +q d) ≡
    ((a *q a +q b *q b) +q (c *q c +q d *q d)) +q
      ((a *q c +q b *q d) +q (a *q c +q b *q d))
  interferenceCross a b c d = solve-∀

  -- Optical path pair phase at uniform wavenumber k=k0+j*dk:
  -- k*(Lp-Lq)=k0*(Lp-Lq)+j*dk*(Lp-Lq).
  delayPhase : ∀ (k0 j dk p q : ℚ) →
    (k0 +q j *q dk) *q (p - q) ≡
    k0 *q (p - q) +q j *q dk *q (p - q)
  delayPhase k0 j dk p q = solve-∀

  -- Radix decimation of a delay index n=3*m+r; the physical
  -- character multiplication law is supplied by the Fourier owner.
  radixDelayPhase : ∀ (k three m r : ℚ) →
    k *q (three *q m +q r) ≡ (three *q k) *q m +q k *q r
  radixDelayPhase k three m r = solve-∀

  -- Bluestein's classical chirp identity, not an implementation of FFT.
  chirpNumerator : ∀ (x y : ℚ) →
    x *q y +q x *q y ≡ (x *q x +q y *q y) - (x - y) *q (x - y)
  chirpNumerator x y = solve-∀

-- Exact collision at an early one-channel detector. A subsequent material
-- distinguishes spectra that the detector alone merged. This finite
-- witness extends referenceSeparates (coherence); no CIE calibration.
module EarlySpectralProjection where
  detector : ℤ → ℤ → ℤ
  detector a b = a + b

  sameBeforeMaterial : detector (+ 1) (+ 0) ≡ detector (+ 0) (+ 1)
  sameBeforeMaterial = refl

  redFilter : ℤ → ℤ → ℤ
  redFilter a b = a

  differentAfterMaterial :
    redFilter (+ 1) (+ 0) ≡ redFilter (+ 0) (+ 1) → ⊥
  differentAfterMaterial ()


-- Paper-specific finite consumers. These state the algebra at the
-- inference/renderer interface, not correctness of a trained network.
module LearnedMaterialConsumers where
  open import Data.Rational.Base using (ℚ; _-_)
    renaming (_+_ to _+q_; _*_ to _*q_)
  open import Data.Rational.Tactic.RingSolver using (solve-∀)

  -- GMS: fixed GP posterior weights (solved by the training owner).
  -- This is one posterior-mean contribution plus its prior; covariance
  -- validity, matrix solve and nonlinear GPLVM/preview training remain
  -- outside this finite linear inference identity.
  gpMeanUpdate : ∀ (prior w y dy : ℚ) →
    prior +q w *q (y +q dy) ≡ (prior +q w *q y) +q w *q dy
  gpMeanUpdate prior w y dy = solve-∀

  -- NeRFactor and physical PRT: fixed geometry/material/visibility
  -- quadrature entry. Separate light queries distribute through it.
  factorizedRelight : ∀ (cosine visibility brdf l dl : ℚ) →
    (cosine *q visibility *q brdf) *q (l +q dl) ≡
    (cosine *q visibility *q brdf) *q l +q
    (cosine *q visibility *q brdf) *q dl
  factorizedRelight cosine visibility brdf l dl = solve-∀

  -- NPRT: the learned shader is not automatically linear in illumination.
  -- A decoder may have nonlinear activations; physical linearity must
  -- be built into the factorization or separately established.
  nonlinearLight : ℤ → ℤ
  nonlinearLight x = x * x

  nonLinearLightCounterexample :
    nonlinearLight ((+ 1) + (+ 1)) ≡
    nonlinearLight (+ 1) + nonlinearLight (+ 1) → ⊥
  nonLinearLightCounterexample ()

  -- Neural appearance / shared material latent: interpolation in a
  -- nonlinear decoder does not commute with physical interpolation.
  -- For D(z)=z², endpoints x,y, midpoint error after clearing denominator
  -- 4 is (x-y)². The material LOD must bound this defect.
  decoderMipDefect : ∀ (x y : ℚ) →
    ((x *q x +q x *q x) +q (y *q y +q y *q y)) -
      ((x +q y) *q (x +q y)) ≡ (x - y) *q (x - y)
  decoderMipDefect x y = solve-∀

  -- Yu et al.'s six learned latent coordinates may parameterize an
  -- emission/excitation basis or a nonlinear generator. No identification
  -- with the six spatial monomials is required. Once the decoder emits
  -- a physical response and a signed defect, the exact finite detector
  -- integral is the same SpectralResponse.spectralControlExact theorem.


-- Keep the quadratic phase exponential rather than its first-order
-- expansion. DirectionalQuadratic.transverseSeparation provides the
-- source/receiver split. This child law transports the chirp to an affine
-- radix placement. For x=a+b*v: Q'=b²Q, f'=b(f+2Qa).
-- The placement-dependent frequency is essential: caching only by grammar
-- node and depth is not valid for different chirp child frequencies.
module ChirpRadix where
  open import Data.Rational.Base using (ℚ)
    renaming (_+_ to _+q_; _*_ to _*q_)
  open import Data.Rational.Tactic.RingSolver using (solve-∀)

  childChirp : ∀ (f g A B C a b t x y : ℚ) →
    (f *q (a +q t *q x) +q g *q (b +q t *q y)) +q
      ((A *q (a +q t *q x) *q (a +q t *q x) +q
        B *q (a +q t *q x) *q (b +q t *q y)) +q
        C *q (b +q t *q y) *q (b +q t *q y)) ≡
    (((f *q a +q g *q b) +q
        ((A *q a *q a +q B *q a *q b) +q C *q b *q b)) +q
      (t *q (f +q A *q a +q A *q a +q B *q b) *q x +q
       t *q (g +q B *q a +q C *q b +q C *q b) *q y)) +q
      t *q t *q ((A *q x *q x +q B *q x *q y) +q C *q y *q y)
  childChirp f g A B C a b t x y = solve-∀


-- Exact finite observer pullback through the original material chain.
-- A detector row is a linear functional of integrated energy bins.
-- Matrix entries may be signed algebraically; passivity is an independent
-- physical admission gate. No gamut transfer or quantization in this proof.
module SpectralObserver where
  open import Agda.Builtin.Nat using (Nat; zero; suc)
  open import Data.Rational.Base using (ℚ; 0ℚ; _-_)
    renaming (_+_ to _+q_; _*_ to _*q_)
  open import Data.Rational.Tactic.RingSolver using (solve-∀)
  import Data.Vec.Base as V

  Matrix : Nat → Nat → Set
  Matrix m n = V.Vec (V.Vec ℚ n) m

  zeros : (n : Nat) → V.Vec ℚ n
  zeros zero = V.[]
  zeros (suc n) = 0ℚ V.∷ zeros n

  plusV : ∀ {n} → V.Vec ℚ n → V.Vec ℚ n → V.Vec ℚ n
  plusV V.[] V.[] = V.[]
  plusV (a V.∷ as) (b V.∷ bs) = (a +q b) V.∷ plusV as bs

  scaleV : ∀ {n} → ℚ → V.Vec ℚ n → V.Vec ℚ n
  scaleV a V.[] = V.[]
  scaleV a (x V.∷ xs) = (a *q x) V.∷ scaleV a xs

  dot : ∀ {n} → V.Vec ℚ n → V.Vec ℚ n → ℚ
  dot V.[] V.[] = 0ℚ
  dot (a V.∷ as) (b V.∷ bs) = a *q b +q dot as bs

  zeroStep : ∀ (x : ℚ) → 0ℚ *q x +q 0ℚ ≡ 0ℚ
  zeroStep x = solve-∀

  zeroDot : ∀ {n} (x : V.Vec ℚ n) → dot (zeros n) x ≡ 0ℚ
  zeroDot V.[] = refl
  zeroDot (x V.∷ xs) rewrite zeroDot xs = zeroStep x

  addBase : 0ℚ ≡ 0ℚ +q 0ℚ
  addBase = solve-∀

  addStep : ∀ (a b x u v : ℚ) →
    (a +q b) *q x +q (u +q v) ≡ (a *q x +q u) +q (b *q x +q v)
  addStep a b x u v = solve-∀

  dotAdd : ∀ {n} (a b x : V.Vec ℚ n) →
    dot (plusV a b) x ≡ dot a x +q dot b x
  dotAdd V.[] V.[] V.[] = addBase
  dotAdd (a V.∷ as) (b V.∷ bs) (x V.∷ xs)
    rewrite dotAdd as bs xs = addStep a b x (dot as xs) (dot bs xs)

  scaleBase : ∀ (a : ℚ) → 0ℚ ≡ a *q 0ℚ
  scaleBase a = solve-∀

  scaleStep : ∀ (a b x u : ℚ) →
    (a *q b) *q x +q a *q u ≡ a *q (b *q x +q u)
  scaleStep a b x u = solve-∀

  dotScale : ∀ {n} (a : ℚ) (b x : V.Vec ℚ n) →
    dot (scaleV a b) x ≡ a *q dot b x
  dotScale a V.[] V.[] = scaleBase a
  dotScale a (b V.∷ bs) (x V.∷ xs)
    rewrite dotScale a bs xs = scaleStep a b x (dot bs xs)

  apply : ∀ {m n} → Matrix m n → V.Vec ℚ n → V.Vec ℚ m
  apply V.[] x = V.[]
  apply (row V.∷ rows) x = dot row x V.∷ apply rows x

  pull : ∀ {m n} → Matrix m n → V.Vec ℚ m → V.Vec ℚ n
  pull {n = n} V.[] V.[] = zeros n
  pull (row V.∷ rows) (w V.∷ ws) =
    plusV (scaleV w row) (pull rows ws)

  -- Arbitrary rectangular finite matrix, not just a scalar example.
  pullAdjoint : ∀ {m n} (M : Matrix m n) (w : V.Vec ℚ m) (x : V.Vec ℚ n) →
    dot (pull M w) x ≡ dot w (apply M x)
  pullAdjoint V.[] V.[] x = zeroDot x
  pullAdjoint (row V.∷ rows) (w V.∷ ws) x
    rewrite dotAdd (scaleV w row) (pull rows ws) x
          | dotScale w row x | pullAdjoint rows ws x = refl

  forwardChain : ∀ {n} → List (Matrix n n) → V.Vec ℚ n → V.Vec ℚ n
  forwardChain [] x = x
  forwardChain (M ∷ ms) x = forwardChain ms (apply M x)

  pullChain : ∀ {n} → List (Matrix n n) → V.Vec ℚ n → V.Vec ℚ n
  pullChain [] w = w
  pullChain (M ∷ ms) w = pull M (pullChain ms w)

  chainAdjoint : ∀ {n} (ms : List (Matrix n n)) (w x : V.Vec ℚ n) →
    dot (pullChain ms w) x ≡ dot w (forwardChain ms x)
  chainAdjoint [] w x = refl
  chainAdjoint (M ∷ ms) w x =
    trans (pullAdjoint M (pullChain ms w) x) (chainAdjoint ms w (apply M x))

  -- Gaussian Material Synthesis: solved finite GP weights, with the
  -- original normal equation exposed. Covariance construction, positive
  -- definiteness, optimization of hyperparameters and GPLVM/CNN training
  -- are not discharged by the existence of this witness.
  record SolvedPosterior (n : Nat) : Set where
    field
      covarianceWithNoise : Matrix n n
      centeredObservations weights : V.Vec ℚ n
      solved : apply covarianceWithNoise weights ≡ centeredObservations

  posteriorMean : ∀ {n} → ℚ → SolvedPosterior n → V.Vec ℚ n → ℚ
  posteriorMean prior p kernelRow = prior +q dot kernelRow (SolvedPosterior.weights p)

  -- Physically convex material response coordinates commute with the
  -- terminal linear observer. Positivity and weights summing to one are
  -- checked by the finite native mixture, not claimed for arbitrary codes.
  mixtureObservation : ∀ {n} (a b : ℚ) (r s x : V.Vec ℚ n) →
    dot (plusV (scaleV a r) (scaleV b s)) x ≡
      a *q dot r x +q b *q dot s x
  mixtureObservation a b r s x
    rewrite dotAdd (scaleV a r) (scaleV b s) x
          | dotScale a r x | dotScale b s x = refl

  -- Exact loss comparison for the fitted passive two-anchor coordinate.
  -- D is sum d_i², C is sum d_i*(y_i-a_i), W is the weight denominator.
  -- Complete the square after multiplying by D; D>0 and nearest-grid
  -- selection are separate ordered arithmetic obligations.
  gridLossSquare : ∀ (D C W t : ℚ) →
    D *q ((D *q t *q t) - ((C *q W +q C *q W) *q t)) +q
      C *q W *q C *q W ≡ (D *q t - C *q W) *q (D *q t - C *q W)
  gridLossSquare D C W t = solve-∀

  -- Neural Control Variates: same-measure finite importance correction.
  -- Each sampled correction satisfies probability * value = residual.
  -- Zero-probability support with nonzero residual cannot satisfy it.
  record CorrectedAtom : Set where
    constructor corrected
    field
      probability value residual : ℚ
      supportLaw : probability *q value ≡ residual
  open CorrectedAtom

  expectedCorrection : List CorrectedAtom → ℚ
  expectedCorrection [] = 0ℚ
  expectedCorrection (a ∷ as) = probability a *q value a +q expectedCorrection as

  residualSum : List CorrectedAtom → ℚ
  residualSum [] = 0ℚ
  residualSum (a ∷ as) = residual a +q residualSum as

  expectationExact : ∀ as → expectedCorrection as ≡ residualSum as
  expectationExact [] = refl
  expectationExact (a ∷ as)
    rewrite supportLaw a | expectationExact as = refl

-- The existing exact coherent graph compiler also preserves the detector
-- power, by applying the detector after the exact same amplitude sum.
compiledPowerEqualsExpanded : ∀ es →
  power (compiled es) ≡ power (sumWave (expanded es))
compiledPowerEqualsExpanded es = cong power (compiledEqualsExpanded es)


-- Numerical source weld for the Q40 optical carrier. The actual original
-- Bishop Machin real is retained; use its existing all-stage remainder
-- theorem, not a replacement pi or a floating-point constant.
module BoundedPhaseSource where
  import Real as B
  import RealProperties as BP
  import Data.Rational.Unnormalised as Q
  import Data.Rational.Unnormalised.Properties as QP
  import Data.Nat.Properties as NP
  open import Data.Nat.Base using (_<_)
  open import Relation.Nullary.Decidable.Core using (toWitness)
  import DASHI.Foundations.BishopMachinArctanConstructionExact as M
  import DASHI.Analysis.BishopMachinRationalStageEmbeddingExact as Stage
  import DASHI.Analysis.BishopMachinCrossEnvelopeBishopOrderExact as Rate

  -- The native endpoints are 3454217652357 and 3454217652358 over 2^40.
  -- Their midpoint/half-width form avoids a separate order conversion.
  midpoint radius stage16 tail16 offset16 : Q.ℚᵘ
  midpoint = Q._/_ (+ 6908435304715) 2199023255552
  radius = Q._/_ (+ 1) 2199023255552
  stage16 = Stage.qMachinStage 16
  tail16 = Rate.sourceGeometricRationalEnvelope 16
  offset16 = stage16 Q.- midpoint

  offsetNonnegative : Q._≤_ Q.0ℚᵘ offset16
  offsetNonnegative = toWitness {a? = QP._≤?_ Q.0ℚᵘ offset16} _

  finiteSlack : Q._≤_ (tail16 Q.+ offset16) radius
  finiteSlack = toWitness {a? = QP._≤?_ (tail16 Q.+ offset16) radius} _

  offsetAbs :
    B._≃_
      (B.∣_∣ (B._-_ (B._⋆ stage16) (B._⋆ midpoint)))
      (B._⋆ offset16)
  offsetAbs =
    BP.≃-trans
      (BP.∣-∣-cong (BP.≃-symm (BP.⋆-distrib-to-p⋆-q⋆ stage16 midpoint)))
      (BP.nonNegx⇒∣x∣≃x
        (BP.0≤x⇒nonNegx
          (BP.p≤q⇒p⋆≤q⋆ Q.0ℚᵘ offset16 offsetNonnegative)))

  -- Actual Bishop real belongs to the native Q40 closed ball.
  -- Identification of this real with the conventional trig period uses
  -- the original Machin semantics owner; no new real/limit is supplied.
  machinQ40Window :
    B._≤_
      (B.∣_∣ (B._-_ M.bishopMachinPi (B._⋆ midpoint)))
      (B._⋆ radius)
  machinQ40Window =
    let
      p = M.bishopMachinPi
      a = B._⋆ stage16
      m = B._⋆ midpoint
      split : B._≃_ (B._-_ p m) (B._+_ (B._-_ p a) (B._-_ a m))
      split =
        let open BP.ℝ-Solver
        in solve 3 (λ x y z → (x ⊖ z) ⊜ ((x ⊖ y) ⊕ (y ⊖ z)))
             BP.≃-refl p a m
      first = Rate.machinActualCrossDenominatorFourOver25 16
      second = BP.≤-reflexive offsetAbs
      sumBound = BP.+-mono-≤ first second
      embeddedSum = BP.≃-symm (BP.⋆-distrib-+ tail16 offset16)
    in
    BP.≤-respˡ-≃ (BP.≃-symm (BP.∣-∣-cong split))
      (BP.≤-trans
        (BP.∣x+y∣≤∣x∣+∣y∣ (B._-_ p a) (B._-_ a m))
        (BP.≤-trans (BP.≤-respʳ-≃ embeddedSum sumBound)
          (BP.p≤q⇒p⋆≤q⋆ (tail16 Q.+ offset16) radius finiteSlack)))

  -- For |theta| <= 2, the degree-21 real sine/cosine Taylor remainder
  -- numerator after Q40 scaling is 2^(22+40), less than 22!.
  -- This is the concrete integer comparison; the analytic remainder
  -- theorem and executable interval traversal are separate obligations.
  taylorOneGrid : 4611686018427387904 < 1124000727777607680000
  taylorOneGrid = toWitness {a? = NP._<?_ 4611686018427387904 1124000727777607680000} _

module CenteredSelectedCharacter where
  open import Data.Rational.Base using (ℚ; _-_)
    renaming (_+_ to _+q_; _*_ to _*q_)
  open import Data.Rational.Tactic.RingSolver using (solve-∀)

  -- The centered texel coordinate is (2j+1-n)/n. Multiplying
  -- by m/2 turns gives the ordinary cyclic character m*j/n plus
  -- one shared phase m*(1-n)/(2n). Clear the common denominator.
  centeredPhaseNumerator : ∀ (m j n one two : ℚ) →
    m *q ((two *q j +q one) - n) ≡
      (two *q m *q j) +q m *q (one - n)
  centeredPhaseNumerator m j n one two = solve-∀


-- Same affine restriction as the existing 369 source grammar.
-- Classical polynomial substitution; no optical model or numerical
-- rounding premise is discharged by these exact rational identities.
module SparseChirpRestriction where
  open import Data.Rational.Base using (ℚ)
    renaming (_+_ to _+q_; _*_ to _*q_)
  open import Data.Rational.Tactic.RingSolver using (solve-∀)

  phase : ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → ℚ
  phase f g a b c x y =
    f *q x +q g *q y +q a *q x *q x +q b *q x *q y +q c *q y *q y

  -- Arbitrary affine child scale s; s=1/3 yields curvature /9.
  affinePhase : ∀ (f g a b c p r s x y : ℚ) →
    phase f g a b c (p +q s *q x) (r +q s *q y) ≡
      phase f g a b c p r +q
      phase (s *q (f +q a *q p +q a *q p +q b *q r))
            (s *q (g +q b *q p +q c *q r +q c *q r))
            (s *q s *q a) (s *q s *q b) (s *q s *q c) x y
  affinePhase f g a b c p r s x y = solve-∀

  -- Weighted first coordinate moments use the same constant and
  -- linear child moments, without materializing their descendants.
  affineMomentTerm : ∀ (w p s x : ℚ) →
    w *q (p +q s *q x) ≡ p *q w +q s *q (w *q x)
  affineMomentTerm w p s x = solve-∀


-- Signed complex rectangle endpoints use additive group replacement.
-- This is the signed counterpart of RTXRegionalTransferExact.replaceExact,
-- not interval subtraction and not a claim of rounded multiplication
-- reassociation. Native checked integer range remains separate.
module RetainedSignedEndpoints where
  open import Data.Integer.Base using (-_)
  open import Data.Integer.Properties using (+-inverseʳ)

  removeSigned : ∀ (rest old : ℤ) → (rest + old) + (- old) ≡ rest
  removeSigned rest old =
    trans (+-assoc rest old (- old))
      (trans (cong (rest +_) (+-inverseʳ old)) (+-identityʳ rest))

  replaceSigned : ∀ (rest old new : ℤ) →
    ((rest + old) + (- old)) + new ≡ rest + new
  replaceSigned rest old new = cong (_+ new) (removeSigned rest old)


-- Classical dielectric coefficient numerator identities. These consume
-- the existing coherent carrier; the physical Maxwell boundary condition,
-- strictly positive denominator and flux/basis normalization are separate.
module DielectricFluxIdentities where
  open import Data.Rational.Base using (ℚ; _-_)
    renaming (_+_ to _+q_; _*_ to _*q_)
  open import Data.Rational.Tactic.RingSolver using (solve-∀)

  square : ℚ → ℚ
  square x = x *q x

  -- Propagating Fresnel R and flux T share denominator (a+b)^2.
  propagatingNumerators : ∀ (a b : ℚ) →
    square (a - b) +q (a *q b +q a *q b +q a *q b +q a *q b) ≡
      square (a +q b)
  propagatingNumerators a b = solve-∀

  -- TIR has unit power but nontrivial coherent phase. The real
  -- numerator is a²-b², imaginary numerator -2ab.
  totalInternalNumerators : ∀ (a b : ℚ) →
    square (square a - square b) +q square (a *q b +q a *q b) ≡
      square (square a +q square b)
  totalInternalNumerators a b = solve-∀


-- Exact polynomial seam of coherent Jones coordinate changes.
-- The sine/cosine normalization and physical frame matching are separate
-- from this rational identity; apply to real and imaginary components.
module JonesFrameExact where
  open import Data.Rational.Base using (ℚ; _-_)
    renaming (_+_ to _+q_; _*_ to _*q_)
  open import Data.Rational.Tactic.RingSolver using (solve-∀)

  rotationPower : ∀ (c s x y : ℚ) →
    (c *q x - s *q y) *q (c *q x - s *q y) +q
    (s *q x +q c *q y) *q (s *q x +q c *q y) ≡
    (c *q c +q s *q s) *q (x *q x +q y *q y)
  rotationPower c s x y = solve-∀

  inverseFirst : ∀ (c s x y : ℚ) →
    c *q (c *q x - s *q y) +q s *q (s *q x +q c *q y) ≡
      (c *q c +q s *q s) *q x
  inverseFirst c s x y = solve-∀

  inverseSecond : ∀ (c s x y : ℚ) →
    c *q (s *q x +q c *q y) - s *q (c *q x - s *q y) ≡
      (c *q c +q s *q s) *q y
  inverseSecond c s x y = solve-∀


-- Exact finite return-series recurrence on the original coherent
-- DiscreteWave and Linear owners. No new independent wave carrier.
-- The analytic infinite tail needs a norm and strict contraction;
-- this proof gives the literal finite algebraic residual.
module CoherentReturnExact where
  open import Agda.Builtin.Nat using (Nat; zero; suc)

  term : Linear → Nat → DiscreteWave → DiscreteWave
  term f zero b = b
  term f (suc n) b = run f (term f n b)

  partial : Linear → Nat → DiscreteWave → DiscreteWave
  partial f zero b = b
  partial f (suc n) b = waveAdd b (run f (partial f n b))

  nextReturn : ∀ f n b →
    waveAdd (partial f n b) (term f (suc n) b) ≡
      waveAdd b (run f (partial f n b))
  nextReturn f zero b = refl
  nextReturn f (suc n) b =
    trans (waveAssoc b (run f (partial f n b))
                         (run f (term f (suc n) b)))
      (trans (cong (waveAdd b)
                (sym (preservesAdd f (partial f n b) (term f (suc n) b))))
             (cong (λ x → waveAdd b (run f x)) (nextReturn f n b)))


-- Closed mirror corridor: every pair of opposite-wall reflections is a
-- translation by two widths in unfolded coordinates. The two parity
-- formulas below are the exact affine algebra, before Euclidean quotient,
-- aperture coverage and integer-machine correspondence.
module CompressedMirrorAffine where
  open import Data.Rational.Base using (ℚ; _-_)
    renaming (_+_ to _+q_; _*_ to _*q_)
  open import Data.Rational.Tactic.RingSolver using (solve-∀)

  reflect : ℚ → ℚ → ℚ
  reflect wall x = wall +q wall - x

  pairTranslation : ∀ (lo hi x : ℚ) →
    reflect hi (reflect lo x) ≡ x +q ((hi - lo) +q (hi - lo))
  pairTranslation lo hi x = solve-∀

  foldEven : ∀ (lo h n r : ℚ) →
    (lo +q (n *q (h +q h) +q r)) - n *q (h +q h) ≡ lo +q r
  foldEven lo h n r = solve-∀

  foldOdd : ∀ (lo h n r : ℚ) →
    reflect (lo +q h)
      ((lo +q (n *q (h +q h) +q r)) - n *q (h +q h)) ≡
      lo +q (h +q h - r)
  foldOdd lo h n r = solve-∀

-- Exact numerator identities of the direct two-component solver.
-- The rational scalar components establish the ring seam, not the
-- machine enclosure or complex determinant exclusion theorem.
module DirectReturnNumerators where
  open import Data.Rational.Base using (ℚ; _-_)
    renaming (_+_ to _+q_; _*_ to _*q_)
  open import Data.Rational.Tactic.RingSolver using (solve-∀)

  first : ∀ (a d m n x y : ℚ) →
    a *q (d *q x +q m *q y) - m *q (n *q x +q a *q y) ≡
      (a *q d - m *q n) *q x
  first a d m n x y = solve-∀

  second : ∀ (a d m n x y : ℚ) →
    d *q (n *q x +q a *q y) - n *q (d *q x +q m *q y) ≡
      (a *q d - m *q n) *q y
  second a d m n x y = solve-∀

  -- One coordinate of the new fixed-point residual after a source
  -- and operator edit. Old approximation residual is NOT dropped.
  editedResidual : ∀ (e de t dt x dx : ℚ) →
    ((e +q de) +q (t +q dt) *q (x +q dx)) - (x +q dx) ≡
      ((e +q t *q x) - x) +q (de +q dt *q x) +q
      ((t +q dt) *q dx - dx)
  editedResidual e de t dt x dx = solve-∀

-- Composition and repeated block transport reuse the original Linear
-- owner. The binary native schedule is a lowering of this exact
-- iteration, not an assertion of interval-associative rounding.
module RepeatedFibreExact where
  open import Agda.Builtin.Nat using (Nat; zero; suc) renaming (_+_ to _+n_)

  iterate : Linear → Nat → DiscreteWave → DiscreteWave
  iterate f zero x = x
  iterate f (suc n) x = run f (iterate f n x)

  concatenate : ∀ f m n x →
    iterate f (m +n n) x ≡ iterate f m (iterate f n x)
  concatenate f zero n x = refl
  concatenate f (suc m) n x = cong (run f) (concatenate f m n x)


-- Cleared-denominator positive Schur substitution. Eliminate a
-- component x satisfying p*x = b + a*y. The remaining row
-- y = c + d*x + e*y then has exactly the numerator below.
-- Pivot positivity and directed rounding are separate.
module PositiveSchurExact where
  open import Data.Rational.Base using (ℚ; _-_)
    renaming (_+_ to _+q_; _*_ to _*q_)
  open import Data.Rational.Tactic.RingSolver using (solve-∀)

  substituteNumerator : ∀ (p b a c d e x y : ℚ) →
    p *q (y - (c +q d *q x +q e *q y)) +q
      d *q (p *q x - (b +q a *q y)) ≡
    (p - (p *q e +q d *q a)) *q y -
      (p *q c +q d *q b)
  substituteNumerator p b a c d e x y = solve-∀


-- Cleared-denominator identities for principal deletion and bordering.
-- These are the scalar entry seams of the finite block algebra;
-- summation, inverse existence, interval dependence and machine
-- realization are separate. No determinant premise is hidden.
module RetainedSchurExact where
  open import Data.Rational.Base using (ℚ; _-_)
    renaming (_+_ to _+q_; _*_ to _*q_)
  open import Data.Rational.Tactic.RingSolver using (solve-∀)

  -- A*R_uu + B*R_pu = I, A*R_up + B*R_pp = 0:
  -- eliminate the common B term without reconstructing A.
  deletionNumerator : ∀ (a b r s p v : ℚ) →
    (a *q r +q b *q v) *q p -
      (a *q s +q b *q p) *q v ≡
      a *q (r *q p - s *q v)
  deletionNumerator a b r s p v = solve-∀

  -- Cancellation of the unchanged-block cross terms after bordering:
  -- x = c + u*z*v, y = z*v; x - u*y = c.
  retainedDiagonal : ∀ (c u z v : ℚ) →
    (c +q u *q z *q v) - u *q (z *q v) ≡ c
  retainedDiagonal c u z v = solve-∀

  -- The lower row of the bordered solve uses the effective Schur
  -- interaction rather than replaying the old eliminated states.
  effectiveRow : ∀ (d t u z v c : ℚ) →
    d *q (z *q v) - t *q (c +q u *q z *q v) ≡
      (d - t *q u) *q (z *q v) - t *q c
  effectiveRow d t u z v c = solve-∀

  -- Exact old-to-new physical defect identity. If x=e+t*x then
  -- new residual is delta-e + delta-t*x; signed, not absolute mass.
  physicalRevision : ∀ (e t x de dt dx : ℚ) →
    ((e +q de) +q (t +q dt) *q (x +q dx)) - (x +q dx) ≡
      (e +q t *q x - x) +q (de +q dt *q x) +q
      ((t +q dt) *q dx - dx)
  physicalRevision e t x de dt dx =
    DirectReturnNumerators.editedResidual e de t dt x dx


-- Algebra behind the finite-radius parallel-plane normalization.
-- The radial antiderivative is 1 - z²/(z²+r²); after multiplication
-- by the positive denominator this equals r². Differentiation,
-- polar integration, the infinite-radius limit and visibility
-- monotonicity remain analytic obligations.
module PlaneMassNumerator where
  open import Data.Rational.Base using (ℚ; _-_)
    renaming (_+_ to _+q_; _*_ to _*q_)
  open import Data.Rational.Tactic.RingSolver using (solve-∀)

  finiteDisc : ∀ (z r : ℚ) →
    (z *q z +q r *q r) - z *q z ≡ r *q r
  finiteDisc z r = solve-∀


-- Polynomial vector geometry of the native oriented rectangle and
-- ray frames. Normalization, strict side predicates, positive
-- distance, Snell branch and interval correspondence are separate.
-- Reuse the established Snell receipt owner rather than introduce a
-- new law of refraction. These are rational numerator identities.
module OrientedRayExact where
  open import Data.Rational.Base using (ℚ; _-_)
    renaming (_+_ to _+q_; _*_ to _*q_)
  open import Data.Rational.Tactic.RingSolver using (solve-∀)
  import DASHI.Physics.Optics.GeometricalOpticsRefractionLensPrismExact as Optics

  dot3 : ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → ℚ
  dot3 a b c x y z = a *q x +q b *q y +q c *q z

  reflectedNormal : ∀ (x y z a b c t : ℚ) →
    dot3 (x +q t *q a) (y +q t *q b) (z +q t *q c) a b c ≡
    dot3 x y z a b c +q t *q dot3 a b c a b c
  reflectedNormal x y z a b c t = solve-∀

  shiftedNorm : ∀ (x y z a b c t : ℚ) →
    dot3 (x +q t *q a) (y +q t *q b) (z +q t *q c)
         (x +q t *q a) (y +q t *q b) (z +q t *q c) ≡
    dot3 x y z x y z +q
    (t +q t) *q dot3 x y z a b c +q
    t *q t *q dot3 a b c a b c
  shiftedNorm x y z a b c t = solve-∀

  -- Reversal of both geometric legs preserves the cosine kernel
  -- numerator. Clamping to front sides and symmetric visibility
  -- are required separately for the physical reciprocity statement.
  reversedKernelNumerator : ∀ (a b x y : ℚ) →
    (a - b) *q (x - y) ≡ (y - x) *q (b - a)
  reversedKernelNumerator a b x y = solve-∀

  -- A physical refraction witness continues to use the existing
  -- geometry optics law and explicit wavelength/material data.
  snellWitness : ∀ {Scalar : Set}
    (algebra : Optics.GeometricalOpticsAlgebra Scalar) →
    Optics.SnellRefractionReceipt algebra →
    Optics.SnellRefractionReceipt algebra
  snellWitness algebra receipt = receipt

-- The original coherent grouping is intentionally not replaced by
-- an addition of independent per-path powers.
module MixedCoherentEnergyExact where
  open import Data.Rational.Base using (ℚ; _-_)
    renaming (_+_ to _+q_; _*_ to _*q_)
  open import Data.Rational.Tactic.RingSolver using (solve-∀)

  coherentCrossTerms : ∀ (a b x y : ℚ) →
    (a +q x) *q (a +q x) +q (b +q y) *q (b +q y) ≡
    (a *q a +q b *q b) +q (x *q x +q y *q y) +q
    (a *q x +q a *q x +q b *q y +q b *q y)
  coherentCrossTerms a b x y = solve-∀

  cancellation : ∀ (d a b : ℚ) →
    d +q (a - a) *q (a - a) +q (b - b) *q (b - b) ≡ d
  cancellation d a b = solve-∀
