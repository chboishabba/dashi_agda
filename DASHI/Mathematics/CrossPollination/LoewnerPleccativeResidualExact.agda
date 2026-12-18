module DASHI.Mathematics.CrossPollination.LoewnerPleccativeResidualExact where

-- Theodosiadis, Explicit Multi-slit Loewner Flows and Their Geometry,
-- DOI 10.1007/s40315-024-00567-y, Theorems 6 and 7.
-- JMD / DASHI: operation-level consumer of existing lossless residual
-- encoding. Analytic chart existence, domains and PDE are NOT assumed proved.

open import DASHI.Core.Prelude using
  (_≡_; refl; cong; sym; trans; ⊥; Nat; zero; suc; _×_; _,_)
import DASHI.Core.CoarseFineRelativeFibreExact as F
import DASHI.Core.ResidualAlgebraTransportExact as T
import DASHI.Core.ConsumerDescentMinimalObserverExact as D
import DASHI.Biology.EisensteinNineRingInterferenceExact as E
import DASHI.Mathematics.CrossPollination.DirectionalMultisignResidualExact as P
import DASHI.Mathematics.CrossPollination.BasrakPolySignThreeExact as A
import DASHI.Mathematics.CrossPollination.PolySignBoundaryPhaseHistoryExact as H

-- Exact transport on the actual admitted carrier. A continuous complex
-- chart is an external producer of these premises, not an inhabitant
-- silently asserted on the rational Eisenstein carrier.
module Chart {X Y Time : Set}
    (h : X → Y) (inv : Y → X)
    (leftInv : ∀ x → inv (h x) ≡ x)
    (rightInv : ∀ y → h (inv y) ≡ y)
    (unit : Time) (combine : Time → Time → Time)
    (linear : Time → Y → Y)
    (linearUnit : ∀ y → linear unit y ≡ y)
    (linearCompose : ∀ s t y → linear s (linear t y) ≡ linear (combine s t) y)
    (g : F.CoarseFineReopening X) where

  module R = T.Transport g

  flow : Time → X → X
  flow t x = inv (linear t (h x))

  conjugacy : ∀ t x → h (flow t x) ≡ linear t (h x)
  conjugacy t x = rightInv (linear t (h x))

  flowUnit : ∀ x → flow unit x ≡ x
  flowUnit x = trans (cong inv (linearUnit (h x))) (leftInv x)

  flowCompose : ∀ s t x → flow s (flow t x) ≡ flow (combine s t) x
  flowCompose s t x =
    trans (cong (λ y → inv (linear s y)) (conjugacy t x))
          (cong inv (linearCompose s t (h x)))

  step : Time → R.Code → R.Code
  step t = R.lift1 (flow t)

  stepEncoding : ∀ t x → step t (R.encode x) ≡ R.encode (flow t x)
  stepEncoding t = R.encodeUnary (flow t)

  stepReadback : ∀ t c → R.decode (step t c) ≡ flow t (R.decode c)
  stepReadback t c = R.decodeEncode (flow t (R.decode c))

  stepUnit : ∀ c → step unit c ≡ R.canonical c
  stepUnit c = cong R.encode (flowUnit (R.decode c))

  stepCompose : ∀ s t c → step s (step t c) ≡ step (combine s t) c
  stepCompose s t c =
    trans (cong (λ x → R.encode (flow s x)) (stepReadback t c))
          (cong R.encode (flowCompose s t (R.decode c)))

  -- Input motion is essential for the nonautonomous Loewner equation.
  movingSolution : (Time → X → X) → Time → X → X
  movingSolution input t x = flow t (input t x)

  movingTrace : ∀ input t driver anchor → input t (driver t) ≡ anchor →
    movingSolution input t (driver t) ≡ flow t anchor
  movingTrace input t driver anchor law = cong (flow t) law

  -- Equivariance is a genuine commuting square, not a count.
  equivariance : (rx : X → X) (ry : Y → Y) →
    (∀ x → h (rx x) ≡ ry (h x)) →
    (∀ y → inv (ry y) ≡ rx (inv y)) →
    (∀ t y → linear t (ry y) ≡ ry (linear t y)) →
    ∀ t x → flow t (rx x) ≡ rx (flow t x)
  equivariance rx ry hLaw invLaw linearLaw t x =
    trans (cong (λ y → inv (linear t y)) (hLaw x))
      (trans (cong inv (linearLaw t (h x)))
             (invLaw (linear t (h x))))

-- The original coarse observer cannot even execute the signed phase
-- reversal; mixed=1+omega and zero have equal coarse value.
antiFuture : E.Eisenstein → E.Eisenstein
antiFuture x = P.coarse (A.anti x)

antiMixed : antiFuture P.mixed ≡ E.omegaSquared
antiMixed = refl

antiZero : antiFuture P.zero ≡ P.zero
antiZero = refl

antiCollision : D.ConsumerNonDescentWitness P.coarse antiFuture
antiCollision = D.consumerNonDescentWitness P.mixed P.zero P.coarseCollision
  (λ eq → P.zeroNotOmegaSquared
    (trans (sym antiZero) (trans (sym eq) antiMixed)))

noCoarseAnti : D.FactorsThrough P.coarse antiFuture → ⊥
noCoarseAnti = D.nonDescentWitnessBlocksFactorization antiCollision

-- Original antipodal completion and original residual lift, not a new ring.
probes : E.Eisenstein → E.Eisenstein × E.Eisenstein
probes x = P.coarse x , P.coarse (A.anti x)

reopen : E.Eisenstein × E.Eisenstein → E.Eisenstein
reopen (c , d) = P.sub c d

probesReopen : ∀ x → reopen (probes x) ≡ x
probesReopen = A.antipodalExact

module RP = T.Transport P.reopening

signedStep : (E.Eisenstein → E.Eisenstein) → P.Encoded → P.Encoded
signedStep = RP.lift1

signedStepExact : ∀ f x → signedStep f (P.encode x) ≡ P.encode (f x)
signedStepExact = RP.encodeUnary

-- Existing ordered history is the actual J+1 phase-increment receiver.
historyIncrementExact : ∀ q x n → H.increments (H.charge q x) n ≡ x n
historyIncrementExact = H.incrementsRoundTrip

historyEndpointExact : ∀ q n → H.charge (q zero) (H.increments q) n ≡ q n
historyEndpointExact = H.chargeRoundTrip
