{-# OPTIONS --safe #-}
module DASHI.Physics.YangMills.BalabanP408PhysicalWilsonReserveReductionExact where

------------------------------------------------------------------------
-- P.408 PHYSICAL-WILSON RESERVE REDUCTION
--
-- Primary sources:
--
-- * K. G. Wilson, "Confinement of Quarks", Physical Review D 10 (1974),
--   2445--2459. DOI: 10.1103/PhysRevD.10.2445.
-- * T. Bałaban, "Propagators for Lattice Gauge Theories in a Background
--   Field", Communications in Mathematical Physics 99 (1985), 389--434.
--   DOI: 10.1007/BF01240355.
--
-- DASHI contribution:
--
-- The repository already proves a positive physical Wilson/Hessian floor on
-- the same-background tangent carrier. This module states how that floor
-- would discharge the P.408 reserve under a stronger calibration route. The
-- bridge deliberately left as a field is the object identity
--
--   gramCost = physical Wilson quadratic energy
--
-- for the same moving marked witness and the literal marked normalization.
--
-- Important scope correction: P.408's gramCostAt is a feature-Gram
-- pseudoinverse quantity. The existing Wilson Hessian theorem is not an
-- equality with that quantity. The calibration record below therefore names
-- the required Wilson-Hessian/feature-Gram identification explicitly; it is
-- not supplied by the existing Wilson modules.
-- No conditional constructor is hidden here: until that identity is supplied
-- this module is a reduction theorem, not a Clay completion certificate.
------------------------------------------------------------------------

open import Agda.Builtin.Equality using (_≡_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat)
open import Data.Rational.Base as ℚ using
  (ℚ; 0ℚ; _+_; _-_; _*_; _≤_; NonNegative; nonNegative)
import Data.Rational.Properties as ℚP
import Data.Rational.Tactic.RingSolver as ℚRing
open import Relation.Binary.PropositionalEquality using (cong; subst; subst₂; sym; trans)
open import DASHI.Physics.YangMills.BalabanBoolean4BlockPoincareExact using (fourℚ)
import DASHI.Physics.YangMills.BalabanClayT4PositiveDenominatorQuotientEndpointsExact as Quotient
import DASHI.Physics.YangMills.BalabanBidiPhysicalTransferGapExact as Bidi
import DASHI.Physics.YangMills.BalabanP33TerminalScaleGapPullbackExact as Pullback

record PhysicalWilsonReserveCalibration : Set₁ where
  field
    grossMargin physicalFloor : ℚ
    markedNormalizationAt residualAt gramCostAt physicalQuadraticAt : Nat → ℚ

    grossMarginNonnegative : 0ℚ ≤ grossMargin
    physicalFloorDominatesGross : grossMargin ≤ physicalFloor

    markedNormalizationNonnegative :
      ∀ cutoff → 0ℚ ≤ markedNormalizationAt cutoff
    residualNonnegative : ∀ cutoff → 0ℚ ≤ residualAt cutoff

    -- Existing physical Wilson floor, transported to the marked
    -- normalization used by the P.408 middle object.
    physicalFloorAt : ∀ cutoff →
      physicalFloor * markedNormalizationAt cutoff
      ≤ physicalQuadraticAt cutoff

    -- Required same-object seam/Gram identification. This is the genuine
    -- P0 weld for this stronger route; it is not inferred from either side
    -- separately.
    gramIsPhysicalWilsonAt : ∀ cutoff →
      gramCostAt cutoff ≡ physicalQuadraticAt cutoff

open PhysicalWilsonReserveCalibration public

grossTimesMarkedBelowFloorTimesMarked :
  (data : PhysicalWilsonReserveCalibration) → ∀ cutoff →
  grossMargin data * markedNormalizationAt data cutoff
  ≤ physicalFloor data * markedNormalizationAt data cutoff
grossTimesMarkedBelowFloorTimesMarked data cutoff =
  let
    instance
      markedNN =
        nonNegative (markedNormalizationNonnegative data cutoff)
  in
  ℚP.*-monoʳ-≤-nonNeg
    (markedNormalizationAt data cutoff)
    (physicalFloorDominatesGross data)

reserveBelowGrossTimesMarked :
  (data : PhysicalWilsonReserveCalibration) → ∀ cutoff →
  grossMargin data * markedNormalizationAt data cutoff
    - residualAt data cutoff
  ≤ grossMargin data * markedNormalizationAt data cutoff
reserveBelowGrossTimesMarked data cutoff =
  let
    residualNegated :
      - residualAt data cutoff ≤ 0ℚ
    residualNegated =
      subst
        (λ right → - residualAt data cutoff ≤ right)
        (ℚRing.solve [])
        (ℚP.neg-antimono-≤ (residualNonnegative data cutoff))

    added :
      grossMargin data * markedNormalizationAt data cutoff
        + (- residualAt data cutoff)
      ≤ grossMargin data * markedNormalizationAt data cutoff + 0ℚ
    added = ℚP.+-mono-≤ ℚP.≤-refl residualNegated
  in
  subst
    (λ value → value ≤ grossMargin data * markedNormalizationAt data cutoff)
    (ℚRing.solve-∀
      (grossMargin data)
      (markedNormalizationAt data cutoff)
      (residualAt data cutoff))
    added

physicalWilsonReserveFromCalibration :
  (data : PhysicalWilsonReserveCalibration) → ∀ cutoff →
  grossMargin data * markedNormalizationAt data cutoff
    - residualAt data cutoff
  ≤ gramCostAt data cutoff
physicalWilsonReserveFromCalibration data cutoff =
  ℚP.≤-trans
    (reserveBelowGrossTimesMarked data cutoff)
    (ℚP.≤-trans
      (grossTimesMarkedBelowFloorTimesMarked data cutoff)
      (subst
        (λ value →
          physicalFloor data * markedNormalizationAt data cutoff ≤ value)
        (sym (gramIsPhysicalWilsonAt data cutoff))
        (physicalFloorAt data cutoff)))

-- Exact P.408 reserve shape once the calibration record is instantiated by
-- the physical Wilson construction.
physicalWilsonReserveReductionLevel : Set₁
physicalWilsonReserveReductionLevel = PhysicalWilsonReserveCalibration

------------------------------------------------------------------------
-- Bidi middle: one indexed cost, two independently physical edges.
------------------------------------------------------------------------
--
-- The forward Wilson construction and the backward P.408 construction do
-- not have to expose the same matrix presentation.  They must, however,
-- meet on the same marked witness and the same indexed scalar cost.  This is
-- the hyperfabric junction: Wilson supplies the lower edge, P.408 supplies
-- the upper/receiver edge, and transitivity closes the reserve comparison.
--
-- This record intentionally does not identify the curl feature with the
-- complementary-arc feature metric.  Such an identification would be a
-- different, stronger claim.  The shared middle is the literal cost itself.
record BidiPhysicalWilsonP408Middle : Set₁ where
  field
    grossMargin physicalFloor : ℚ
    markedNormalizationAt residualAt middleCostAt gramCostAt : Nat → ℚ

    grossMarginNonnegative : 0ℚ ≤ grossMargin
    physicalFloorDominatesGross : grossMargin ≤ physicalFloor
    markedNormalizationNonnegative :
      ∀ cutoff → 0ℚ ≤ markedNormalizationAt cutoff
    residualNonnegative : ∀ cutoff → 0ℚ ≤ residualAt cutoff

    physicalFloorAt : ∀ cutoff →
      physicalFloor * markedNormalizationAt cutoff
      ≤ middleCostAt cutoff

    middleCostToGramAt : ∀ cutoff →
      middleCostAt cutoff ≤ gramCostAt cutoff

open BidiPhysicalWilsonP408Middle public

-- Forward edge: the physical Wilson floor reaches the shared middle.
bidiPhysicalWilsonForwardAt :
  (data : BidiPhysicalWilsonP408Middle) → ∀ cutoff →
  grossMargin data * markedNormalizationAt data cutoff
  ≤ middleCostAt data cutoff
bidiPhysicalWilsonForwardAt data cutoff =
  ℚP.≤-trans
    (let
       instance markedNN =
         nonNegative (markedNormalizationNonnegative data cutoff)
     in
     ℚP.*-monoʳ-≤-nonNeg
       (markedNormalizationAt data cutoff)
       (physicalFloorDominatesGross data))
    (physicalFloorAt data cutoff)

-- Bidi weld: the forward physical edge and backward P.408 edge meet on the
-- same indexed object.  This is the exact scalar bridge needed by the
-- reserve compiler; no route-specific matrix equality is smuggled in.
bidiPhysicalWilsonToP408At :
  (data : BidiPhysicalWilsonP408Middle) → ∀ cutoff →
  grossMargin data * markedNormalizationAt data cutoff
  ≤ gramCostAt data cutoff
bidiPhysicalWilsonToP408At data cutoff =
  ℚP.≤-trans
    (bidiPhysicalWilsonForwardAt data cutoff)
    (middleCostToGramAt data cutoff)

-- Adapter for the stronger same-object calibration already used by the
-- reduction theorem.  When that calibration is supplied, the shared middle
-- is the literal physical Wilson quadratic and the backward edge is its
-- certified identification with the P.408 Gram cost.
physicalWilsonCalibrationToBidiMiddle :
  PhysicalWilsonReserveCalibration →
  BidiPhysicalWilsonP408Middle
physicalWilsonCalibrationToBidiMiddle data = record
  { grossMargin = grossMargin data
  ; physicalFloor = physicalFloor data
  ; markedNormalizationAt = markedNormalizationAt data
  ; residualAt = residualAt data
  ; middleCostAt = physicalQuadraticAt data
  ; gramCostAt = gramCostAt data
  ; grossMarginNonnegative = grossMarginNonnegative data
  ; physicalFloorDominatesGross = physicalFloorDominatesGross data
  ; markedNormalizationNonnegative = markedNormalizationNonnegative data
  ; residualNonnegative = residualNonnegative data
  ; physicalFloorAt = physicalFloorAt data
  ; middleCostToGramAt = λ cutoff →
      subst
        (λ value → physicalQuadraticAt data cutoff ≤ value)
        (sym (gramIsPhysicalWilsonAt data cutoff))
        (ℚP.≤-refl (physicalQuadraticAt data cutoff))
  }

physicalWilsonCalibrationBidiReserveAt :
  (data : PhysicalWilsonReserveCalibration) → ∀ cutoff →
  grossMargin data * markedNormalizationAt data cutoff
  ≤ gramCostAt data cutoff
physicalWilsonCalibrationBidiReserveAt data cutoff =
  bidiPhysicalWilsonToP408At
    (physicalWilsonCalibrationToBidiMiddle data)
    cutoff

bidiPhysicalWilsonP408Level : ProofLevel
bidiPhysicalWilsonP408Level = machineChecked

------------------------------------------------------------------------
-- One-feature score hyperfabric.
------------------------------------------------------------------------
--
-- OG4 gives C <= 4 G for the actual sum-transport metric.  If the literal
-- centered score itself is admitted as the one feature, then its response
-- and Gram diagonal are both E.  The Wilson floor can therefore be joined
-- to OG4 without identifying C with the curl Gram.  The useful certificate
-- is kept division-free:
--
--              (delta * D) * C <= m * m.
--
-- With C > 0 this is exactly delta*D <= m^T C+ m for the scalar feature.
-- The physical producer must still prove score admissibility and the actual
-- OG4 comparison on the same moving witness; those are explicit fields.
record PhysicalScoreFeatureWeld : Set₁ where
  field
    delta markedNormalization M epsilon energy transportCost response gram : ℚ

    deltaNonnegative : 0ℚ ≤ delta
    markedNormalizationNonnegative : 0ℚ ≤ markedNormalization
    epsilonNonnegative : 0ℚ ≤ epsilon
    energyNonnegative : 0ℚ ≤ energy
    transportCostNonnegative : 0ℚ ≤ transportCost

    -- The factor four is the one needed before the OG4 comparison.
    scaledEnergyFloor : fourℚ * (delta * markedNormalization) ≤ energy

    responseIsEnergy : response ≡ energy
    gramIsEnergy : gram ≡ energy
    transportCostBelowFourGram : transportCost ≤ fourℚ * gram

    -- Zero cost is the only scalar range failure; a physical nonzero score
    -- must discharge this field on the actual witness.
    transportCostPositive : 0ℚ < transportCost

    normalizationIsMPlusEpsilon : markedNormalization ≡ M + epsilon

open PhysicalScoreFeatureWeld public

physicalScoreFeatureWeldNumerator :
  (data : PhysicalScoreFeatureWeld) →
  (delta data * markedNormalization data) * transportCost data
  ≤ response data * response data
physicalScoreFeatureWeldNumerator data =
  let
    first :
      fourℚ *
        ((delta data * markedNormalization data) * transportCost data)
      ≤ energy data * transportCost data
    first =
      ℚP.*-monoʳ-≤-nonNeg
        (transportCost data)
        (scaledEnergyFloor data)

    second :
      energy data * transportCost data
      ≤ energy data * (fourℚ * gram data)
    second =
      ℚP.*-monoˡ-≤-nonNeg
        (energy data)
        (transportCostBelowFourGram data)

    third :
      energy data * (fourℚ * gram data)
      ≡ fourℚ * (energy data * energy data)
    third =
      trans
        (cong (λ value → energy data * (fourℚ * value))
          (gramIsEnergy data))
        (ℚRing.solve [])

    combined :
      fourℚ *
        ((delta data * markedNormalization data) * transportCost data)
      ≤ fourℚ * (energy data * energy data)
    combined =
      ℚP.≤-trans first (ℚP.≤-trans second
        (ℚP.≤-reflexive third))
  in
  ℚP.*-cancelˡ-≤-pos fourℚ combined

------------------------------------------------------------------------
-- Exact scalar Moore--Penrose extraction.
------------------------------------------------------------------------
--
-- The numerator certificate above is deliberately division-free:
--
--   (delta * D) * C <= response^2.
--
-- Since the same witness supplies C > 0, the scalar inverse carrier has
-- cost response^2/C.  The following theorem performs that cancellation
-- explicitly.  It is an algebraic producer component, not a physical
-- positivity theorem: score admissibility, the actual C, and the response
-- identification remain fields of the physical witness.

physicalScoreScalarGramCost : PhysicalScoreFeatureWeld → ℚ
physicalScoreScalarGramCost data =
  Quotient.dividePositive
    (response data * response data)
    (transportCost data)
    (transportCostPositive data)

physicalScoreFeatureWeldGramReserve :
  (data : PhysicalScoreFeatureWeld) →
  delta data * markedNormalization data
  ≤ physicalScoreScalarGramCost data
physicalScoreFeatureWeldGramReserve data =
  let
    transport = transportCost data
    responseSquare = response data * response data
    reciprocal = Quotient.positiveReciprocal
      transport (transportCostPositive data)

    leftComm :
      transport * (delta data * markedNormalization data)
      ≡ (delta data * markedNormalization data) * transport
    leftComm = ℚP.*-comm
      transport (delta data * markedNormalization data)

    rightIdentity :
      transport * (responseSquare * reciprocal)
      ≡ responseSquare
    rightIdentity =
      trans
        (sym (ℚP.*-assoc transport responseSquare reciprocal))
        (trans
          (cong (_* reciprocal) (ℚP.*-comm transport responseSquare))
          (trans
            (ℚP.*-assoc responseSquare transport reciprocal)
            (trans
              (cong (responseSquare *_) (Quotient.positiveReciprocalRightInverse
                transport (transportCostPositive data)))
              (ℚP.*-identityʳ responseSquare))))

    scaled :
      transport * (delta data * markedNormalization data)
      ≤ transport * (physicalScoreScalarGramCost data)
    scaled =
      subst
        (λ value →
          transport * (delta data * markedNormalization data) ≤ value)
        (sym rightIdentity)
        (subst
          (λ value →
            value ≤ transport * (responseSquare * reciprocal))
          leftComm
          (physicalScoreFeatureWeldNumerator data))
  in
  ℚP.*-cancelˡ-≤-pos transport scaled

physicalScoreFeatureWeldGramReserveWithResidual :
  (data : PhysicalScoreFeatureWeld)
  (residual : ℚ) →
  0ℚ ≤ residual →
  delta data * markedNormalization data - residual
  ≤ physicalScoreScalarGramCost data
physicalScoreFeatureWeldGramReserveWithResidual data residual residualNonnegative =
  let
    residualNonpositive : - residual ≤ 0ℚ
    residualNonpositive =
      ℚP.neg-antimono-≤ residualNonnegative

    subtractBelow :
      delta data * markedNormalization data - residual
      ≤ delta data * markedNormalization data
    subtractBelow =
      subst
        (λ value →
          delta data * markedNormalization data - residual ≤ value)
        (ℚRing.solve [])
        (ℚP.+-mono-≤ ℚP.≤-refl residualNonpositive)
  in
  ℚP.≤-trans
    subtractBelow
    (physicalScoreFeatureWeldGramReserve data)

------------------------------------------------------------------------
-- Score-to-transfer terminal-consumer BIDI.
------------------------------------------------------------------------
--
-- This is the route-specific hyperfabric join.  The score weld supplies the
-- forward scalar Gram cost; the physical-gap inequality supplies the next
-- edge; and the terminal/list receiver is retained on the same indexed
-- family.  No score, mark, normalization, or cutoff may be replaced by a
-- separately chosen witness.

record PhysicalScoreFeatureBidiInput : Set₁ where
  field
    scoreAt : Nat → PhysicalScoreFeatureWeld

    commonMassFloor : ℚ
    commonMassFloorPositive : 0ℚ < commonMassFloor
    residualAt : Nat → ℚ
    residualNonnegativeAt : ∀ cutoff → 0ℚ ≤ residualAt cutoff
    commonFloorBelowScoreReserve : ∀ cutoff →
      commonMassFloor
      ≤ delta (scoreAt cutoff) * markedNormalization (scoreAt cutoff)
        - residualAt cutoff

    terminalGapAt : Nat → ℚ
    lossesAt : Nat → List ℚ
    physicalGapAt : Nat → ℚ

    transferChainAt : ∀ cutoff →
      Pullback.GapTransferChain
        (physicalGapAt cutoff)
        (lossesAt cutoff)
        (terminalGapAt cutoff)

    strictLossBudgetAt : ∀ cutoff →
      Pullback.discountedLossBudgetStrictlyAdmissible
        (terminalGapAt cutoff) (lossesAt cutoff)

    scoreGramBelowPhysicalGap : ∀ cutoff →
      physicalScoreScalarGramCost (scoreAt cutoff)
      ≤ physicalGapAt cutoff

    backwardFloorAt : ∀ cutoff →
      commonMassFloor
      ≤ Pullback.pullBackGap
          (terminalGapAt cutoff) (lossesAt cutoff)

open PhysicalScoreFeatureBidiInput public

physicalScoreFeatureToBidi :
  PhysicalScoreFeatureBidiInput → Bidi.BidiPhysicalTransferGap
physicalScoreFeatureToBidi data = record
  { terminalGapAt = terminalGapAt data
  ; lossesAt = lossesAt data
  ; physicalGapAt = physicalGapAt data
  ; transferChainAt = transferChainAt data
  ; strictLossBudgetAt = strictLossBudgetAt data
  ; commonMassFloor = commonMassFloor data
  ; commonMassFloorPositive = commonMassFloorPositive data
  ; forwardFloorAt = λ cutoff →
      ℚP.≤-trans
        (commonFloorBelowScoreReserve data cutoff)
        (ℚP.≤-trans
          (physicalScoreFeatureWeldGramReserveWithResidual
            (scoreAt data cutoff)
            (residualAt data cutoff)
            (residualNonnegativeAt data cutoff))
          (scoreGramBelowPhysicalGap data cutoff))
  ; backwardFloorAt = backwardFloorAt data
  }

physicalScoreFeatureBidiForwardEdge :
  (data : PhysicalScoreFeatureBidiInput) → ∀ cutoff →
  commonMassFloor data ≤ physicalGapAt data cutoff
physicalScoreFeatureBidiForwardEdge data =
  Bidi.forwardFloorAt (physicalScoreFeatureToBidi data)

physicalScoreFeatureBidiBackwardEdge :
  (data : PhysicalScoreFeatureBidiInput) → ∀ cutoff →
  commonMassFloor data
  ≤ Pullback.pullBackGap
      (terminalGapAt data cutoff) (lossesAt data cutoff)
physicalScoreFeatureBidiBackwardEdge data =
  Bidi.backwardFloorAt (physicalScoreFeatureToBidi data)

physicalScoreFeatureBidiLevel : ProofLevel
physicalScoreFeatureBidiLevel = conditional

------------------------------------------------------------------------
-- CSK10 physical insertion-span bridge.
------------------------------------------------------------------------
--
-- This is the Agda counterpart of the same-object CSK10 Ward-frame bridge
-- in the sibling Lean source `YangMills/CSK10/P408CSK10Bidi.lean`.  The
-- insertion-span and conditional-score identifications remain explicit
-- physical propositions; the rational inequality below is the reusable
-- geometric hyperfabric between the Ward frame and the Gram middle.

record CSK10PhysicalInsertionSpanBridge : Set₁ where
  field
    D E alpha beta response probeVariance effectiveCost gNormSq : ℚ
    normalization movingMarkResidual normalizationResidual : ℚ

    positiveD : 0ℚ < D
    positiveAlpha : 0ℚ < alpha
    positiveBeta : 0ℚ < beta
    literalMarkedNormalization : 0ℚ < normalization
    sameNormalization : D ≡ normalization

    scoreInElementaryPlaquetteSpan : Set
    conditionalInsertionIdentity : Set

    responseLower : alpha * D ≤ response
    probeVarianceNonnegative : 0ℚ ≤ probeVariance
    probeVarianceUpper : probeVariance ≤ beta * D
    effectiveCostNonnegative : 0ℚ ≤ effectiveCost
    variationalCertificate : response * response
      ≤ effectiveCost * probeVariance
    featureToDual : effectiveCost ≤ gNormSq
    gb3Receiver : gNormSq ≤ E

    movingMarkResidualNonnegative : 0ℚ ≤ movingMarkResidual
    normalizationResidualNonnegative : 0ℚ ≤ normalizationResidual
    paidResidualBudget :
      movingMarkResidual + normalizationResidual
      ≤ alpha * alpha / beta / fourℚ

open CSK10PhysicalInsertionSpanBridge public

csk10InsertionSpanEffectiveCostToPhysical :
  (data : CSK10PhysicalInsertionSpanBridge) →
  effectiveCost data ≤ E data
csk10InsertionSpanEffectiveCostToPhysical data =
  ℚP.≤-trans
    (featureToDual data)
    (gb3Receiver data)

csk10InsertionSpanRelativeEffectiveCostFloor :
  (data : CSK10PhysicalInsertionSpanBridge) →
  Quotient.dividePositive
    (alpha data * alpha data)
    (beta data)
    (positiveBeta data)
    * D data
  ≤ effectiveCost data
csk10InsertionSpanRelativeEffectiveCostFloor data =
  let
    d = D data
    a = alpha data
    b = beta data
    r = response data
    v = probeVariance data
    c = effectiveCost data
    ad = a * d

    dNonnegative : 0ℚ ≤ d
    dNonnegative = ℚP.<⇒≤ (positiveD data)

    aNonnegative : 0ℚ ≤ a
    aNonnegative = ℚP.<⇒≤ (positiveAlpha data)

    bNonnegative : 0ℚ ≤ b
    bNonnegative = ℚP.<⇒≤ (positiveBeta data)

    adNonnegative : 0ℚ ≤ ad
    adNonnegative =
      let
        instance dNN : NonNegative d
        dNN = ℚ.nonNegative dNonnegative
        instance aNN : NonNegative a
        aNN = ℚ.nonNegative aNonnegative
      in ℚP.nonNegative⁻¹ (a * d)

    responseNonnegative : 0ℚ ≤ r
    responseNonnegative =
      ℚP.≤-trans adNonnegative (responseLower data)

    squareLower : ad * ad ≤ r * r
    squareLower =
      ℚP.≤-trans
        (let instance _ = ℚ.nonNegative adNonnegative
         in ℚP.*-monoʳ-≤-nonNeg ad (responseLower data))
        (let instance _ = ℚ.nonNegative responseNonnegative
         in ℚP.*-monoˡ-≤-nonNeg r (responseLower data))

    varianceCostUpper : c * v ≤ c * (b * d)
    varianceCostUpper =
      let instance _ = ℚ.nonNegative (effectiveCostNonnegative data)
      in ℚP.*-monoˡ-≤-nonNeg c (probeVarianceUpper data)

    squaredUpper : r * r ≤ c * (b * d)
    squaredUpper =
      ℚP.≤-trans
        (variationalCertificate data)
        varianceCostUpper

    baseProduct :
      (a * a * d) * d ≤ (c * b) * d
    baseProduct =
      subst₂ _≤_
        (ℚRing.solve [])
        (ℚRing.solve [])
        (ℚP.≤-trans squareLower squaredUpper)

    base : a * a * d ≤ c * b
    base = ℚP.*-cancelʳ-≤-pos d baseProduct

    reciprocal = Quotient.positiveReciprocal b (positiveBeta data)
    divided :
      (a * a * d) * reciprocal ≤ (c * b) * reciprocal
    divided =
      let instance _ = ℚ.nonNegative reciprocal
      in ℚP.*-monoʳ-≤-nonNeg reciprocal base

    rightIdentity : (c * b) * reciprocal ≡ c
    rightIdentity =
      trans
        (ℚP.*-assoc c b reciprocal)
        (trans
          (cong (c *_) (Quotient.positiveReciprocalRightInverse
            b (positiveBeta data)))
          (ℚP.*-identityʳ c))

    leftIdentity :
      Quotient.dividePositive (a * a) b (positiveBeta data) * d
      ≡ (a * a * d) * reciprocal
    leftIdentity = ℚRing.solve []
  in
  subst
    (λ value → value ≤ c)
    rightIdentity
    (subst
      (λ value → value ≤ (c * b) * reciprocal)
      (sym leftIdentity)
      divided)

csk10InsertionSpanForwardFloor :
  (data : CSK10PhysicalInsertionSpanBridge) →
  Quotient.dividePositive
    (alpha data * alpha data)
    (beta data)
    (positiveBeta data)
    * D data
  ≤ E data
csk10InsertionSpanForwardFloor data =
  ℚP.≤-trans
    (csk10InsertionSpanRelativeEffectiveCostFloor data)
    (csk10InsertionSpanEffectiveCostToPhysical data)

------------------------------------------------------------------------
-- CSK10 insertion-span -> terminal transfer BIDI.
------------------------------------------------------------------------

record CSK10InsertionSpanBidiInput : Set₁ where
  field
    bridgeAt : Nat → CSK10PhysicalInsertionSpanBridge
    commonMassFloor : ℚ
    commonMassFloorPositive : 0ℚ < commonMassFloor
    commonFloorBelowLocalFloor : ∀ cutoff →
      commonMassFloor
      ≤ Quotient.dividePositive
          (alpha (bridgeAt cutoff) * alpha (bridgeAt cutoff))
          (beta (bridgeAt cutoff))
          (positiveBeta (bridgeAt cutoff))
          * D (bridgeAt cutoff)

    terminalGapAt : Nat → ℚ
    lossesAt : Nat → List ℚ
    physicalGapAt : Nat → ℚ
    physicalGapIsBridgeEnergy : ∀ cutoff →
      physicalGapAt cutoff ≡ E (bridgeAt cutoff)

    transferChainAt : ∀ cutoff →
      Pullback.GapTransferChain
        (physicalGapAt cutoff)
        (lossesAt cutoff)
        (terminalGapAt cutoff)
    strictLossBudgetAt : ∀ cutoff →
      Pullback.discountedLossBudgetStrictlyAdmissible
        (terminalGapAt cutoff) (lossesAt cutoff)
    backwardFloorAt : ∀ cutoff →
      commonMassFloor
      ≤ Pullback.pullBackGap
          (terminalGapAt cutoff) (lossesAt cutoff)

open CSK10InsertionSpanBidiInput public

csk10InsertionSpanToBidi :
  CSK10InsertionSpanBidiInput → Bidi.BidiPhysicalTransferGap
csk10InsertionSpanToBidi data = record
  { terminalGapAt = terminalGapAt data
  ; lossesAt = lossesAt data
  ; physicalGapAt = physicalGapAt data
  ; transferChainAt = transferChainAt data
  ; strictLossBudgetAt = strictLossBudgetAt data
  ; commonMassFloor = commonMassFloor data
  ; commonMassFloorPositive = commonMassFloorPositive data
  ; forwardFloorAt = λ cutoff →
      ℚP.≤-trans
        (commonFloorBelowLocalFloor data cutoff)
        (subst
          (λ value → value ≤ physicalGapAt data cutoff)
          (sym (physicalGapIsBridgeEnergy data cutoff))
          (csk10InsertionSpanForwardFloor (bridgeAt data cutoff)))
  ; backwardFloorAt = backwardFloorAt data
  }

csk10InsertionSpanBidiForwardEdge :
  (data : CSK10InsertionSpanBidiInput) → ∀ cutoff →
  commonMassFloor data ≤ physicalGapAt data cutoff
csk10InsertionSpanBidiForwardEdge data =
  Bidi.forwardFloorAt (csk10InsertionSpanToBidi data)

csk10InsertionSpanBidiBackwardEdge :
  (data : CSK10InsertionSpanBidiInput) → ∀ cutoff →
  commonMassFloor data
  ≤ Pullback.pullBackGap
      (terminalGapAt data cutoff) (lossesAt data cutoff)
csk10InsertionSpanBidiBackwardEdge data =
  Bidi.backwardFloorAt (csk10InsertionSpanToBidi data)

csk10InsertionSpanBidiLevel : ProofLevel
csk10InsertionSpanBidiLevel = conditional

------------------------------------------------------------------------
-- Typed CSK10 span handoff.
------------------------------------------------------------------------
--
-- The legacy bridge above deliberately remains source-compatible, but its
-- two span fields are propositions represented only as `Set`.  That shape
-- cannot identify the score being fed to the response functional.  The
-- sibling Lean source `YangMills/CSK10/P408CSK10TypedSpan.lean` therefore
-- carries the state space, mark space, basis, coefficients, and pointwise
-- equalities in one object.  This is the corresponding DASHI reconstruction.
-- It is a typed contract and adapter, not a claim that the Wilson family has
-- already supplied an inhabitant.

csK10BasisSum :
  {State Mark : Set} →
  List Mark →
  (Mark → ℚ) →
  (Mark → State → ℚ) →
  State → ℚ
csK10BasisSum [] coefficient basis state = 0ℚ
csK10BasisSum (mark ∷ marks) coefficient basis state =
  coefficient mark * basis mark state
  + csK10BasisSum marks coefficient basis state

record CSK10TypedConditionalInsertionSpan (State Mark : Set) : Set₁ where
  field
    conditionalScore insertedScore : State → ℚ
    elementaryPlaquetteBasis : Mark → State → ℚ
    coefficient : Mark → ℚ
    markedPlaquettes : List Mark

    scoreIsPhysicalInsertion : ∀ state →
      conditionalScore state ≡ insertedScore state
    scoreInElementaryPlaquetteSpan : ∀ state →
      conditionalScore state ≡
        csK10BasisSum markedPlaquettes coefficient
          elementaryPlaquetteBasis state

open CSK10TypedConditionalInsertionSpan public

record CSK10TypedResponseIdentification (State Mark : Set) : Set₁ where
  field
    span : CSK10TypedConditionalInsertionSpan State Mark
    responseFunctional : (State → ℚ) → ℚ
    response : ℚ
    responseIsConditionalScore :
      response ≡ responseFunctional (conditionalScore span)

open CSK10TypedResponseIdentification public

csk10TypedInsertedResponse :
  {State Mark : Set} →
  (data : CSK10TypedResponseIdentification State Mark) →
  response data ≡
    responseFunctional data (insertedScore (span data))
csk10TypedInsertedResponse data =
  trans
    (responseIsConditionalScore data)
    (cong
      (responseFunctional data)
      (funext λ state → scoreIsPhysicalInsertion (span data) state))

csk10TypedSpanIsTyped :
  {State Mark : Set} →
  (data : CSK10TypedResponseIdentification State Mark) →
  ∀ state →
  conditionalScore (span data) state ≡
    csK10BasisSum
      (markedPlaquettes (span data))
      (coefficient (span data))
      (elementaryPlaquetteBasis (span data)) state
csk10TypedSpanIsTyped data = scoreInElementaryPlaquetteSpan (span data)

------------------------------------------------------------------------
-- Typed-to-legacy adapter at the terminal boundary.
------------------------------------------------------------------------
--
-- The adapter fills the old proposition-shaped fields from the typed object;
-- it does not invent a response, a Gram cost, or a physical lower bound.
-- Consequently the existing terminal BIDI consumer can be reused without
-- weakening the same-object requirement at its input.

record CSK10TypedPhysicalInsertionBridge (State Mark : Set) : Set₁ where
  field
    identification : CSK10TypedResponseIdentification State Mark
    D E alpha beta probeVariance effectiveCost gramQuadratic gNormSq : ℚ
    normalization M epsilon : ℚ
    movingMarkResidual normalizationResidual orderedLimitResidual : ℚ
    typedResponse : ℚ

    positiveD : 0ℚ < D
    positiveAlpha : 0ℚ < alpha
    positiveBeta : 0ℚ < beta
    literalMarkedNormalization : 0ℚ < normalization
    sameNormalization : D ≡ normalization
    epsilonNonnegative : 0ℚ ≤ epsilon
    normalizationIsMPlusEpsilon : normalization ≡ M + epsilon

    responseMatchesIdentification :
      typedResponse ≡ response (identification)
    responseLower : alpha * D ≤ typedResponse
    probeVarianceNonnegative : 0ℚ ≤ probeVariance
    probeVarianceUpper : probeVariance ≤ beta * D
    effectiveCostNonnegative : 0ℚ ≤ effectiveCost
    -- Same-object P.408 weld: the CSK10 effective cost is the literal
    -- quadratic accepted by the Gram consumer, not merely a scalar with a
    -- comparable upper bound.  This mirrors the typed Lean contract in
    -- `YangMills/CSK10/P408CSK10TypedSpan.lean`.
    effectiveCostIsGramQuadratic : effectiveCost ≡ gramQuadratic
    variationalCertificate : typedResponse * typedResponse
      ≤ effectiveCost * probeVariance
    featureToDual : effectiveCost ≤ gNormSq
    gb3Receiver : gNormSq ≤ E

    movingMarkResidualNonnegative : 0ℚ ≤ movingMarkResidual
    normalizationResidualNonnegative : 0ℚ ≤ normalizationResidual
    orderedLimitResidualNonnegative : 0ℚ ≤ orderedLimitResidual
    paidResidualBudget :
      movingMarkResidual + normalizationResidual + orderedLimitResidual
      ≤ alpha * alpha / beta / fourℚ

open CSK10TypedPhysicalInsertionBridge public

csk10TypedBridgeLiteralNormalization :
  {State Mark : Set} →
  (data : CSK10TypedPhysicalInsertionBridge State Mark) →
  D data ≡ M data + epsilon data
csk10TypedBridgeLiteralNormalization data =
  trans
    (sameNormalization data)
    (normalizationIsMPlusEpsilon data)

csk10TypedBridgeResponseIsInserted :
  {State Mark : Set} →
  (data : CSK10TypedPhysicalInsertionBridge State Mark) →
  typedResponse data ≡
    responseFunctional (identification data)
      (insertedScore (span (identification data)))
csk10TypedBridgeResponseIsInserted data =
  trans
    (responseMatchesIdentification data)
    (csk10TypedInsertedResponse (identification data))

csk10TypedBridgeToLegacy :
  {State Mark : Set} →
  CSK10TypedPhysicalInsertionBridge State Mark →
  CSK10PhysicalInsertionSpanBridge
csk10TypedBridgeToLegacy data = record
  { D = D data
  ; E = E data
  ; alpha = alpha data
  ; beta = beta data
  ; response = typedResponse data
  ; probeVariance = probeVariance data
  ; effectiveCost = effectiveCost data
  ; gNormSq = gNormSq data
  ; normalization = normalization data
  ; movingMarkResidual = movingMarkResidual data
  ; normalizationResidual =
      normalizationResidual data + orderedLimitResidual data
  ; positiveD = positiveD data
  ; positiveAlpha = positiveAlpha data
  ; positiveBeta = positiveBeta data
  ; literalMarkedNormalization = literalMarkedNormalization data
  ; sameNormalization = sameNormalization data
  ; scoreInElementaryPlaquetteSpan =
      ∀ state → conditionalScore (span (identification data)) state
        ≡ csK10BasisSum
            (markedPlaquettes (span (identification data)))
            (coefficient (span (identification data)))
            (elementaryPlaquetteBasis (span (identification data))) state
  ; conditionalInsertionIdentity =
      ∀ state → conditionalScore (span (identification data)) state
        ≡ insertedScore (span (identification data)) state
  ; responseLower = responseLower data
  ; probeVarianceNonnegative = probeVarianceNonnegative data
  ; probeVarianceUpper = probeVarianceUpper data
  ; effectiveCostNonnegative = effectiveCostNonnegative data
  ; variationalCertificate = variationalCertificate data
  ; featureToDual = featureToDual data
  ; gb3Receiver = gb3Receiver data
  ; movingMarkResidualNonnegative = movingMarkResidualNonnegative data
  ; normalizationResidualNonnegative =
      ℚP.+-mono-≤
        (normalizationResidualNonnegative data)
        (orderedLimitResidualNonnegative data)
  ; paidResidualBudget = paidResidualBudget data
  }

csk10TypedBridgePreservesForwardFloor :
  {State Mark : Set} →
  (data : CSK10TypedPhysicalInsertionBridge State Mark) →
  Quotient.dividePositive (alpha data * alpha data) (beta data)
    (positiveBeta data) * D data
  ≤ E data
csk10TypedBridgePreservesForwardFloor data =
  csk10InsertionSpanForwardFloor (csk10TypedBridgeToLegacy data)

-- Direct P.408 Gram edge.  The legacy bridge preserves the quantitative
-- Ward-frame floor, while the explicit same-object equality above transports
-- it to the literal Gram quadratic before any terminal BIDI handoff.
csk10TypedBridgePreservesGramFloor :
  {State Mark : Set} →
  (data : CSK10TypedPhysicalInsertionBridge State Mark) →
  Quotient.dividePositive (alpha data * alpha data) (beta data)
    (positiveBeta data) * D data
  ≤ gramQuadratic data
csk10TypedBridgePreservesGramFloor data =
  subst
    (λ value →
      Quotient.dividePositive (alpha data * alpha data) (beta data)
        (positiveBeta data) * D data
      ≤ value)
    (effectiveCostIsGramQuadratic data)
    (csk10InsertionSpanRelativeEffectiveCostFloor
      (csk10TypedBridgeToLegacy data))

-- The terminal consumer sees the complete relative reserve, not merely its
-- unspent floor.  Retain the same literal D and subtract the indexed
-- moving/normalisation residual on the same witness.  This is a pure order
-- weld: it adds no slack and does not replace M+epsilon by a surrogate.
csk10TypedBridgePreservesGramReserve :
  {State Mark : Set} →
  (data : CSK10TypedPhysicalInsertionBridge State Mark) →
  (residual : ℚ) →
  0ℚ ≤ residual →
  Quotient.dividePositive (alpha data * alpha data) (beta data)
    (positiveBeta data) * D data - residual
  ≤ gramQuadratic data
csk10TypedBridgePreservesGramReserve data residual residualNonnegative =
  let
    floorAt :
      Quotient.dividePositive (alpha data * alpha data) (beta data)
        (positiveBeta data) * D data
      ≤ gramQuadratic data
    floorAt = csk10TypedBridgePreservesGramFloor data

    subtractResidual :
      Quotient.dividePositive (alpha data * alpha data) (beta data)
        (positiveBeta data) * D data - residual
      ≤ Quotient.dividePositive (alpha data * alpha data) (beta data)
        (positiveBeta data) * D data
    subtractResidual =
      ℚP.+-mono-≤
        (ℚP.≤-refl
          (Quotient.dividePositive (alpha data * alpha data)
            (beta data) (positiveBeta data) * D data))
        (ℚP.neg-antimono-≤ residualNonnegative)

  in ℚP.≤-trans subtractResidual floorAt

record CSK10TypedInsertionSpanBidiInput (State Mark : Set) : Set₁ where
  field
    bridgeAt : Nat → CSK10TypedPhysicalInsertionBridge State Mark
    commonMassFloor : ℚ
    commonMassFloorPositive : 0ℚ < commonMassFloor
    commonFloorBelowLocalFloor : ∀ cutoff →
      commonMassFloor
      ≤ Quotient.dividePositive
          (alpha (bridgeAt cutoff) * alpha (bridgeAt cutoff))
          (beta (bridgeAt cutoff))
          (positiveBeta (bridgeAt cutoff))
          * D (bridgeAt cutoff)

    terminalGapAt : Nat → ℚ
    lossesAt : Nat → List ℚ
    physicalGapAt : Nat → ℚ
    physicalGapIsBridgeEnergy : ∀ cutoff →
      physicalGapAt cutoff ≡ E (bridgeAt cutoff)
    transferChainAt : ∀ cutoff →
      Pullback.GapTransferChain
        (physicalGapAt cutoff)
        (lossesAt cutoff)
        (terminalGapAt cutoff)
    strictLossBudgetAt : ∀ cutoff →
      Pullback.discountedLossBudgetStrictlyAdmissible
        (terminalGapAt cutoff) (lossesAt cutoff)
    backwardFloorAt : ∀ cutoff →
      commonMassFloor
      ≤ Pullback.pullBackGap
          (terminalGapAt cutoff) (lossesAt cutoff)

open CSK10TypedInsertionSpanBidiInput public

csk10TypedInsertionSpanToLegacyBidi :
  {State Mark : Set} →
  CSK10TypedInsertionSpanBidiInput State Mark →
  CSK10InsertionSpanBidiInput
csk10TypedInsertionSpanToLegacyBidi data = record
  { bridgeAt = λ cutoff → csk10TypedBridgeToLegacy (bridgeAt data cutoff)
  ; commonMassFloor = commonMassFloor data
  ; commonMassFloorPositive = commonMassFloorPositive data
  ; commonFloorBelowLocalFloor = commonFloorBelowLocalFloor data
  ; terminalGapAt = terminalGapAt data
  ; lossesAt = lossesAt data
  ; physicalGapAt = physicalGapAt data
  ; physicalGapIsBridgeEnergy = physicalGapIsBridgeEnergy data
  ; transferChainAt = transferChainAt data
  ; strictLossBudgetAt = strictLossBudgetAt data
  ; backwardFloorAt = backwardFloorAt data
  }

csk10TypedBridgeTerminalBidi :
  {State Mark : Set} →
  (data : CSK10TypedInsertionSpanBidiInput State Mark) →
  Bidi.BidiPhysicalTransferGap
csk10TypedBridgeTerminalBidi data =
  csk10InsertionSpanToBidi (csk10TypedInsertionSpanToLegacyBidi data)

csk10TypedBridgeTerminalForwardEdge :
  {State Mark : Set} →
  (data : CSK10TypedInsertionSpanBidiInput State Mark) → ∀ cutoff →
  commonMassFloor data ≤ physicalGapAt data cutoff
csk10TypedBridgeTerminalForwardEdge data =
  Bidi.forwardFloorAt (csk10TypedBridgeTerminalBidi data)

csk10TypedBridgeTerminalBackwardEdge :
  {State Mark : Set} →
  (data : CSK10TypedInsertionSpanBidiInput State Mark) → ∀ cutoff →
  commonMassFloor data
  ≤ Pullback.pullBackGap
      (terminalGapAt data cutoff) (lossesAt data cutoff)
csk10TypedBridgeTerminalBackwardEdge data =
  Bidi.backwardFloorAt (csk10TypedBridgeTerminalBidi data)

-- The receiver sees the literal marked denominator, not an unnamed surrogate.
-- Keeping this projection explicit prevents a later producer from proving the
-- score inequality on M while feeding M+epsilon to the P.408 consumer.
physicalScoreFeatureWeldUsesLiteralNormalization :
  (data : PhysicalScoreFeatureWeld) →
  markedNormalization data ≡ M data + epsilon data
physicalScoreFeatureWeldUsesLiteralNormalization data =
  normalizationIsMPlusEpsilon data

physicalScoreFeatureWeldLevel : ProofLevel
physicalScoreFeatureWeldLevel = machineChecked

