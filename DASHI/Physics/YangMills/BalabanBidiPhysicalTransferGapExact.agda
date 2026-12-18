{-# OPTIONS --safe #-}
module DASHI.Physics.YangMills.BalabanBidiPhysicalTransferGapExact where

------------------------------------------------------------------------
-- ROUTE-NEUTRAL BIDI INTERMEDIATE FOR THE P.408 MASS-GAP EDGE
--
-- PRIMARY SOURCES
--
-- Martin Lüscher,
-- "Construction of a Selfadjoint, Strictly Positive Transfer Matrix for
-- Euclidean Lattice Gauge Theories", Communications in Mathematical Physics
-- 54 (1977), 283--292. DOI: 10.1007/BF01614090.
--
-- Tadeusz Bałaban,
-- "Propagators and Renormalization Transformations for Lattice Gauge
-- Theories. II", Communications in Mathematical Physics 96 (1984),
-- 223--250. DOI: 10.1007/BF01240221.
--
-- DASHI CONTRIBUTION
--
-- This module is a route-neutral bidi interface.  It does not prove the
-- physical forward estimate.  It prevents a route-specific producer from
-- being promoted unless the same cutoff-indexed object also satisfies the
-- backward transfer/pullback requirements consumed by the existing master.
--
-- A forward route may be CSK10, P33, a far-band estimate, or a direct signed
-- crossing.  All routes must land in this one object before the cutoff-
-- uniform mass-gap compiler is applied.
------------------------------------------------------------------------

open import Agda.Builtin.List using (List)
open import Agda.Builtin.Nat using (Nat)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; subst; sym)
open import Data.Rational.Base as ℚ using
  (ℚ; 0ℚ; 1ℚ; Positive; NonNegative; _≤_; _<_; _-_; _+_; _*_; _/_)
import Data.Rational.Properties as ℚP
import Data.Rational.Tactic.RingSolver as ℚRing

open import DASHI.Physics.YangMills.CompactLieProofLevel
import DASHI.Physics.YangMills.BalabanP33TerminalScaleGapPullbackExact as Pullback
import DASHI.Physics.YangMills.BalabanCutoffUniformPhysicalTransferGapMasterExact as Master
import DASHI.Physics.YangMills.BalabanUniformTerminalMinusLossGapExact as Terminal
import DASHI.Physics.YangMills.BalabanP33Path4SignedRemainderCoercivityExact as P33
import DASHI.Physics.YangMills.BalabanP33StrictTerminalGapMarginExact as Margin
import DASHI.Physics.YangMills.BalabanP33FixedVolumeTerminalScaleSeparationExact as Fixed
import DASHI.Physics.YangMills.BalabanP33WilsonSharpBudgetCoercivityExact as Budget
import DASHI.Physics.YangMills.BalabanDirectTransferSchurGapWeldExact as Direct
import DASHI.Physics.YangMills.BalabanSZZStrongCouplingDecisionExact as SZZ

------------------------------------------------------------------------
-- Scalar same-witness weld.
------------------------------------------------------------------------

-- This is the exact scalar implication needed by a physical producer that
-- normalises its dual probe by the literal reserve.  It is intentionally
-- proved before the route records: a producer may use this lemma directly,
-- while a generic relative bound by beta * (M + epsilon) remains insufficient.
geometricDualReserveToCostFromNormalizedProbe :
  ∀ {reserve pairing cost probe : ℚ} →
  0ℚ < reserve →
  reserve ≤ pairing →
  pairing * pairing ≤ cost * probe →
  probe ≤ reserve →
  0ℚ ≤ cost →
  reserve ≤ cost
geometricDualReserveToCostFromNormalizedProbe
  {reserve = reserve} {pairing = pairing} {cost = cost}
  {probe = probe} reservePositive reserveToPairing cauchy probeToReserve costNN =
  ℚP.*-cancelʳ-≤-pos reserve
    (ℚP.≤-trans
      (ℚP.≤-trans squareReserveToPairing squarePairing)
      (ℚP.≤-trans cauchy costProbeToReserve))
  where
  reserveNN : NonNegative reserve
  reserveNN = ℚP.<⇒≤ reservePositive

  pairingNN : NonNegative pairing
  pairingNN = ℚ.nonNegative (ℚP.≤-trans reserveNN reserveToPairing)

  squareReserveToPairing :
    reserve * reserve ≤ pairing * reserve
  squareReserveToPairing =
    ℚP.*-monoʳ-≤-nonNeg reserve reserveToPairing

  squarePairing :
    pairing * reserve ≤ pairing * pairing
  squarePairing =
    ℚP.*-monoˡ-≤-nonNeg pairing reserveToPairing

  costProbeToReserve :
    cost * probe ≤ cost * reserve
  costProbeToReserve =
    ℚP.*-monoˡ-≤-nonNeg cost probeToReserve

  instance
    reserveInstance : NonNegative reserve
    reserveInstance = reserveNN

  instance
    pairingInstance : NonNegative pairing
    pairingInstance = pairingNN

  instance
    costInstance : NonNegative cost
    costInstance = ℚ.nonNegative costNN

------------------------------------------------------------------------
-- Overlap Cauchy + energy-cap compiler.
------------------------------------------------------------------------
--
-- The two-pin construction supplies the exact same-witness inequality
--
--   4 D² ≤ E · (mᵀ C† m).
--
-- A relative energy cap δ E ≤ 4 D then gives δ D ≤ mᵀ C† m by two
-- positive cancellations.  This is the reverse-solve hyperfabric for the
-- signed relative reserve; D remains the literal marked normalization.
overlapCauchyEnergyCapToGramReserve :
  ∀ {delta markedNormalization energy gram residual : ℚ} →
  0ℚ < delta →
  0ℚ < markedNormalization →
  0ℚ ≤ residual →
  0ℚ ≤ gram →
  fourℚ * (markedNormalization * markedNormalization)
    ≤ energy * gram →
  delta * energy ≤ fourℚ * markedNormalization →
  delta * markedNormalization - residual ≤ gram
overlapCauchyEnergyCapToGramReserve
  {delta = delta} {markedNormalization = markedNormalization}
  {energy = energy} {gram = gram} {residual = residual}
  deltaPositive markedPositive residualNonnegative gramNonnegative
  cauchy energyCap =
  ℚP.≤-trans subtractResidual cancelMarked
  where
  deltaNN : NonNegative delta
  deltaNN = ℚP.<⇒≤ deltaPositive

  markedNN : NonNegative markedNormalization
  markedNN = ℚP.<⇒≤ markedPositive

  instance
    deltaInstance : NonNegative delta
    deltaInstance = deltaNN

  instance
    markedInstance : NonNegative markedNormalization
    markedInstance = markedNN

  instance
    gramInstance : NonNegative gram
    gramInstance = ℚ.nonNegative gramNonnegative

  subtractResidual :
    delta * markedNormalization - residual
    ≤ delta * markedNormalization
  subtractResidual =
    ℚP.+-mono-≤ ℚP.≤-refl
      (ℚP.neg-antimono-≤ residualNonnegative)

  scaledCauchy :
    delta * (fourℚ * (markedNormalization * markedNormalization))
    ≤ delta * (energy * gram)
  scaledCauchy = ℚP.*-monoˡ-≤-nonNeg delta cauchy

  energyScaled :
    delta * (energy * gram)
    ≤ (fourℚ * markedNormalization) * gram
  energyScaled = ℚP.*-monoʳ-≤-nonNeg gram energyCap

  fourScaled :
    fourℚ * (markedNormalization * (delta * markedNormalization))
    ≤ fourℚ * (markedNormalization * gram)
  fourScaled =
    let
      leftEquality :
        delta * (fourℚ * (markedNormalization * markedNormalization))
        ≡ fourℚ * (markedNormalization * (delta * markedNormalization))
      leftEquality = ℚRing.solve-∀ delta markedNormalization fourℚ

      rightEquality :
        (fourℚ * markedNormalization) * gram
        ≡ fourℚ * (markedNormalization * gram)
      rightEquality = ℚRing.solve-∀ markedNormalization gram fourℚ

      combined :
        delta * (fourℚ * (markedNormalization * markedNormalization))
        ≤ (fourℚ * markedNormalization) * gram
      combined = ℚP.≤-trans scaledCauchy energyScaled
    in
    subst
      (λ value → value ≤ fourℚ * (markedNormalization * gram))
      rightEquality
      (subst
        (λ value → fourℚ * (markedNormalization * (delta * markedNormalization)) ≤ value)
        (sym leftEquality)
        combined)

  cancelFour :
    markedNormalization * (delta * markedNormalization)
    ≤ markedNormalization * gram
  cancelFour =
    ℚP.*-cancelˡ-≤-pos fourℚ fourScaled

  cancelMarked :
    delta * markedNormalization ≤ gram
  cancelMarked = ℚP.*-cancelˡ-≤-pos markedNormalization cancelFour

record BidiPhysicalTransferGap : Set₁ where
  field
    -- The literal same family is indexed once.  Forward and backward data
    -- below are therefore unable to silently change witness, marks, or cut.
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

    commonMassFloor : ℚ
    commonMassFloorPositive : 0ℚ < commonMassFloor

    -- Forward edge: the physical producer supplies one common positive floor
    -- on the actual physical gap, not merely pointwise positivity.
    forwardFloorAt : ∀ cutoff →
      commonMassFloor ≤ physicalGapAt cutoff

    -- Backward edge: the same floor is admitted by the terminal-minus-loss
    -- pullback on the same indexed family.
    backwardFloorAt : ∀ cutoff →
      commonMassFloor ≤
        Pullback.pullBackGap (terminalGapAt cutoff) (lossesAt cutoff)

open BidiPhysicalTransferGap public

forwardFloorGivesPhysicalPositivity :
  (bidi : BidiPhysicalTransferGap) → ∀ cutoff →
  0ℚ < physicalGapAt bidi cutoff
forwardFloorGivesPhysicalPositivity bidi cutoff =
  ℚP.<-≤-trans
    (commonMassFloorPositive bidi)
    (forwardFloorAt bidi cutoff)

backwardFloorGivesPullbackPositivity :
  (bidi : BidiPhysicalTransferGap) → ∀ cutoff →
  0ℚ < Pullback.pullBackGap
    (terminalGapAt bidi cutoff) (lossesAt bidi cutoff)
backwardFloorGivesPullbackPositivity bidi cutoff =
  ℚP.<-≤-trans
    (commonMassFloorPositive bidi)
    (backwardFloorAt bidi cutoff)

-- The existing transfer-chain theorem is the backward-to-physical bridge.
-- Keeping this theorem separate makes the direction visible in the bidi
-- diagram and prevents a forward certificate from being mistaken for it.
backwardPullbackBelowPhysical :
  (bidi : BidiPhysicalTransferGap) → ∀ cutoff →
  Pullback.pullBackGap (terminalGapAt bidi cutoff) (lossesAt bidi cutoff)
  ≤ physicalGapAt bidi cutoff
backwardPullbackBelowPhysical bidi cutoff =
  Pullback.pullBackGapBelowFine (transferChainAt bidi cutoff)

-- The route-neutral object can feed the existing master directly through its
-- forward field.  This is the common consumer for all physical producers.
bidiToPhysicalTransferGap :
  BidiPhysicalTransferGap → Master.CutoffUniformPhysicalTransferGap
bidiToPhysicalTransferGap bidi = record
  { Master.CutoffUniformPhysicalTransferGap.physicalGapAt =
      physicalGapAt bidi
  ; Master.CutoffUniformPhysicalTransferGap.massFloor =
      commonMassFloor bidi
  ; Master.CutoffUniformPhysicalTransferGap.massFloorPositive =
      commonMassFloorPositive bidi
  ; Master.CutoffUniformPhysicalTransferGap.massFloorBelowEveryCutoff =
      forwardFloorAt bidi
  }

-- The same object can also be viewed as the older pullback-family surface.
-- This is an adapter, not a second producer and not a new physical premise.
bidiToPullbackFamily :
  BidiPhysicalTransferGap → Master.UniformGapPullbackFamily
bidiToPullbackFamily bidi = record
  { Master.UniformGapPullbackFamily.terminalGapAt = terminalGapAt bidi
  ; Master.UniformGapPullbackFamily.lossesAt = lossesAt bidi
  ; Master.UniformGapPullbackFamily.physicalGapAt = physicalGapAt bidi
  ; Master.UniformGapPullbackFamily.transferChainAt = transferChainAt bidi
  ; Master.UniformGapPullbackFamily.strictLossBudgetAt = strictLossBudgetAt bidi
  ; Master.UniformGapPullbackFamily.commonMassFloor = commonMassFloor bidi
  ; Master.UniformGapPullbackFamily.commonMassFloorPositive =
      commonMassFloorPositive bidi
  ; Master.UniformGapPullbackFamily.commonFloorBelowPulledBackGap =
      backwardFloorAt bidi
  }

-- Both projections produce the same common floor and the same physical
-- family.  This is the formal bidi identity used by downstream consumers.
bidiProjectionsShareFloor :
  (bidi : BidiPhysicalTransferGap) →
  Master.CutoffUniformPhysicalTransferGap.massFloor
    (bidiToPhysicalTransferGap bidi)
  ≡ Master.UniformGapPullbackFamily.commonMassFloor
    (bidiToPullbackFamily bidi)
bidiProjectionsShareFloor bidi = refl

------------------------------------------------------------------------
-- Existing terminal-minus-loss route, welded without changing objects.
------------------------------------------------------------------------

-- The terminal-minus-loss owner uses a scalar total loss, while the
-- pullback owner uses the literal list of step losses.  The equality below is
-- the exact missing same-object weld.  It is stronger than saying that both
-- routes are positive: it identifies their numerical lower-bound objects.
record TerminalMinusLossBidiInput : Set₁ where
  field
    terminalMinusLoss : Terminal.UniformTerminalMinusLossBudget
    lossesAt : Nat → List ℚ

    transferChainAt : ∀ cutoff →
      Pullback.GapTransferChain
        (Terminal.physicalGapAt terminalMinusLoss cutoff)
        (lossesAt cutoff)
        (Terminal.terminalGapAt terminalMinusLoss cutoff)

    strictLossBudgetAt : ∀ cutoff →
      Pullback.discountedLossBudgetStrictlyAdmissible
        (Terminal.terminalGapAt terminalMinusLoss cutoff)
        (lossesAt cutoff)

    -- Same terminal scale, same physical gap, and the exact loss encoding.
    -- This is the closed-form scalar identity, not an opaque positivity
    -- assumption.  The first term pays the loss of terminal-gap scaling; the
    -- second is the existing discounted list budget.
    totalLossMatchesClosedForm : ∀ cutoff →
      Terminal.totalLossAt terminalMinusLoss cutoff
      ≡ (1ℚ - Pullback.discountFactor
          (Pullback.listLength (lossesAt cutoff)))
          * Terminal.terminalGapAt terminalMinusLoss cutoff
        + Pullback.discountedLossBudget (lossesAt cutoff)

open TerminalMinusLossBidiInput public

pullbackMatchesTerminalMinusLoss :
  (data : TerminalMinusLossBidiInput) → ∀ cutoff →
      Terminal.terminalGapAt terminalMinusLoss cutoff
        - Terminal.totalLossAt terminalMinusLoss cutoff
      ≡ Pullback.pullBackGap
        (Terminal.terminalGapAt terminalMinusLoss cutoff)
        (lossesAt cutoff)
pullbackMatchesTerminalMinusLoss data cutoff
  rewrite
    Pullback.pullBackGapClosedForm
      (Terminal.terminalGapAt (terminalMinusLoss data) cutoff)
      (lossesAt data cutoff)
  rewrite totalLossMatchesClosedForm data cutoff
  = ℚRing.solve-∀
      (Terminal.terminalGapAt (terminalMinusLoss data) cutoff)
      (Pullback.discountFactor (Pullback.listLength (lossesAt data cutoff)))
      (Pullback.discountedLossBudget (lossesAt data cutoff))

terminalMinusLossBidi :
  TerminalMinusLossBidiInput → BidiPhysicalTransferGap
terminalMinusLossBidi data = record
  { terminalGapAt = Terminal.terminalGapAt (terminalMinusLoss data)
  ; lossesAt = lossesAt data
  ; physicalGapAt = Terminal.physicalGapAt (terminalMinusLoss data)
  ; transferChainAt = transferChainAt data
  ; strictLossBudgetAt = strictLossBudgetAt data
  ; commonMassFloor = Terminal.commonMassFloor (terminalMinusLoss data)
  ; commonMassFloorPositive =
      Terminal.commonMassFloorPositive (terminalMinusLoss data)
  ; forwardFloorAt = λ cutoff →
      ℚP.≤-trans
        (Terminal.commonFloorBelowPulledBack
          (terminalMinusLoss data) cutoff)
        (Terminal.pulledBackGapBelowPhysical
          (terminalMinusLoss data) cutoff)
  ; backwardFloorAt = λ cutoff →
      subst
        (λ right →
          Terminal.commonMassFloor (terminalMinusLoss data) ≤ right)
        (pullbackMatchesTerminalMinusLoss data cutoff)
        (Terminal.commonFloorBelowPulledBack
          (terminalMinusLoss data) cutoff)
  }

-- This adapter is the exact route-level consequence: if the existing
-- terminal-minus-loss theorem and the scalar/list identity are inhabited, the
-- shared bidi intermediate is inhabited without a CSK10-specific premise.
terminalMinusLossBidiToMaster :
  TerminalMinusLossBidiInput → Master.CutoffUniformPhysicalTransferGap
terminalMinusLossBidiToMaster data =
  bidiToPhysicalTransferGap (terminalMinusLossBidi data)

terminalMinusLossBidiToPullback :
  TerminalMinusLossBidiInput → Master.UniformGapPullbackFamily
terminalMinusLossBidiToPullback data =
  bidiToPullbackFamily (terminalMinusLossBidi data)

------------------------------------------------------------------------
-- Direct four-step P33 producer for the same bidi middle.
------------------------------------------------------------------------

fourStepLosses :
  (loss0 loss1 loss2 loss3 : ℚ) → List ℚ
fourStepLosses loss0 loss1 loss2 loss3 =
  loss0 ∷ loss1 ∷ loss2 ∷ loss3 ∷ []

record P33FourStepBidiFamily : Set₁ where
  field
    fineGap : Nat → ℚ
    loss0 loss1 loss2 loss3 : Nat → ℚ
    margin : ℚ
    marginPositive : 0ℚ < margin

    marginBudgetAt : ∀ cutoff →
      Margin.FourStepPhysicalPositiveMarginBudget
        margin
        (loss0 cutoff)
        (loss1 cutoff)
        (loss2 cutoff)
        (loss3 cutoff)

    transferChainAt : ∀ cutoff →
      Pullback.GapTransferChain
        (fineGap cutoff)
        (fourStepLosses
          (loss0 cutoff) (loss1 cutoff)
          (loss2 cutoff) (loss3 cutoff))
        P33.p33PhysicalFloor

open P33FourStepBidiFamily public

fourStepStrictBudgetFromPositiveMargin :
  ∀ margin loss0 loss1 loss2 loss3 →
  0ℚ < margin →
  Margin.FourStepPhysicalPositiveMarginBudget
    margin loss0 loss1 loss2 loss3 →
  Pullback.discountedLossBudget
    (fourStepLosses loss0 loss1 loss2 loss3)
  < Pullback.discountFactor
      (Pullback.listLength (fourStepLosses loss0 loss1 loss2 loss3))
      * P33.p33PhysicalFloor
fourStepStrictBudgetFromPositiveMargin
    margin loss0 loss1 loss2 loss3 marginPositive budget =
  let
    admissible =
      Margin.fourStepPhysicalMarginAdmissible
        margin loss0 loss1 loss2 loss3 budget
    belowSum :
      Pullback.discountedLossBudget
        (fourStepLosses loss0 loss1 loss2 loss3)
      < margin + Pullback.discountedLossBudget
          (fourStepLosses loss0 loss1 loss2 loss3)
    belowSum =
      subst
        (λ right →
          Pullback.discountedLossBudget
            (fourStepLosses loss0 loss1 loss2 loss3) < right)
        (ℚRing.solve-∀ margin
          (Pullback.discountedLossBudget
            (fourStepLosses loss0 loss1 loss2 loss3)))
        (subst
          (λ left → left <
            margin + Pullback.discountedLossBudget
              (fourStepLosses loss0 loss1 loss2 loss3))
          (ℚRing.solve-∀
            (Pullback.discountedLossBudget
              (fourStepLosses loss0 loss1 loss2 loss3)))
          (ℚP.+-monoˡ-<
            (Pullback.discountedLossBudget
              (fourStepLosses loss0 loss1 loss2 loss3))
            marginPositive))
  in
  ℚP.<-≤-trans belowSum admissible

p33FourStepBidi :
  P33FourStepBidiFamily → BidiPhysicalTransferGap
p33FourStepBidi data = record
  { terminalGapAt = λ _ → P33.p33PhysicalFloor
  ; lossesAt = λ cutoff →
      fourStepLosses
        (loss0 data cutoff) (loss1 data cutoff)
        (loss2 data cutoff) (loss3 data cutoff)
  ; physicalGapAt = fineGap data
  ; transferChainAt = transferChainAt data
  ; strictLossBudgetAt = λ cutoff →
      fourStepStrictBudgetFromPositiveMargin
        (margin data)
        (loss0 data cutoff) (loss1 data cutoff)
        (loss2 data cutoff) (loss3 data cutoff)
        (marginPositive data)
        (marginBudgetAt data cutoff)
  ; commonMassFloor = margin data
  ; commonMassFloorPositive = marginPositive data
  ; forwardFloorAt = λ cutoff →
      Margin.fourStepPhysicalMarginBelowFineGap
        (transferChainAt data cutoff)
        (marginBudgetAt data cutoff)
  ; backwardFloorAt = λ cutoff →
      Margin.fourStepPhysicalMarginBelowPullback
        (margin data)
        (loss0 data cutoff) (loss1 data cutoff)
        (loss2 data cutoff) (loss3 data cutoff)
        (marginBudgetAt data cutoff)
  }

p33FourStepBidiToMaster :
  P33FourStepBidiFamily → Master.CutoffUniformPhysicalTransferGap
p33FourStepBidiToMaster data =
  bidiToPhysicalTransferGap (p33FourStepBidi data)

-- Same-source adapter: retain the existing literal Combes--Thomas object and
-- take its transfer chain directly.  The only additional field is the common
-- positive margin; it is not reconstructed from fixed-volume positivity.
record P33TerminalScaleBidiFamily
    (hessian green : Fixed.PhysicalMatrix) : Set₁ where
  field
    fineGap : Nat → ℚ
    loss0 loss1 loss2 loss3 : Nat → ℚ
    terminalData : ∀ cutoff →
      Fixed.TerminalScalePriorityThreeData
        (fineGap cutoff)
        (fourStepLosses
          (loss0 cutoff) (loss1 cutoff)
          (loss2 cutoff) (loss3 cutoff))
        hessian green
    margin : ℚ
    marginPositive : 0ℚ < margin
    marginBudgetAt : ∀ cutoff →
      Margin.FourStepPhysicalPositiveMarginBudget
        margin
        (loss0 cutoff) (loss1 cutoff)
        (loss2 cutoff) (loss3 cutoff)

open P33TerminalScaleBidiFamily public

p33TerminalScaleToFourStepBidiFamily :
  ∀ {hessian green : Fixed.PhysicalMatrix} →
  P33TerminalScaleBidiFamily hessian green →
  P33FourStepBidiFamily
p33TerminalScaleToFourStepBidiFamily data = record
  { fineGap = fineGap data
  ; loss0 = loss0 data
  ; loss1 = loss1 data
  ; loss2 = loss2 data
  ; loss3 = loss3 data
  ; margin = margin data
  ; marginPositive = marginPositive data
  ; marginBudgetAt = marginBudgetAt data
  ; transferChainAt = λ cutoff →
      Fixed.physicalGapTransferChain (terminalData data cutoff)
  }

p33TerminalScaleBidi :
  ∀ {hessian green : Fixed.PhysicalMatrix} →
  P33TerminalScaleBidiFamily hessian green →
  BidiPhysicalTransferGap
p33TerminalScaleBidi data =
  p33FourStepBidi (p33TerminalScaleToFourStepBidiFamily data)

-- Uniformity normal form.  A producer may supply one common weighted-loss
-- ceiling rather than one opaque margin budget per cutoff.  The constructor
-- below performs the quantifier-preserving monotonicity step explicitly.
record P33UniformLossCeilingFamily
    (hessian green : Fixed.PhysicalMatrix) : Set₁ where
  field
    fineGap : Nat → ℚ
    loss0 loss1 loss2 loss3 : Nat → ℚ
    terminalData : ∀ cutoff →
      Fixed.TerminalScalePriorityThreeData
        (fineGap cutoff)
        (fourStepLosses
          (loss0 cutoff) (loss1 cutoff)
          (loss2 cutoff) (loss3 cutoff))
        hessian green
    margin : ℚ
    marginPositive : 0ℚ < margin
    lossCeiling : ℚ
    weightedLossBelowCeiling : ∀ cutoff →
      Fixed.fourStepWeightedLoss
        (loss0 cutoff) (loss1 cutoff)
        (loss2 cutoff) (loss3 cutoff)
      ≤ lossCeiling
    marginPlusCeilingBelowReference :
      margin + lossCeiling ≤ + 1 / 512

open P33UniformLossCeilingFamily public

p33UniformLossCeilingToTerminalScale :
  ∀ {hessian green : Fixed.PhysicalMatrix} →
  P33UniformLossCeilingFamily hessian green →
  P33TerminalScaleBidiFamily hessian green
p33UniformLossCeilingToTerminalScale data = record
  { fineGap = fineGap data
  ; loss0 = loss0 data
  ; loss1 = loss1 data
  ; loss2 = loss2 data
  ; loss3 = loss3 data
  ; terminalData = terminalData data
  ; margin = margin data
  ; marginPositive = marginPositive data
  ; marginBudgetAt = λ cutoff →
      ℚP.≤-trans
        (ℚP.+-mono-≤
          ℚP.≤-refl
          (weightedLossBelowCeiling data cutoff))
        (marginPlusCeilingBelowReference data)
  }

p33UniformLossCeilingBidi :
  ∀ {hessian green : Fixed.PhysicalMatrix} →
  P33UniformLossCeilingFamily hessian green →
  BidiPhysicalTransferGap
p33UniformLossCeilingBidi data =
  p33TerminalScaleBidi
    (p33UniformLossCeilingToTerminalScale data)

------------------------------------------------------------------------
-- Exact negative control: terminal coercivity is not the RG loss budget.
------------------------------------------------------------------------

-- The already-paid terminal Wilson-plus-gauge defect is larger than the
-- four-step pullback reference.  It therefore cannot be inserted as the
-- accumulated RG loss ceiling, even before a positive common margin is paid.
terminalBudgetExceedsFourStepReference :
  (+ 1 / 512) < Budget.sharpWilsonGaugeBudget
terminalBudgetExceedsFourStepReference = ℚRing.solve []

terminalBudgetLeavesNoPositiveFourStepMargin :
  ∀ margin →
  0ℚ < margin →
  ¬ (margin + Budget.sharpWilsonGaugeBudget ≤ (+ 1 / 512))
terminalBudgetLeavesNoPositiveFourStepMargin margin marginPositive budget =
  ℚP.<-irrefl (+ 1 / 512)
    (ℚP.<-≤-trans
      terminalBudgetExceedsFourStepReference
      (ℚP.<-≤-trans
        (subst
          (λ right →
            Budget.sharpWilsonGaugeBudget < right)
          (ℚRing.solve-∀ margin Budget.sharpWilsonGaugeBudget)
          (ℚP.+-monoˡ-<
            Budget.sharpWilsonGaugeBudget marginPositive))
        budget))

------------------------------------------------------------------------
-- Generic four-step transfer route (no fixed P33 terminal constant).
------------------------------------------------------------------------

-- This is the direct Schur/Feshbach entry point.  Each step is attached to
-- the same indexed gap chain; no terminal coercivity budget is smuggled into
-- the scale-transfer losses.
record FourStepTransferBidiFamily : Set₁ where
  field
    terminalGap : ℚ
    fineGap gap1 gap2 gap3 : Nat → ℚ
    loss0 loss1 loss2 loss3 : Nat → ℚ

    step0 : ∀ cutoff →
      Pullback.GapTransferStep
        (fineGap cutoff) (gap1 cutoff) (loss0 cutoff)
    step1 : ∀ cutoff →
      Pullback.GapTransferStep
        (gap1 cutoff) (gap2 cutoff) (loss1 cutoff)
    step2 : ∀ cutoff →
      Pullback.GapTransferStep
        (gap2 cutoff) (gap3 cutoff) (loss2 cutoff)
    step3 : ∀ cutoff →
      Pullback.GapTransferStep
        (gap3 cutoff) terminalGap (loss3 cutoff)

    margin : ℚ
    marginPositive : 0ℚ < margin
    marginBudgetAt : ∀ cutoff →
      Margin.marginBudgetAdmissible
        terminalGap
        (fourStepLosses
          (loss0 cutoff) (loss1 cutoff)
          (loss2 cutoff) (loss3 cutoff))
        margin

open FourStepTransferBidiFamily public

fourStepTransferChain :
  (data : FourStepTransferBidiFamily) → Nat →
  Pullback.GapTransferChain
    (fineGap data cutoff)
    (fourStepLosses
      (loss0 data cutoff) (loss1 data cutoff)
      (loss2 data cutoff) (loss3 data cutoff))
    (terminalGap data)
fourStepTransferChain data cutoff =
  Pullback.step
    (step0 data cutoff)
    (Pullback.step
      (step1 data cutoff)
      (Pullback.step
        (step2 data cutoff)
        (Pullback.step
          (step3 data cutoff)
          (Pullback.terminal (terminalGap data))))

fourStepStrictBudgetGeneric :
  ∀ terminalGap losses margin →
  0ℚ < margin →
  Margin.marginBudgetAdmissible terminalGap losses margin →
  Pullback.discountedLossBudget losses
  < Pullback.discountFactor (Pullback.listLength losses) * terminalGap
fourStepStrictBudgetGeneric terminalGap losses margin marginPositive budget =
  let
    discounted = Pullback.discountedLossBudget losses
    reference = Pullback.discountFactor (Pullback.listLength losses) * terminalGap
    belowSum : discounted < margin + discounted
    belowSum =
      subst
        (λ right → discounted < right)
        (ℚRing.solve-∀ margin discounted)
        (subst
          (λ left → left < margin + discounted)
          (ℚRing.solve-∀ discounted)
          (ℚP.+-monoˡ-< discounted marginPositive))
  in
  ℚP.<-≤-trans belowSum budget

fourStepTransferBidi :
  FourStepTransferBidiFamily → BidiPhysicalTransferGap
fourStepTransferBidi data = record
  { terminalGapAt = λ _ → terminalGap data
  ; lossesAt = λ cutoff →
      fourStepLosses
        (loss0 data cutoff) (loss1 data cutoff)
        (loss2 data cutoff) (loss3 data cutoff)
  ; physicalGapAt = fineGap data
  ; transferChainAt = fourStepTransferChain data
  ; strictLossBudgetAt = λ cutoff →
      fourStepStrictBudgetGeneric
        (terminalGap data)
        (fourStepLosses
          (loss0 data cutoff) (loss1 data cutoff)
          (loss2 data cutoff) (loss3 data cutoff))
        (margin data)
        (marginPositive data)
        (marginBudgetAt data cutoff)
  ; commonMassFloor = margin data
  ; commonMassFloorPositive = marginPositive data
  ; forwardFloorAt = λ cutoff →
      Margin.admissibleMarginBelowFineGap
        (fourStepTransferChain data cutoff)
        (marginBudgetAt data cutoff)
  ; backwardFloorAt = λ cutoff →
      Margin.admissibleMarginBelowPullback
        (terminalGap data)
        (fourStepLosses
          (loss0 data cutoff) (loss1 data cutoff)
          (loss2 data cutoff) (loss3 data cutoff))
        (margin data)
        (marginBudgetAt data cutoff)
  }

------------------------------------------------------------------------
-- Same-object direct Schur/Feshbach entry into the generic route.
------------------------------------------------------------------------

-- The four steps below are evaluated on the literal transfer maps carried by
-- Direct.DirectTransferSchurGapStep. The three equalities identify adjacent
-- coarse/fine gap values, and the last one identifies the terminal value.
-- They prevent a Schur estimate for one operator family being relabelled as
-- a transfer-gap estimate for another family.
record DirectFourStepTransferBidiFamily : Set₁ where
  field
    Fine0 Fine1 Fine2 Fine3 Fine4 : Nat → Set
    terminalGap : ℚ

    step0 : ∀ cutoff →
      Direct.DirectTransferSchurGapStep
        (Fine0 cutoff) (Fine1 cutoff)
    step1 : ∀ cutoff →
      Direct.DirectTransferSchurGapStep
        (Fine1 cutoff) (Fine2 cutoff)
    step2 : ∀ cutoff →
      Direct.DirectTransferSchurGapStep
        (Fine2 cutoff) (Fine3 cutoff)
    step3 : ∀ cutoff →
      Direct.DirectTransferSchurGapStep
        (Fine3 cutoff) (Fine4 cutoff)

    gap01 : ∀ cutoff →
      Direct.namedCoarseTransferGap (step0 cutoff)
      ≡ Direct.namedFineTransferGap (step1 cutoff)
    gap12 : ∀ cutoff →
      Direct.namedCoarseTransferGap (step1 cutoff)
      ≡ Direct.namedFineTransferGap (step2 cutoff)
    gap23 : ∀ cutoff →
      Direct.namedCoarseTransferGap (step2 cutoff)
      ≡ Direct.namedFineTransferGap (step3 cutoff)
    terminalMatches : ∀ cutoff →
      Direct.namedCoarseTransferGap (step3 cutoff)
      ≡ terminalGap

    margin : ℚ
    marginPositive : 0ℚ < margin
    marginBudgetAt : ∀ cutoff →
      Margin.marginBudgetAdmissible
        terminalGap
        (fourStepLosses
          (Direct.couplingLoss (step0 cutoff)
            + Direct.remainderLoss (step0 cutoff))
          (Direct.couplingLoss (step1 cutoff)
            + Direct.remainderLoss (step1 cutoff))
          (Direct.couplingLoss (step2 cutoff)
            + Direct.remainderLoss (step2 cutoff))
          (Direct.couplingLoss (step3 cutoff)
            + Direct.remainderLoss (step3 cutoff)))
        margin

open DirectFourStepTransferBidiFamily public

directStepAsGapTransfer :
  ∀ {Fine Coarse : Set} →
  (step : Direct.DirectTransferSchurGapStep Fine Coarse) →
  Pullback.GapTransferStep
    (Direct.namedFineTransferGap step)
    (Direct.namedCoarseTransferGap step)
    (Direct.couplingLoss step + Direct.remainderLoss step)
directStepAsGapTransfer step =
  Schur.splitStepAsGapTransferStep
    (Direct.schurEstimateOnNamedTransfers step)

directFourStepToGeneric :
  DirectFourStepTransferBidiFamily → FourStepTransferBidiFamily
directFourStepToGeneric data = record
  { terminalGap = terminalGap data
  ; fineGap = λ cutoff →
      Direct.namedFineTransferGap (step0 data cutoff)
  ; gap1 = λ cutoff →
      Direct.namedCoarseTransferGap (step0 data cutoff)
  ; gap2 = λ cutoff →
      Direct.namedCoarseTransferGap (step1 data cutoff)
  ; gap3 = λ cutoff →
      Direct.namedCoarseTransferGap (step2 data cutoff)
  ; loss0 = λ cutoff →
      Direct.couplingLoss (step0 data cutoff)
      + Direct.remainderLoss (step0 data cutoff)
  ; loss1 = λ cutoff →
      Direct.couplingLoss (step1 data cutoff)
      + Direct.remainderLoss (step1 data cutoff)
  ; loss2 = λ cutoff →
      Direct.couplingLoss (step2 data cutoff)
      + Direct.remainderLoss (step2 data cutoff)
  ; loss3 = λ cutoff →
      Direct.couplingLoss (step3 data cutoff)
      + Direct.remainderLoss (step3 data cutoff)
  ; step0 = λ cutoff → directStepAsGapTransfer (step0 data cutoff)
  ; step1 = λ cutoff →
      subst
        (λ fine →
          Pullback.GapTransferStep
            fine
            (Direct.namedCoarseTransferGap (step1 data cutoff))
            (Direct.couplingLoss (step1 data cutoff)
              + Direct.remainderLoss (step1 data cutoff)))
        (sym (gap01 data cutoff))
        (directStepAsGapTransfer (step1 data cutoff))
  ; step2 = λ cutoff →
      subst
        (λ fine →
          Pullback.GapTransferStep
            fine
            (Direct.namedCoarseTransferGap (step2 data cutoff))
            (Direct.couplingLoss (step2 data cutoff)
              + Direct.remainderLoss (step2 data cutoff)))
        (sym (gap12 data cutoff))
        (directStepAsGapTransfer (step2 data cutoff))
  ; step3 = λ cutoff →
      subst
        (λ fine →
          Pullback.GapTransferStep
            fine
            (terminalGap data)
            (Direct.couplingLoss (step3 data cutoff)
              + Direct.remainderLoss (step3 data cutoff)))
        (sym (gap23 data cutoff))
        (subst
          (λ coarse →
            Pullback.GapTransferStep
              (Direct.namedFineTransferGap (step3 data cutoff))
              coarse
              (Direct.couplingLoss (step3 data cutoff)
                + Direct.remainderLoss (step3 data cutoff)))
          (terminalMatches data cutoff)
          (directStepAsGapTransfer (step3 data cutoff)))
  ; margin = margin data
  ; marginPositive = marginPositive data
  ; marginBudgetAt = marginBudgetAt data
  }

directFourStepTransferBidi :
  DirectFourStepTransferBidiFamily → BidiPhysicalTransferGap
directFourStepTransferBidi data =
  fourStepTransferBidi (directFourStepToGeneric data)

------------------------------------------------------------------------
-- Literal M+epsilon relative-margin compiler.
------------------------------------------------------------------------

-- This is the exact algebraic boundary for the remaining L5.b/L5.c input.
-- D is the marked normalization on the actual witness, response is the
-- signed physical response on that same witness, and every residual remains
-- named until residualIdentity is supplied. No re-normalized surrogate is
-- accepted here.
record SameWitnessSignedMarginFamily : Set₁ where
  field
    markedNormalizationAt signedResponseAt : Nat → ℚ
    MAt epsilonAt : Nat → ℚ
    epsilonNonnegativeAt : ∀ cutoff → 0ℚ ≤ epsilonAt cutoff
    literalNormalizationAt : ∀ cutoff →
      markedNormalizationAt cutoff ≡ MAt cutoff + epsilonAt cutoff
    commonNormalizationFloor grossMargin residualRate : ℚ

    movingMarkResidualAt normalizationResidualAt : Nat → ℚ
    collectiveResidualAt orderedLimitResidualAt : Nat → ℚ
    residualAt : Nat → ℚ
    residualIdentity : ∀ cutoff →
      residualAt cutoff
      ≡ movingMarkResidualAt cutoff
        + normalizationResidualAt cutoff
        + collectiveResidualAt cutoff
        + orderedLimitResidualAt cutoff

    grossMarginPositive : 0ℚ < grossMargin
    residualRateBelowGross : residualRate < grossMargin
    commonNormalizationFloorPositive :
      0ℚ < commonNormalizationFloor
    commonNormalizationFloorAt : ∀ cutoff →
      commonNormalizationFloor ≤ markedNormalizationAt cutoff

    residualBudgetAt : ∀ cutoff →
      residualAt cutoff
      ≤ residualRate * markedNormalizationAt cutoff

    -- The only remaining physical input is the same-witness Gram certificate:
    -- this is the literal mᵀ C† m quantity, not a re-normalized surrogate.
    effectiveCostAt : Nat → ℚ
    featureReserveAt : ∀ cutoff →
      grossMargin * markedNormalizationAt cutoff
        - residualAt cutoff
      ≤ effectiveCostAt cutoff

    -- The existing backward-compatible receiver compares that same cost to E.
    responseReceiverAt : ∀ cutoff →
      effectiveCostAt cutoff ≤ signedResponseAt cutoff

-- GB3 route-specific producer contract.  The dual construction on the
-- original overlap law supplies the two right-hand inequalities below:
-- literal Gram cost ≤ conditional dual norm² ≤ physical response.  It does
-- not supply the left-hand visibility estimate.  Keeping all three links
-- named prevents a response bound from being mistaken for the physical
-- reserve itself.
record GB3SameWitnessVisibilityFamily : Set₁ where
  field
    markedNormalizationAt signedResponseAt : Nat → ℚ
    MAt epsilonAt : Nat → ℚ
    epsilonNonnegativeAt : ∀ cutoff → 0ℚ ≤ epsilonAt cutoff
    literalNormalizationAt : ∀ cutoff →
      markedNormalizationAt cutoff ≡ MAt cutoff + epsilonAt cutoff
    commonNormalizationFloor grossMargin residualRate : ℚ

    movingMarkResidualAt normalizationResidualAt : Nat → ℚ
    collectiveResidualAt orderedLimitResidualAt : Nat → ℚ
    residualAt : Nat → ℚ
    residualIdentity : ∀ cutoff →
      residualAt cutoff
      ≡ movingMarkResidualAt cutoff
        + normalizationResidualAt cutoff
        + collectiveResidualAt cutoff
        + orderedLimitResidualAt cutoff

    grossMarginPositive : 0ℚ < grossMargin
    residualRateBelowGross : residualRate < grossMargin
    commonNormalizationFloorPositive :
      0ℚ < commonNormalizationFloor
    commonNormalizationFloorAt : ∀ cutoff →
      commonNormalizationFloor ≤ markedNormalizationAt cutoff

    residualBudgetAt : ∀ cutoff →
      residualAt cutoff
      ≤ residualRate * markedNormalizationAt cutoff

    -- This is the actual forward physical input on the same witness.
    gramQuadraticAt : Nat → ℚ
    gramVisibilityAt : ∀ cutoff →
      grossMargin * markedNormalizationAt cutoff
        - residualAt cutoff
      ≤ gramQuadraticAt cutoff

    -- These are the existing GB3 dual and receiver links.
    conditionalDualNormSqAt : Nat → ℚ
    gramToConditionalDualAt : ∀ cutoff →
      gramQuadraticAt cutoff ≤ conditionalDualNormSqAt cutoff
    conditionalDualToResponseAt : ∀ cutoff →
      conditionalDualNormSqAt cutoff ≤ signedResponseAt cutoff

------------------------------------------------------------------------
-- Geometric dual producer normal form.
------------------------------------------------------------------------

-- A geometric route need not manufacture the pseudoinverse entry directly.
-- It may provide one dual vector on the SAME marked witness.  The pairing is
-- the physical signal, dualCost is the squared projected cost, and
-- dualNormSq is the admissible cost budget.  The three inequalities below
-- are deliberately exposed separately: the first is the physical geometric
-- construction, the second is the common Cauchy/Gram comparison, and the
-- third identifies the resulting cost with the literal GB3 Gram object.
-- This is a producer contract, not a claim that the Wilson witness already
-- supplies such a vector.
record GeometricDualVisibilityInput : Set₁ where
  field
    base : GB3SameWitnessVisibilityFamily
    dualPairingAt dualCostAt dualNormSqAt : Nat → ℚ

    dualPairingNonnegativeAt : ∀ cutoff → 0ℚ ≤ dualPairingAt cutoff
    dualCostNonnegativeAt : ∀ cutoff → 0ℚ ≤ dualCostAt cutoff
    dualNormSqNonnegativeAt : ∀ cutoff → 0ℚ ≤ dualNormSqAt cutoff

    -- Physical hyperfabric obligation: the dual pairing sees the literal
    -- M+epsilon reserve, with all moving-mark residuals already retained.
    dualPairingSeesReserveAt : ∀ cutoff →
      GB3SameWitnessVisibilityFamily.grossMargin base
        * GB3SameWitnessVisibilityFamily.markedNormalizationAt base cutoff
        - GB3SameWitnessVisibilityFamily.residualAt base cutoff
      ≤ dualPairingAt cutoff

    -- Exact finite-dimensional Cauchy/Gram inequality for this witness.
    dualPairingCauchyAt : ∀ cutoff →
      dualPairingAt cutoff * dualPairingAt cutoff
      ≤ dualCostAt cutoff * dualNormSqAt cutoff

    -- The scalar consequence must be supplied by the actual D/K scaling
    -- (or proved from the preceding three fields in a route owner).
    dualReserveToCostAt : ∀ cutoff →
      GB3SameWitnessVisibilityFamily.grossMargin base
        * GB3SameWitnessVisibilityFamily.markedNormalizationAt base cutoff
        - GB3SameWitnessVisibilityFamily.residualAt base cutoff
      ≤ dualCostAt cutoff

    -- Physical cost budget and same-object identification with the Gram.
    dualNormSqBudgetAt : ∀ cutoff →
      dualNormSqAt cutoff
      ≤ GB3SameWitnessVisibilityFamily.commonNormalizationFloor base

    -- Relative form required by the physical P0 weld.  An absolute bound by
    -- the common floor is not enough when the marked normalization D tends
    -- to zero along a hypothetical slow witness.  WT9/OD3 instantiate this
    -- with the squared norm of the projected overlap test and D equal to the
    -- literal M+epsilon normalization.
    dualNormSqRelativeRate : ℚ
    dualNormSqRelativeRatePositive : 0ℚ < dualNormSqRelativeRate
    dualNormSqRelativeAt : ∀ cutoff →
      dualNormSqAt cutoff
      ≤ dualNormSqRelativeRate
        * GB3SameWitnessVisibilityFamily.markedNormalizationAt base cutoff

    dualCostToGramAt : ∀ cutoff →
      dualCostAt cutoff
      ≤ GB3SameWitnessVisibilityFamily.gramQuadraticAt base cutoff

open GeometricDualVisibilityInput public

-- The route-specific producer must still discharge this scalar consequence
-- with its actual positive D/K scaling.  Keeping it named prevents the
-- Cauchy identity from being mistaken for the physical lower bound.
geometricDualReserveAt : GeometricDualVisibilityInput → Nat → ℚ
geometricDualReserveAt data cutoff =
  let
    baseData = base data
  in
  (GB3SameWitnessVisibilityFamily.grossMargin baseData
    * GB3SameWitnessVisibilityFamily.markedNormalizationAt baseData cutoff
    - GB3SameWitnessVisibilityFamily.residualAt baseData cutoff)

geometricDualToVisibility :
  GeometricDualVisibilityInput → GB3SameWitnessVisibilityFamily
geometricDualToVisibility data =
  let baseData = base data
  in record
  { markedNormalizationAt =
      GB3SameWitnessVisibilityFamily.markedNormalizationAt baseData
  ; signedResponseAt =
      GB3SameWitnessVisibilityFamily.signedResponseAt baseData
  ; MAt = GB3SameWitnessVisibilityFamily.MAt baseData
  ; epsilonAt = GB3SameWitnessVisibilityFamily.epsilonAt baseData
  ; epsilonNonnegativeAt =
      GB3SameWitnessVisibilityFamily.epsilonNonnegativeAt baseData
  ; literalNormalizationAt =
      GB3SameWitnessVisibilityFamily.literalNormalizationAt baseData
  ; commonNormalizationFloor =
      GB3SameWitnessVisibilityFamily.commonNormalizationFloor baseData
  ; grossMargin = GB3SameWitnessVisibilityFamily.grossMargin baseData
  ; residualRate = GB3SameWitnessVisibilityFamily.residualRate baseData
  ; movingMarkResidualAt =
      GB3SameWitnessVisibilityFamily.movingMarkResidualAt baseData
  ; normalizationResidualAt =
      GB3SameWitnessVisibilityFamily.normalizationResidualAt baseData
  ; collectiveResidualAt =
      GB3SameWitnessVisibilityFamily.collectiveResidualAt baseData
  ; orderedLimitResidualAt =
      GB3SameWitnessVisibilityFamily.orderedLimitResidualAt baseData
  ; residualAt = GB3SameWitnessVisibilityFamily.residualAt baseData
  ; residualIdentity = GB3SameWitnessVisibilityFamily.residualIdentity baseData
  ; grossMarginPositive =
      GB3SameWitnessVisibilityFamily.grossMarginPositive baseData
  ; residualRateBelowGross =
      GB3SameWitnessVisibilityFamily.residualRateBelowGross baseData
  ; commonNormalizationFloorPositive =
      GB3SameWitnessVisibilityFamily.commonNormalizationFloorPositive baseData
  ; commonNormalizationFloorAt =
      GB3SameWitnessVisibilityFamily.commonNormalizationFloorAt baseData
  ; residualBudgetAt = GB3SameWitnessVisibilityFamily.residualBudgetAt baseData
  ; gramQuadraticAt = dualCostAt data
  ; gramVisibilityAt = λ cutoff →
      ℚP.≤-trans
        (dualReserveToCostAt data cutoff)
        (dualCostToGramAt data cutoff)
  ; conditionalDualNormSqAt =
      GB3SameWitnessVisibilityFamily.conditionalDualNormSqAt baseData
  ; gramToConditionalDualAt =
      GB3SameWitnessVisibilityFamily.gramToConditionalDualAt baseData
  ; conditionalDualToResponseAt =
      GB3SameWitnessVisibilityFamily.conditionalDualToResponseAt baseData
  }

gb3VisibilityToSignedMargin :
  GB3SameWitnessVisibilityFamily → SameWitnessSignedMarginFamily
gb3VisibilityToSignedMargin data =
  record
  { markedNormalizationAt =
      GB3SameWitnessVisibilityFamily.markedNormalizationAt data
  ; signedResponseAt = GB3SameWitnessVisibilityFamily.signedResponseAt data
  ; MAt = GB3SameWitnessVisibilityFamily.MAt data
  ; epsilonAt = GB3SameWitnessVisibilityFamily.epsilonAt data
  ; epsilonNonnegativeAt =
      GB3SameWitnessVisibilityFamily.epsilonNonnegativeAt data
  ; literalNormalizationAt =
      GB3SameWitnessVisibilityFamily.literalNormalizationAt data
  ; commonNormalizationFloor =
      GB3SameWitnessVisibilityFamily.commonNormalizationFloor data
  ; grossMargin = GB3SameWitnessVisibilityFamily.grossMargin data
  ; residualRate = GB3SameWitnessVisibilityFamily.residualRate data
  ; movingMarkResidualAt =
      GB3SameWitnessVisibilityFamily.movingMarkResidualAt data
  ; normalizationResidualAt =
      GB3SameWitnessVisibilityFamily.normalizationResidualAt data
  ; collectiveResidualAt =
      GB3SameWitnessVisibilityFamily.collectiveResidualAt data
  ; orderedLimitResidualAt =
      GB3SameWitnessVisibilityFamily.orderedLimitResidualAt data
  ; residualAt = GB3SameWitnessVisibilityFamily.residualAt data
  ; residualIdentity =
      GB3SameWitnessVisibilityFamily.residualIdentity data
  ; grossMarginPositive =
      GB3SameWitnessVisibilityFamily.grossMarginPositive data
  ; residualRateBelowGross =
      GB3SameWitnessVisibilityFamily.residualRateBelowGross data
  ; commonNormalizationFloorPositive =
      GB3SameWitnessVisibilityFamily.commonNormalizationFloorPositive data
  ; commonNormalizationFloorAt =
      GB3SameWitnessVisibilityFamily.commonNormalizationFloorAt data
  ; residualBudgetAt = GB3SameWitnessVisibilityFamily.residualBudgetAt data
  ; effectiveCostAt = GB3SameWitnessVisibilityFamily.gramQuadraticAt data
  ; featureReserveAt = GB3SameWitnessVisibilityFamily.gramVisibilityAt data
  ; responseReceiverAt = λ cutoff →
      ℚP.≤-trans
        (GB3SameWitnessVisibilityFamily.gramToConditionalDualAt
          data cutoff)
        (GB3SameWitnessVisibilityFamily.conditionalDualToResponseAt
          data cutoff)
  }

open SameWitnessSignedMarginFamily public

sameWitnessMarginDifferencePositive :
  ∀ {data : SameWitnessSignedMarginFamily} →
  0ℚ < grossMargin data - residualRate data
sameWitnessMarginDifferencePositive {data} =
  SZZ.differencePositive
    (grossMargin data)
    (residualRate data)
    (residualRateBelowGross data)

sameWitnessCommonFloor :
  SameWitnessSignedMarginFamily → ℚ
sameWitnessCommonFloor data =
  (grossMargin data - residualRate data)
  * commonNormalizationFloor data

sameWitnessCommonFloorPositive :
  ∀ data → 0ℚ < sameWitnessCommonFloor data
sameWitnessCommonFloorPositive data =
  let
    instance
      floorPositive : Positive (commonNormalizationFloor data)
      floorPositive = commonNormalizationFloorPositive data
      differencePositive : Positive
        (grossMargin data - residualRate data)
      differencePositive =
        sameWitnessMarginDifferencePositive {data = data}
  in
  let
    positiveProduct :
      commonNormalizationFloor data * 0ℚ
      < commonNormalizationFloor data
        * (grossMargin data - residualRate data)
    positiveProduct =
      ℚP.*-monoʳ-<-pos
        (commonNormalizationFloor data)
        (sameWitnessMarginDifferencePositive {data = data})
  in
  subst
    (λ product → 0ℚ < product)
    (ℚRing.solve-∀
      (grossMargin data)
      (residualRate data)
      (commonNormalizationFloor data))
    positiveProduct

sameWitnessCommonFloorToReserve :
  ∀ {data : SameWitnessSignedMarginFamily} cutoff →
  sameWitnessCommonFloor data
  ≤ grossMargin data * markedNormalizationAt data cutoff
    - residualAt data cutoff
sameWitnessCommonFloorToReserve {data} cutoff =
  let
    coefficient = grossMargin data - residualRate data
    coefficientNonnegative : 0ℚ ≤ coefficient
    coefficientNonnegative =
      ℚP.<⇒≤ (sameWitnessMarginDifferencePositive {data = data})

    instance
      coefficientNN : NonNegative coefficient
      coefficientNN = ℚ.nonNegative coefficientNonnegative

    scaledNormalization :
      coefficient * commonNormalizationFloor data
      ≤ coefficient * markedNormalizationAt data cutoff
    scaledNormalization =
      ℚP.*-monoˡ-≤-nonNeg
        coefficient
        (commonNormalizationFloorAt data cutoff)

    residualLower :
      - (residualRate data * markedNormalizationAt data cutoff)
      ≤ - residualAt data cutoff
    residualLower =
      ℚP.neg-antimono-≤ (residualBudgetAt data cutoff)

    responseLower :
      grossMargin data * markedNormalizationAt data cutoff
        - residualRate data * markedNormalizationAt data cutoff
      ≤ grossMargin data * markedNormalizationAt data cutoff
        - residualAt data cutoff
    responseLower =
      subst
        (λ lower →
          grossMargin data * markedNormalizationAt data cutoff
            + lower
          ≤ grossMargin data * markedNormalizationAt data cutoff
            - residualAt data cutoff)
        (ℚRing.solve-∀ (residualRate data)
          (markedNormalizationAt data cutoff)
          (residualAt data cutoff))
        (ℚP.+-mono-≤ ℚP.≤-refl residualLower)

    responseFloor :
      coefficient * markedNormalizationAt data cutoff
      ≤ grossMargin data * markedNormalizationAt data cutoff
        - residualAt data cutoff
    responseFloor =
      ℚP.≤-trans
        (subst
          (λ left → left ≤
            grossMargin data * markedNormalizationAt data cutoff
              - residualRate data * markedNormalizationAt data cutoff)
          (ℚRing.solve-∀
            (grossMargin data)
            (residualRate data)
            (markedNormalizationAt data cutoff))
          (ℚP.≤-refl
            (grossMargin data * markedNormalizationAt data cutoff
              - residualRate data * markedNormalizationAt data cutoff)))
        responseLower
  in
  ℚP.≤-trans
    (scaledNormalization)
    responseFloor

sameWitnessSignedMarginAt :
  ∀ {data : SameWitnessSignedMarginFamily} cutoff →
  grossMargin data * markedNormalizationAt data cutoff
    - residualAt data cutoff
  ≤ signedResponseAt data cutoff
sameWitnessSignedMarginAt {data} cutoff =
  ℚP.≤-trans
    (featureReserveAt data cutoff)
    (responseReceiverAt data cutoff)

gb3SameWitnessSignedMarginAt :
  ∀ {data : GB3SameWitnessVisibilityFamily} cutoff →
  GB3SameWitnessVisibilityFamily.grossMargin data
    * GB3SameWitnessVisibilityFamily.markedNormalizationAt data cutoff
    - GB3SameWitnessVisibilityFamily.residualAt data cutoff
  ≤ GB3SameWitnessVisibilityFamily.signedResponseAt data cutoff
gb3SameWitnessSignedMarginAt {data} cutoff =
  sameWitnessSignedMarginAt
    {data = gb3VisibilityToSignedMargin data} cutoff

sameWitnessRelativeFloor :
  ∀ {data : SameWitnessSignedMarginFamily} cutoff →
  sameWitnessCommonFloor data
  ≤ signedResponseAt data cutoff
sameWitnessRelativeFloor {data} cutoff =
  let
    coefficient = grossMargin data - residualRate data
    coefficientNonnegative : 0ℚ ≤ coefficient
    coefficientNonnegative =
      ℚP.<⇒≤ (sameWitnessMarginDifferencePositive {data = data})

    instance
      coefficientNN : NonNegative coefficient
      coefficientNN = ℚ.nonNegative coefficientNonnegative

    scaledNormalization :
      coefficient * commonNormalizationFloor data
      ≤ coefficient * markedNormalizationAt data cutoff
    scaledNormalization =
      ℚP.*-monoˡ-≤-nonNeg
        coefficient
        (commonNormalizationFloorAt data cutoff)

    residualLower :
      - (residualRate data * markedNormalizationAt data cutoff)
      ≤ - residualAt data cutoff
    residualLower =
      ℚP.neg-antimono-≤ (residualBudgetAt data cutoff)

    responseLower :
      grossMargin data * markedNormalizationAt data cutoff
        - residualRate data * markedNormalizationAt data cutoff
      ≤ grossMargin data * markedNormalizationAt data cutoff
        - residualAt data cutoff
    responseLower =
      subst
        (λ lower →
          grossMargin data * markedNormalizationAt data cutoff
            + lower
          ≤ grossMargin data * markedNormalizationAt data cutoff
            - residualAt data cutoff)
        (ℚRing.solve-∀ (residualRate data)
          (markedNormalizationAt data cutoff)
          (residualAt data cutoff))
        (ℚP.+-mono-≤ ℚP.≤-refl residualLower)

    responseFloor :
      coefficient * markedNormalizationAt data cutoff
      ≤ signedResponseAt data cutoff
    responseFloor =
      ℚP.≤-trans
        (subst
          (λ left → left ≤
            grossMargin data * markedNormalizationAt data cutoff
              - residualRate data * markedNormalizationAt data cutoff)
          (ℚRing.solve-∀
            (grossMargin data)
            (residualRate data)
            (markedNormalizationAt data cutoff))
          (ℚP.≤-refl
            (grossMargin data * markedNormalizationAt data cutoff
              - residualRate data * markedNormalizationAt data cutoff)))
        (ℚP.≤-trans
          responseLower
          (sameWitnessSignedMarginAt data cutoff))
  in
  ℚP.≤-trans
    scaledNormalization
    responseFloor

------------------------------------------------------------------------
-- Same-witness signed-response -> route-neutral bidi weld.
------------------------------------------------------------------------

-- The relative-margin compiler above ends at the signed physical response.
-- This record supplies the exact remaining identification to the physical
-- transfer-gap consumer, while retaining the backward object on the same
-- cutoff-indexed family.  In particular, it does not permit a response from
-- one mark or normalization to be relabelled as a gap for another witness.
record SameWitnessSignedResponseBidiInput : Set₁ where
  field
    marginData : SameWitnessSignedMarginFamily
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

    -- This is the route-specific same-object response identification.  It is
    -- the place where TB3/GB3/direct P.408 must identify the signed response
    -- with the literal physical gap; it is not inferred from the compiler.
    signedResponseToPhysicalGapAt : ∀ cutoff →
      signedResponseAt marginData cutoff ≤ physicalGapAt cutoff

    -- The receiver requirement remains on the same terminal/list family.
    backwardFloorAt : ∀ cutoff →
      sameWitnessCommonFloor marginData
      ≤ Pullback.pullBackGap
          (terminalGapAt cutoff) (lossesAt cutoff)

open SameWitnessSignedResponseBidiInput public

sameWitnessSignedResponseBidi :
  SameWitnessSignedResponseBidiInput → BidiPhysicalTransferGap
sameWitnessSignedResponseBidi data = record
  { terminalGapAt = terminalGapAt data
  ; lossesAt = lossesAt data
  ; physicalGapAt = physicalGapAt data
  ; transferChainAt = transferChainAt data
  ; strictLossBudgetAt = strictLossBudgetAt data
  ; commonMassFloor =
      sameWitnessCommonFloor (marginData data)
  ; commonMassFloorPositive =
      sameWitnessCommonFloorPositive (marginData data)
  ; forwardFloorAt = λ cutoff →
      ℚP.≤-trans
        (sameWitnessRelativeFloor
          {data = marginData data} cutoff)
        (signedResponseToPhysicalGapAt data cutoff)
  ; backwardFloorAt = backwardFloorAt data
  }

sameWitnessSignedResponseBidiToMaster :
  SameWitnessSignedResponseBidiInput →
  Master.CutoffUniformPhysicalTransferGap
sameWitnessSignedResponseBidiToMaster data =
  bidiToPhysicalTransferGap (sameWitnessSignedResponseBidi data)

sameWitnessSignedResponseBidiToPullback :
  SameWitnessSignedResponseBidiInput →
  Master.UniformGapPullbackFamily
sameWitnessSignedResponseBidiToPullback data =
  bidiToPullbackFamily (sameWitnessSignedResponseBidi data)

------------------------------------------------------------------------
-- Overlap-residual producer: the OD3/OD4 route-neutral middle.
------------------------------------------------------------------------

-- PRIMARY SOURCE SURFACE
--
-- The finite-cutoff overlap identities are recorded in
-- Docs/physics/YMClayP408OverlapPhysicalDual20261214.md, OD1--OD4.
-- Wilson, DOI 10.1103/PhysRevD.10.2445, and Luescher,
-- DOI 10.1007/BF01614090, provide the transfer/bridge context.
--
-- DASHI CONTRIBUTION
--
-- This record does not assert the missing Wilson visibility estimate.  It
-- makes the OD3/OD4 route a genuine bidi producer: the projected two-pin
-- residual is carried as a named nonnegative object, its reserve visibility
-- is stated against the literal M+epsilon normalization, and its physical
-- response/receiver and backward pullback remain on the same family.
record OverlapResidualBidiInput : Set₁ where
  field
    marginData : SameWitnessSignedMarginFamily
    overlapResidualSqAt : Nat → ℚ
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
        (terminalGapAt cutoff)
        (lossesAt cutoff)

    overlapResidualNonnegativeAt : ∀ cutoff →
      0ℚ ≤ overlapResidualSqAt cutoff

    -- This is the literal OD3 visibility target.  It is the only new
    -- forward physical estimate required by this route.
    reserveToOverlapResidualAt : ∀ cutoff →
      SameWitnessSignedMarginFamily.grossMargin marginData
        * SameWitnessSignedMarginFamily.markedNormalizationAt
            marginData cutoff
        - SameWitnessSignedMarginFamily.residualAt marginData cutoff
      ≤ overlapResidualSqAt cutoff

    -- OD4's projected residual-to-response identification, retained as an
    -- explicit same-object inequality rather than inferred from positivity.
    overlapResidualToSignedResponseAt : ∀ cutoff →
      overlapResidualSqAt cutoff
      ≤ SameWitnessSignedMarginFamily.signedResponseAt
          marginData cutoff

    signedResponseToPhysicalGapAt : ∀ cutoff →
      SameWitnessSignedMarginFamily.signedResponseAt marginData cutoff
      ≤ physicalGapAt cutoff

    -- The backward receiver is deliberately repeated here so the producer
    -- cannot be instantiated with a different terminal/list family.
    backwardFloorAt : ∀ cutoff →
      sameWitnessCommonFloor marginData
      ≤ Pullback.pullBackGap
          (terminalGapAt cutoff) (lossesAt cutoff)

open OverlapResidualBidiInput public

overlapResidualBidi :
  OverlapResidualBidiInput → BidiPhysicalTransferGap
overlapResidualBidi data = record
  { terminalGapAt = terminalGapAt data
  ; lossesAt = lossesAt data
  ; physicalGapAt = physicalGapAt data
  ; transferChainAt = transferChainAt data
  ; strictLossBudgetAt = strictLossBudgetAt data
  ; commonMassFloor = sameWitnessCommonFloor (marginData data)
  ; commonMassFloorPositive =
      sameWitnessCommonFloorPositive (marginData data)
  ; forwardFloorAt = λ cutoff →
      ℚP.≤-trans
        (sameWitnessCommonFloorToReserve {data = marginData data} cutoff)
        (ℚP.≤-trans
          (reserveToOverlapResidualAt data cutoff)
          (ℚP.≤-trans
            (overlapResidualToSignedResponseAt data cutoff)
            (signedResponseToPhysicalGapAt data cutoff)))
  ; backwardFloorAt = backwardFloorAt data
  }

overlapResidualReserveToPhysicalGapAt :
  (data : OverlapResidualBidiInput) → ∀ cutoff →
  SameWitnessSignedMarginFamily.grossMargin (marginData data)
    * SameWitnessSignedMarginFamily.markedNormalizationAt
        (marginData data) cutoff
    - SameWitnessSignedMarginFamily.residualAt
        (marginData data) cutoff
  ≤ physicalGapAt data cutoff
overlapResidualReserveToPhysicalGapAt data cutoff =
  ℚP.≤-trans
    (reserveToOverlapResidualAt data cutoff)
    (ℚP.≤-trans
      (overlapResidualToSignedResponseAt data cutoff)
      (signedResponseToPhysicalGapAt data cutoff))

------------------------------------------------------------------------
-- TG141/OG3--OG5 transported Gram-cost producer.
------------------------------------------------------------------------

-- `overlapGramCostAt` denotes the transported Moore--Penrose value mᵀ C† m
-- from OG4--OG5, with C the true sum-transport metric.  It is intentionally
-- a field, not an inferred synonym for an unweighted feature variance or for
-- the OD3 residual.
record OverlapGramCostBidiInput : Set₁ where
  field
    marginData : SameWitnessSignedMarginFamily
    overlapGramCostAt : Nat → ℚ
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
        (terminalGapAt cutoff)
        (lossesAt cutoff)

    overlapGramCostNonnegativeAt : ∀ cutoff →
      0ℚ ≤ overlapGramCostAt cutoff

    -- Exact remaining physical P0 target: literal M+epsilon reserve seen by
    -- the same transported Gram pseudoinverse cost.
    reserveToOverlapGramCostAt : ∀ cutoff →
      SameWitnessSignedMarginFamily.grossMargin marginData
        * SameWitnessSignedMarginFamily.markedNormalizationAt
            marginData cutoff
        - SameWitnessSignedMarginFamily.residualAt marginData cutoff
      ≤ overlapGramCostAt cutoff

    -- OG5/GB3 receiver link on the same feature metric and witness.
    overlapGramCostToSignedResponseAt : ∀ cutoff →
      overlapGramCostAt cutoff
      ≤ SameWitnessSignedMarginFamily.signedResponseAt
          marginData cutoff

    signedResponseToPhysicalGapAt : ∀ cutoff →
      SameWitnessSignedMarginFamily.signedResponseAt marginData cutoff
      ≤ physicalGapAt cutoff

    backwardFloorAt : ∀ cutoff →
      sameWitnessCommonFloor marginData
      ≤ Pullback.pullBackGap
          (terminalGapAt cutoff) (lossesAt cutoff)

open OverlapGramCostBidiInput public

overlapGramCostBidi :
  OverlapGramCostBidiInput → BidiPhysicalTransferGap
overlapGramCostBidi data = record
  { terminalGapAt = terminalGapAt data
  ; lossesAt = lossesAt data
  ; physicalGapAt = physicalGapAt data
  ; transferChainAt = transferChainAt data
  ; strictLossBudgetAt = strictLossBudgetAt data
  ; commonMassFloor = sameWitnessCommonFloor (marginData data)
  ; commonMassFloorPositive =
      sameWitnessCommonFloorPositive (marginData data)
  ; forwardFloorAt = λ cutoff →
      ℚP.≤-trans
        (sameWitnessCommonFloorToReserve {data = marginData data} cutoff)
        (ℚP.≤-trans
          (reserveToOverlapGramCostAt data cutoff)
          (ℚP.≤-trans
            (overlapGramCostToSignedResponseAt data cutoff)
            (signedResponseToPhysicalGapAt data cutoff)))
  ; backwardFloorAt = backwardFloorAt data
  }

overlapGramCostReserveToPhysicalGapAt :
  (data : OverlapGramCostBidiInput) → ∀ cutoff →
  SameWitnessSignedMarginFamily.grossMargin (marginData data)
    * SameWitnessSignedMarginFamily.markedNormalizationAt
        (marginData data) cutoff
    - SameWitnessSignedMarginFamily.residualAt
        (marginData data) cutoff
  ≤ physicalGapAt data cutoff
overlapGramCostReserveToPhysicalGapAt data cutoff =
  ℚP.≤-trans
    (reserveToOverlapGramCostAt data cutoff)
    (ℚP.≤-trans
      (overlapGramCostToSignedResponseAt data cutoff)
      (signedResponseToPhysicalGapAt data cutoff))

------------------------------------------------------------------------
-- Direct OD3/OG4 producer reduction.
------------------------------------------------------------------------
--
-- This record removes the reserve inequality from the source contract.  A
-- physical producer now has one explicit quantitative task: prove the
-- same-witness energy cap against the literal marked normalization.  The
-- finite two-pin Cauchy identity is retained separately, and the compiler
-- below manufactures the exact `reserveToOverlapGramCostAt` field consumed
-- by the existing terminal BIDI.
record OverlapGramEnergyCapBidiInput : Set₁ where
  field
    marginData : SameWitnessSignedMarginFamily
    overlapGramCostAt : Nat → ℚ
    energyAt : Nat → ℚ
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
        (terminalGapAt cutoff)
        (lossesAt cutoff)

    overlapGramCostNonnegativeAt : ∀ cutoff →
      0ℚ ≤ overlapGramCostAt cutoff
    energyNonnegativeAt : ∀ cutoff →
      0ℚ ≤ energyAt cutoff
    residualNonnegativeAt : ∀ cutoff →
      0ℚ ≤ SameWitnessSignedMarginFamily.residualAt
        marginData cutoff

    -- Exact same-witness two-pin Cauchy/Gram identity.
    overlapCauchyAt : ∀ cutoff →
      fourℚ *
        (SameWitnessSignedMarginFamily.markedNormalizationAt
          marginData cutoff
          * SameWitnessSignedMarginFamily.markedNormalizationAt
            marginData cutoff)
      ≤ energyAt cutoff * overlapGramCostAt cutoff

    -- The remaining physical source estimate, now isolated in its sharp
    -- relative form.  It is equivalent to the missing visibility lower edge
    -- after the exact Cauchy identity, and retains the literal M+epsilon D.
    energyCapAt : ∀ cutoff →
      SameWitnessSignedMarginFamily.grossMargin marginData
        * energyAt cutoff
      ≤ fourℚ *
        SameWitnessSignedMarginFamily.markedNormalizationAt
          marginData cutoff

    overlapGramCostToSignedResponseAt : ∀ cutoff →
      overlapGramCostAt cutoff
      ≤ SameWitnessSignedMarginFamily.signedResponseAt
          marginData cutoff

    signedResponseToPhysicalGapAt : ∀ cutoff →
      SameWitnessSignedMarginFamily.signedResponseAt marginData cutoff
      ≤ physicalGapAt cutoff

    backwardFloorAt : ∀ cutoff →
      sameWitnessCommonFloor marginData
      ≤ Pullback.pullBackGap
          (terminalGapAt cutoff) (lossesAt cutoff)

open OverlapGramEnergyCapBidiInput public

overlapGramEnergyCapToGramCostInput :
  OverlapGramEnergyCapBidiInput → OverlapGramCostBidiInput
overlapGramEnergyCapToGramCostInput data = record
  { marginData = marginData data
  ; overlapGramCostAt = overlapGramCostAt data
  ; terminalGapAt = terminalGapAt data
  ; lossesAt = lossesAt data
  ; physicalGapAt = physicalGapAt data
  ; transferChainAt = transferChainAt data
  ; strictLossBudgetAt = strictLossBudgetAt data
  ; overlapGramCostNonnegativeAt = overlapGramCostNonnegativeAt data
  ; reserveToOverlapGramCostAt = λ cutoff →
      overlapCauchyEnergyCapToGramReserve
        (grossMarginPositive (marginData data))
        (ℚP.<-≤-trans
          (commonNormalizationFloorPositive (marginData data))
          (commonNormalizationFloorAt (marginData data) cutoff))
        (residualNonnegativeAt data cutoff)
        (overlapGramCostNonnegativeAt data cutoff)
        (overlapCauchyAt data cutoff)
        (energyCapAt data cutoff)
  ; overlapGramCostToSignedResponseAt =
      overlapGramCostToSignedResponseAt data
  ; signedResponseToPhysicalGapAt = signedResponseToPhysicalGapAt data
  ; backwardFloorAt = backwardFloorAt data
  }

overlapGramEnergyCapBidi :
  OverlapGramEnergyCapBidiInput → BidiPhysicalTransferGap
overlapGramEnergyCapBidi data =
  overlapGramCostBidi (overlapGramEnergyCapToGramCostInput data)

overlapGramEnergyCapForwardEdge :
  (data : OverlapGramEnergyCapBidiInput) → ∀ cutoff →
  sameWitnessCommonFloor (marginData data) ≤ physicalGapAt data cutoff
overlapGramEnergyCapForwardEdge data =
  BidiPhysicalTransferGap.forwardFloorAt
    (overlapGramEnergyCapBidi data)

overlapGramEnergyCapBackwardEdge :
  (data : OverlapGramEnergyCapBidiInput) → ∀ cutoff →
  sameWitnessCommonFloor (marginData data)
  ≤ Pullback.pullBackGap
      (terminalGapAt data cutoff) (lossesAt data cutoff)
overlapGramEnergyCapBackwardEdge data =
  BidiPhysicalTransferGap.backwardFloorAt
    (overlapGramEnergyCapBidi data)

bidiCompilerLevel : ProofLevel
bidiCompilerLevel = machineChecked

-- The physical forwardFloorAt field remains the actual P0 theorem.  The
-- compiler is closed; the physical inhabitant is intentionally conditional.
bidiPhysicalInstantiationLevel : ProofLevel
bidiPhysicalInstantiationLevel = conditional
