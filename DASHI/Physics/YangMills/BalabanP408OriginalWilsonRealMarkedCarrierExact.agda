{-# OPTIONS --safe #-}
module DASHI.Physics.YangMills.BalabanP408OriginalWilsonRealMarkedCarrierExact where

------------------------------------------------------------------------
-- P.408 REAL ORIGINAL-WILSON MARKED CARRIER
--
-- Primary source anchors:
--
-- * K. G. Wilson, “Confinement of Quarks”, Physical Review D 10 (1974),
--   2445–2459. DOI: 10.1103/PhysRevD.10.2445.
-- * T. Bałaban, “Propagators for Lattice Gauge Theories in a Background
--   Field”, Communications in Mathematical Physics 99 (1985), 389–434.
--   DOI: 10.1007/BF01240355.
--
-- DASHI reconstruction:
--
-- This module is a source-facing lower edge for the terminal BIDI.  It binds
-- the mark, state space, response functional, and one-term elementary-span
-- decomposition to the actual original finite Wilson measure already present
-- in YMClayOriginalWilsonTwoPlaquetteMarkedSourceExact.  It is deliberately
-- real-valued: the source observable is not silently replaced by the
-- rational CSK10 compiler carrier.
--
-- This does NOT claim the P.408 reserve.  The remaining producer weld is now
-- explicit: a real transfer-feature/curl identification, its same-witness
-- M+epsilon relative reserve, and a certified scalar transport into the
-- existing terminal consumer must still be supplied.
------------------------------------------------------------------------

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat)
open import Data.List.Base using (List; []; _∷_)
open import Data.Rational.Base using (ℚ; 0ℚ)
import Data.Rational.Properties as ℚP
open import Relation.Binary.PropositionalEquality using (cong; sym; trans; subst)
open import DASHI.Foundations.RealAnalysisAxioms
  using (ℝ; 0ℝ; 1ℝ; _+ℝ_; _-ℝ_; _*ℝ_; _≤ℝ_; _<ℝ_; mulOneʳ;
    +-identityʳ; *-comm; +-identityˡ; ≤ℝ-trans)

import DASHI.Physics.YangMills.SUNMatrixCarrier as SUN
import DASHI.Physics.YangMills.YMClaySUNMatrixWilsonTraceGaugeExact as Trace
import DASHI.Physics.YangMills.BalabanClayGate4LiteralPeriodicPlaquetteWitnessExact as Plaquette
import DASHI.Physics.YangMills.YMClaySUNVariablePeriodicGibbsGaugeExact as Variable
import DASHI.Physics.YangMills.YMClaySUNVariablePeriodicBondPointwiseExact as Pointwise
import DASHI.Physics.YangMills.YMClayNativePositiveBondEnumerationVectorExact as Codec
import DASHI.Physics.YangMills.YMClaySUNVariablePeriodicGaugeHaarExact as GaugeHaar
import DASHI.Physics.YangMills.YMClaySUNConstructedPeriodicGaugeCodecExact as Constructed
import DASHI.Physics.YangMills.YMClayOriginalWilsonFiniteTwoSourceJetExact as Original
import DASHI.Physics.YangMills.YMClayOriginalWilsonTwoPlaquetteMarkedSourceExact as Source
import DASHI.Physics.YangMills.YMClayFiniteProductHaarPermutationExact as Haar
import DASHI.Physics.YangMills.YMClaySUNProductHaarGaugeFromOneLinkExact as Bilateral
import DASHI.Physics.Foundations.CMP119AntigravityRealGibbsDensityPositiveExact as Exp
import DASHI.Physics.YangMills.YangMillsClayPinnedPhysicalCarriersExact as Physical
import DASHI.Physics.YangMills.BalabanBidiPhysicalTransferGapExact as Bidi
import DASHI.Physics.YangMills.BalabanP33TerminalScaleGapPullbackExact as Pullback
import DASHI.Physics.YangMills.BalabanP33Path4SignedRemainderCoercivityExact as P33
import DASHI.Physics.YangMills.BalabanP33PhysicalSU2FiniteCoordinatesExact as Coordinates
import DASHI.Physics.YangMills.BalabanP33LiteralGaugeConstraintSecondVariationExact as Jets
import DASHI.Physics.YangMills.BalabanP408WilsonTerminalConsumerBidiExact as Terminal
import DASHI.Physics.YangMills.CompactLieProofLevel

------------------------------------------------------------------------
-- A real typed span, independent of the rational terminal compiler.
------------------------------------------------------------------------

realBasisSum :
  {State Mark : Set} →
  List Mark →
  (Mark → ℝ) →
  (Mark → State → ℝ) →
  State → ℝ
realBasisSum [] coefficient basis state = 0ℝ
realBasisSum (mark ∷ marks) coefficient basis state =
  coefficient mark *ℝ basis mark state
  +ℝ realBasisSum marks coefficient basis state

record OriginalWilsonRealMarkedSpan (State Mark : Set) : Set₁ where
  field
    conditionalScore insertedScore : State → ℝ
    elementaryPlaquetteBasis : Mark → State → ℝ
    coefficient : Mark → ℝ
    markedPlaquettes : List Mark

    scoreIsPhysicalInsertion : ∀ state →
      conditionalScore state ≡ insertedScore state
    scoreInElementaryPlaquetteSpan : ∀ state →
      conditionalScore state ≡
        realBasisSum markedPlaquettes coefficient
          elementaryPlaquetteBasis state

open OriginalWilsonRealMarkedSpan public

record OriginalWilsonRealResponseIdentification
    (State Mark : Set) : Set₁ where
  field
    span : OriginalWilsonRealMarkedSpan State Mark
    responseFunctional : (State → ℝ) → ℝ
    response : ℝ
    responseIsConditionalScore :
      response ≡ responseFunctional (conditionalScore span)

open OriginalWilsonRealResponseIdentification public

realMarkedResponseIsInserted :
  {State Mark : Set} →
  (data : OriginalWilsonRealResponseIdentification State Mark) →
  response data ≡
    responseFunctional data (insertedScore (span data))
realMarkedResponseIsInserted data =
  trans
    (responseIsConditionalScore data)
    (cong
      (responseFunctional data)
      (funext λ state → scoreIsPhysicalInsertion (span data) state))

------------------------------------------------------------------------
-- The one-mark carrier is an actual original Wilson object.
------------------------------------------------------------------------

module _
    {Matrix Complex : Set} {N : Nat}
    (theory : SUN.CertifiedSUNMatrixTheory N Matrix Complex)
    (traceData : Trace.SUNMatrixRealTrace {Scalar = ℝ} theory)
    (exponential : Exp.StrictPositiveRealExponential)
    (beta : Nat → ℝ)
    (oneLink : Haar.OneLinkProductHaar (SUN.SUNMatrixElement theory))
    (bilateral : Bilateral.OneLinkSUNBilateralHaar theory oneLink)
    (divide : ℝ → ℝ → ℝ)
  where

  OriginalState : Nat → Set
  OriginalState n = Variable.SUNPeriodicLinks theory n

  OriginalMark : Nat → Set
  OriginalMark n = Plaquette.PeriodicPlaquette n

  originalWilsonMark :
    (n : Nat) → OriginalMark n → OriginalState n → ℝ
  originalWilsonMark n p links =
    Source.originalPlaquetteMark
      theory traceData exponential beta oneLink bilateral divide
      n p links

  realOneMarkSpan :
    ∀ n (p : OriginalMark n) →
    OriginalWilsonRealMarkedSpan (OriginalState n) (OriginalMark n)
  realOneMarkSpan n p = record
    { conditionalScore = originalWilsonMark n p
    ; insertedScore = originalWilsonMark n p
    ; elementaryPlaquetteBasis = λ q → originalWilsonMark n q
    ; coefficient = λ _ → 1ℝ
    ; markedPlaquettes = p ∷ []
    ; scoreIsPhysicalInsertion = λ _ → refl
    ; scoreInElementaryPlaquetteSpan = λ state →
        trans
          (sym (trans
            (cong (λ value → value +ℝ 0ℝ)
              (trans
                (*-comm 1ℝ (originalWilsonMark n p state))
                (mulOneʳ (originalWilsonMark n p state))))
            (+-identityʳ (originalWilsonMark n p state))))
          refl
    }

  originalWilsonRealOneMark :
    ∀ n (p : OriginalMark n) →
    OriginalWilsonRealResponseIdentification
      (OriginalState n) (OriginalMark n)
  originalWilsonRealOneMark n p = record
    { span = realOneMarkSpan n p
    ; responseFunctional =
        Physical.normalizedExpectation
          (Original.originalWilsonMeasure
            theory traceData exponential beta oneLink bilateral divide n)
    ; response =
        Physical.normalizedExpectation
          (Original.originalWilsonMeasure
            theory traceData exponential beta oneLink bilateral divide n)
          (originalWilsonMark n p)
    ; responseIsConditionalScore = refl
    }

  originalWilsonRealResponseIsActualMark :
    ∀ n (p : OriginalMark n) →
    response (originalWilsonRealOneMark n p) ≡
      Physical.normalizedExpectation
        (Original.originalWilsonMeasure
          theory traceData exponential beta oneLink bilateral divide n)
        (originalWilsonMark n p)
  originalWilsonRealResponseIsActualMark n p = refl

  originalWilsonRealMarkGaugeInvariant :
    ∀ n p links (gamma : Variable.SUNPeriodicGauge theory n) →
    originalWilsonMark n p
      (Variable.periodicSUNGaugeTransform theory n links gamma)
    ≡ originalWilsonMark n p links
  originalWilsonRealMarkGaugeInvariant n p links gamma =
    cong (λ value → 1ℝ -ℝ value)
      (Variable.periodicSUNPositivePlaquetteGaugeTrace
        theory traceData n links gamma p)

  originalWilsonRealMarkPointwise :
    ∀ n p (left right : OriginalState n) →
    Pointwise.VariableBondPointwise theory n left right →
    originalWilsonMark n p left ≡ originalWilsonMark n p right
  originalWilsonRealMarkPointwise n p left right same =
    cong (λ value → 1ℝ -ℝ value)
      (cong (Trace.matrixWilsonValue traceData)
        (Pointwise.variablePositivePlaquettePointwise
          theory n left right same p))

  ----------------------------------------------------------------------
  -- BIDI scalar boundary: terminal consumers remain rational.
  ----------------------------------------------------------------------

  record RealToTerminalScalarTransport : Set₁ where
    field
      embed : ℚ → ℝ
      terminalFloor : ℚ
      realPhysicalFloor : ℝ
      terminalFloorPositive : 0ℝ <ℝ embed terminalFloor
      realFloorDominatesTerminal :
        embed terminalFloor ≤ℝ realPhysicalFloor

  ----------------------------------------------------------------------
  -- Actual forward ↔ middle ↔ backward BIDI adapter.
  ----------------------------------------------------------------------
  --
  -- The source family and terminal family are carried by one indexed object.
  -- The only non-definitional inputs are the same-witness reserve and the
  -- scalar/order transport from its real Gram cost to the rational terminal
  -- floor.  In particular, the adapter does not copy a backward floor from a
  -- different normalization.

  record OriginalWilsonRealSameWitnessReserve (cutoff : Nat) : Set₁ where
    field
      -- Retain the actual source configuration and marked plaquette.  This
      -- prevents a later finite P.408 field from being attached to the
      -- response by scalar equality alone.
      state : OriginalState cutoff
      mark : OriginalMark cutoff
      seam :
        OriginalWilsonRealResponseIdentification
          (OriginalState cutoff) (OriginalMark cutoff)
      seamIsOriginalMark :
        conditionalScore (span seam) ≡ originalWilsonMark cutoff mark state
      responseFunctionalIsOriginal :
        responseFunctional seam ≡
          Physical.normalizedExpectation
            (Original.originalWilsonMeasure
              theory traceData exponential beta oneLink bilateral divide cutoff)

      D M epsilon delta gramCost : ℝ
      normalization : ℝ
      normalizationIsMPlusEpsilon :
        normalization ≡ M +ℝ epsilon

      sourceResponse : ℝ
      sourceResponseIsSeam :
        sourceResponse ≡ response seam

      -- The exact same-witness P0 target.  `gramCost` is the real transported
      -- mᵀ C† m value; it is not inferred from a differently named Hessian.
      reserveToGram :
        delta *ℝ D ≤ℝ gramCost

  sameWitnessSourceResponseIsOriginal :
    ∀ cutoff
      (data : OriginalWilsonRealSameWitnessReserve cutoff) →
    sourceResponse data ≡
      Physical.normalizedExpectation
        (Original.originalWilsonMeasure
          theory traceData exponential beta oneLink bilateral divide cutoff)
        (conditionalScore (span (seam data)))
  sameWitnessSourceResponseIsOriginal cutoff data =
    trans
      (sourceResponseIsSeam data)
      (trans
        (responseIsConditionalScore (seam data))
        (cong
          (λ functional →
            functional (conditionalScore (span (seam data))))
          (responseFunctionalIsOriginal data)))

  sameWitnessSourceResponseIsOriginalMark :
    ∀ cutoff
      (data : OriginalWilsonRealSameWitnessReserve cutoff) →
    sourceResponse data ≡
      Physical.normalizedExpectation
        (Original.originalWilsonMeasure
          theory traceData exponential beta oneLink bilateral divide cutoff)
        (originalWilsonMark cutoff (mark data) (state data))
  sameWitnessSourceResponseIsOriginalMark cutoff data =
    trans
      (sameWitnessSourceResponseIsOriginal cutoff data)
      (cong
        (λ score →
          Physical.normalizedExpectation
            (Original.originalWilsonMeasure
              theory traceData exponential beta oneLink bilateral divide cutoff)
            score)
        (seamIsOriginalMark data))

  record OriginalWilsonRealTerminalBidiInput : Set₁ where
    field
      reserveAt :
        ∀ cutoff → OriginalWilsonRealSameWitnessReserve cutoff

      terminalGapAt : Nat → ℚ
      lossesAt : Nat → List ℚ
      physicalGapAt : Nat → ℚ
      transferChainAt : ∀ cutoff →
        Pullback.GapTransferChain
          (physicalGapAt cutoff) (lossesAt cutoff) (terminalGapAt cutoff)
      strictLossBudgetAt : ∀ cutoff →
        Pullback.discountedLossBudgetStrictlyAdmissible
          (terminalGapAt cutoff) (lossesAt cutoff)

      commonMassFloor : ℚ
      commonMassFloorPositive :
        0ℚ < commonMassFloor
      embed : ℚ → ℝ

      commonFloorToReserve : ∀ cutoff →
        embed commonMassFloor ≤ℝ
          OriginalWilsonRealSameWitnessReserve.delta
            (reserveAt cutoff)
          *ℝ OriginalWilsonRealSameWitnessReserve.D
            (reserveAt cutoff)

      -- This is the scalar transport theorem, not a coercion by notation.
      realFloorToTerminalFloor : ∀ cutoff →
        embed commonMassFloor ≤ℝ
          OriginalWilsonRealSameWitnessReserve.gramCost
            (reserveAt cutoff) →
        commonMassFloor ≤ physicalGapAt cutoff

      -- The backward edge is required for this same common floor.
      backwardFloorAt : ∀ cutoff →
        commonMassFloor ≤
          Pullback.pullBackGap
            (terminalGapAt cutoff) (lossesAt cutoff)

  open OriginalWilsonRealTerminalBidiInput public

  originalWilsonRealTerminalBidi :
    OriginalWilsonRealTerminalBidiInput →
    Bidi.BidiPhysicalTransferGap
  originalWilsonRealTerminalBidi data = record
    { terminalGapAt = terminalGapAt data
    ; lossesAt = lossesAt data
    ; physicalGapAt = physicalGapAt data
    ; transferChainAt = transferChainAt data
    ; strictLossBudgetAt = strictLossBudgetAt data
    ; commonMassFloor = commonMassFloor data
    ; commonMassFloorPositive = commonMassFloorPositive data
    ; forwardFloorAt = λ cutoff →
        realFloorToTerminalFloor data cutoff
          (≤ℝ-trans
            (commonFloorToReserve data cutoff)
            (OriginalWilsonRealSameWitnessReserve.reserveToGram
              (reserveAt data cutoff)))
    ; backwardFloorAt = backwardFloorAt data
    }

  originalWilsonRealTerminalForwardEdge :
    (data : OriginalWilsonRealTerminalBidiInput) → ∀ cutoff →
    commonMassFloor data ≤ physicalGapAt data cutoff
  originalWilsonRealTerminalForwardEdge data =
    Bidi.forwardFloorAt (originalWilsonRealTerminalBidi data)

  originalWilsonRealTerminalBackwardEdge :
    (data : OriginalWilsonRealTerminalBidiInput) → ∀ cutoff →
    commonMassFloor data ≤
      Pullback.pullBackGap
        (terminalGapAt data cutoff) (lossesAt data cutoff)
  originalWilsonRealTerminalBackwardEdge data =
    Bidi.backwardFloorAt (originalWilsonRealTerminalBidi data)

  ----------------------------------------------------------------------
  -- Real Wilson -> literal terminal-consumer BIDI junction.
  ----------------------------------------------------------------------
  --
  -- The generic transfer BIDI above and the P.33 terminal consumer are not
  -- joined merely because their scalar floors have the same name.  This
  -- record is the normalized cross-boundary object: one indexed terminal
  -- consumer is required for every cutoff, and its literal field is tied to
  -- the physical field carried by the real Wilson witness.  The only
  -- quantitative premise is the explicit equality of the real physical gap
  -- and the P.33 witness floor.  The original response remains attached
  -- through `realBidi`; it cannot be replaced by an unrelated terminal jet.

  terminalConsumerGap :
    {Multiplier Plaquette GaugeIndex ConstraintIndex : Set} →
    Terminal.P408TerminalConsumerInput
      Multiplier Plaquette GaugeIndex ConstraintIndex → ℚ
  terminalConsumerGap data =
    P33.p33PhysicalFloor
      * Coordinates.physicalSU2BondNormSq
          (Terminal.TerminalBidi.literalField
            (Terminal.bidi data))

  record OriginalWilsonRealTerminalConsumerBidiInput
      (Multiplier Plaquette GaugeIndex ConstraintIndex : Set) : Set₁ where
    field
      realBidi : OriginalWilsonRealTerminalBidiInput
      terminalAt : ∀ cutoff →
        Terminal.P408TerminalConsumerInput
          Multiplier Plaquette GaugeIndex ConstraintIndex

      -- The finite P.408 field is an explicit projection of the actual
      -- original Wilson state retained by the reserve witness.
      physicalFieldProjection : ∀ cutoff →
        OriginalState cutoff → Coordinates.PhysicalSU2BondField4
      terminalFieldIsRealPhysical : ∀ cutoff →
        Terminal.TerminalBidi.literalField
          (Terminal.bidi (terminalAt cutoff))
        ≡ physicalFieldProjection cutoff
            (OriginalWilsonRealSameWitnessReserve.state
              (reserveAt realBidi cutoff))

      -- This is the scalar forward identification at the same witness.
      realGapIsTerminalConsumerGap : ∀ cutoff →
        physicalGapAt (realBidi) cutoff
        ≡ terminalConsumerGap (terminalAt cutoff)

  open OriginalWilsonRealTerminalConsumerBidiInput public

  realTerminalConsumerForwardEdge :
    ∀ {Multiplier Plaquette GaugeIndex ConstraintIndex : Set}
      (data : OriginalWilsonRealTerminalConsumerBidiInput
        Multiplier Plaquette GaugeIndex ConstraintIndex) → ∀ cutoff →
    commonMassFloor (realBidi data) ≤
      terminalConsumerGap (terminalAt data cutoff)
  realTerminalConsumerForwardEdge data cutoff =
    subst
      (λ value → commonMassFloor (realBidi data) ≤ value)
      (realGapIsTerminalConsumerGap data cutoff)
      (originalWilsonRealTerminalForwardEdge (realBidi data) cutoff)

  realTerminalConsumerBackwardEdge :
    ∀ {Multiplier Plaquette GaugeIndex ConstraintIndex : Set}
      (data : OriginalWilsonRealTerminalConsumerBidiInput
        Multiplier Plaquette GaugeIndex ConstraintIndex) → ∀ cutoff →
    commonMassFloor (realBidi data) ≤
      Jets.literalTotalSecondVariation
        (Terminal.TerminalBidi.literalVariation
          (Terminal.bidi (terminalAt data cutoff)))
  realTerminalConsumerBackwardEdge data cutoff =
    ℚP.≤-trans
      (realTerminalConsumerForwardEdge data cutoff)
      (Terminal.terminalConsumerBackwardEdge
        (terminalAt data cutoff))

  realTerminalConsumerMiddleIdentity :
    ∀ {Multiplier Plaquette GaugeIndex ConstraintIndex : Set}
      (data : OriginalWilsonRealTerminalConsumerBidiInput
        Multiplier Plaquette GaugeIndex ConstraintIndex) → ∀ cutoff →
    Terminal.TerminalBidi.transferFeatureCost
      (Terminal.TerminalBidi.square
        (Terminal.bidi (terminalAt data cutoff)))
    ≡
    Jets.literalTotalSecondVariation
      (Terminal.TerminalBidi.literalVariation
        (Terminal.bidi (terminalAt data cutoff)))
  realTerminalConsumerMiddleIdentity data cutoff =
    Terminal.terminalConsumerMiddleIdentity (terminalAt data cutoff)

  -- No constructor is supplied for `OriginalWilsonRealTerminalBidiInput`.
  -- Its selected mark is interpreted through the fixed actual source
  -- response `originalWilsonRealOneMark`; its missing quantitative fields are
  -- exactly the physical producer theorem: the real transfer-feature/curl
  -- identification, same-witness M+epsilon reserve, and scalar transport
  -- into the terminal floor.  Once inhabited, the terminal consumer is
  -- discharged by the two projections above.

  realMarkedCarrierLevel : ProofLevel
  realMarkedCarrierLevel = conditional

