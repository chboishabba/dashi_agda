{-# OPTIONS --safe #-}
module DASHI.Physics.YangMills.BalabanP408WilsonSignedCurlReserveExact where

------------------------------------------------------------------------
-- P.408 SIGNED CURL RESERVE: THE BIDI MIDDLE
--
-- Sources:
-- Wilson, "Confinement of Quarks", Phys. Rev. D 10 (1974), 2445--2459,
-- DOI: 10.1103/PhysRevD.10.2445.
-- Bałaban, "Propagators for Lattice Gauge Theories in a Background Field",
-- Commun. Math. Phys. 99 (1985), 389--434,
-- DOI: 10.1007/BF01240355.
--
-- DASHI contribution:
-- This is the exact intermediate object joining the forward flat-curl
-- estimate to the backward signed Wilson-defect estimate on one physical
-- witness.  It does not replace either analytic producer and it does not
-- identify a different feature carrier.
------------------------------------------------------------------------

open import Agda.Builtin.Equality using (_≡_)
open import Data.Rational.Base using
  (ℚ; 0ℚ; _+_; _-_; _*_; -_; _≤_; NonNegative; nonNegative)
import Data.Rational.Properties as ℚP
import Data.Rational.Tactic.RingSolver as ℚRing
open import Relation.Binary.PropositionalEquality using (subst; sym; trans)

open import DASHI.Physics.YangMills.CompactLieProofLevel
import DASHI.Physics.YangMills.BalabanP33PhysicalSU2FiniteCoordinatesExact as Coordinates
import DASHI.Physics.YangMills.BalabanP33PhysicalFlatWilsonCurlIdentificationExact as Flat
import DASHI.Physics.YangMills.BalabanP33PhysicalSU2HodgeCoercivityExact as PhysicalHodge
import DASHI.Physics.YangMills.BalabanP33PhysicalPeriodicOpenReferenceBridgeExact as Bridge
import DASHI.Physics.YangMills.BalabanP33PeriodicFourDimensionalHodgeIdentityExact as Periodic
import DASHI.Physics.YangMills.BalabanP33PhysicalBackgroundGaugeSignedLowerExact as GaugeSigned
import DASHI.Physics.YangMills.BalabanP33PhysicalWilsonLocalToSharpDefectExact as WilsonSharp
import DASHI.Physics.YangMills.BalabanP33WilsonSharpDuhamelBudgetExact as Sharp
import DASHI.Physics.YangMills.BalabanPath4GeneratedLDLCertificate as LDL
import DASHI.Physics.YangMills.BalabanP33WilsonSharpBudgetCoercivityExact as Budget
import DASHI.Physics.YangMills.BalabanP33PhysicalRationalWilsonPlaquetteJetExact as Wilson
import DASHI.Physics.YangMills.BalabanP33PhysicalWilsonSignedGlobalExact as Signed
import DASHI.Physics.YangMills.BalabanP33PhysicalBackgroundGaugeResidualExact as GaugeResidual
import DASHI.Physics.YangMills.BalabanP33PhysicalTerminalHessianCoercivityExact as Terminal

------------------------------------------------------------------------
-- Algebraic BIDI middle.
------------------------------------------------------------------------

signedCurlReserve :
  ∀ p defectBudget normSq flatEnergy signedDefect →
  p * normSq ≤ flatEnergy →
  - (defectBudget * normSq) ≤ signedDefect →
  (p - defectBudget) * normSq ≤ flatEnergy + signedDefect
signedCurlReserve p defectBudget normSq flatEnergy signedDefect
    curlLower defectLower =
  subst
    (λ lower → lower ≤ flatEnergy + signedDefect)
    (ℚRing.solve-∀ p defectBudget normSq)
    (ℚP.+-mono-≤ curlLower defectLower)

------------------------------------------------------------------------
-- Original-Wilson same-witness square.
------------------------------------------------------------------------

record PhysicalWilsonSignedCurlReserveInput : Set₁ where
  field
    background : Wilson.RationalSU2Background4
    fieldValue : Coordinates.PhysicalSU2BondField4
    normSq : ℚ
    curlFloor defectBudget : ℚ

    normSqIsPhysical :
      normSq ≡ Coordinates.physicalSU2BondNormSq fieldValue

    flatCurlLower :
      curlFloor * normSq ≤ Flat.flatWilsonEnergy fieldValue

    signedDefectLower :
      - (defectBudget * normSq)
      ≤ Wilson.physicalWilsonDefect background fieldValue

    curlMinusDefectPositive :
      0ℚ ≤ curlFloor - defectBudget

open PhysicalWilsonSignedCurlReserveInput public

------------------------------------------------------------------------
-- Gauge-kernel projection supplies the flat-curl floor.
------------------------------------------------------------------------

curlFloorFromHodgeAndDivergence :
  ∀ p normSq curlEnergy divergenceEnergy divergenceUpper →
  p * normSq ≤ curlEnergy + divergenceEnergy →
  divergenceEnergy ≤ divergenceUpper →
  (p * normSq - divergenceUpper) ≤ curlEnergy
curlFloorFromHodgeAndDivergence p normSq curlEnergy divergenceEnergy
    divergenceUpper hodgeLower divergenceBound =
  let
    negated : - divergenceUpper ≤ - divergenceEnergy
    negated =
      Budget.negateOrderReverse
        divergenceEnergy divergenceUpper divergenceBound

    combined :
      p * normSq + - divergenceUpper
      ≤ (curlEnergy + divergenceEnergy) + - divergenceEnergy
    combined = ℚP.+-mono-≤ hodgeLower negated
  in
  subst
    (λ lower → lower ≤ curlEnergy)
    (ℚRing.solve-∀ p normSq curlEnergy divergenceEnergy divergenceUpper)
    combined

physicalFlatCurlFloorFromGaugeKernel :
  ∀ background fieldValue →
  GaugeSigned.ConfiguredInverseLinkRadius background →
  PhysicalHodge.PhysicalBondComponentMeanZero fieldValue →
  GaugeSigned.backgroundGaugeEnergy background fieldValue ≡ 0ℚ →
  (LDL.oneSixteenth - (+ 64 / 1) * GaugeSigned.rho)
    * Coordinates.physicalSU2BondNormSq fieldValue
  ≤ Flat.flatWilsonEnergy fieldValue
physicalFlatCurlFloorFromGaugeKernel
    background fieldValue radius meanZero gaugeEnergyZero =
  let
    normSq = Coordinates.physicalSU2BondNormSq fieldValue
    reference =
      PhysicalHodge.physicalReferenceDifferenceEnergy fieldValue
    boundary = Bridge.physicalBoundaryWrapEnergy fieldValue
    curl = Flat.flatWilsonEnergy fieldValue
    divergence =
      Periodic.physicalPeriodicDivergenceEnergy
        (Bridge.asPeriodicField fieldValue)

    referenceFloor : LDL.oneSixteenth * normSq ≤ reference
    referenceFloor =
      PhysicalHodge.physicalReferenceDifferencePoincare
        fieldValue meanZero

    referenceToHodge : reference ≤ reference + boundary
    referenceToHodge =
      ℚP.+-monoʳ-≤ reference
        (Bridge.physicalBoundaryWrapEnergyNonnegative fieldValue)

    hodgeLower :
      LDL.oneSixteenth * normSq ≤
        Periodic.physicalPeriodicCurlEnergy
          (Bridge.asPeriodicField fieldValue)
        + divergence
    hodgeLower =
      subst
        (λ upper → LDL.oneSixteenth * normSq ≤ upper)
        (sym (Bridge.physicalFlatHodgeWithBoundary fieldValue))
        (ℚP.≤-trans referenceFloor referenceToHodge)

    gaugeLower :
      - ((+ 64 / 1) * GaugeSigned.rho * normSq)
      ≤ GaugeSigned.backgroundGaugeEnergy background fieldValue
        - divergence
    gaugeLower =
      GaugeResidual.backgroundGaugeResidualSignedLowerSixtyFour
        background fieldValue radius

    divergenceLowered :
      - ((+ 64 / 1) * GaugeSigned.rho * normSq)
      ≤ - divergence
    divergenceLowered =
      subst
        (λ value →
          - ((+ 64 / 1) * GaugeSigned.rho * normSq)
          ≤ value - divergence)
        gaugeEnergyZero
        gaugeLower

    divergenceUpper :
      divergence ≤ (+ 64 / 1) * GaugeSigned.rho * normSq
    divergenceUpper =
      subst
        (λ value → divergence ≤ value)
        (ℚRing.solve-∀ divergence
          ((+ 64 / 1) * GaugeSigned.rho * normSq))
        (Budget.negateOrderReverse
          (- ((+ 64 / 1) * GaugeSigned.rho * normSq))
          (- divergence)
          divergenceLowered)

    curlLower :
      (LDL.oneSixteenth * normSq)
        - ((+ 64 / 1) * GaugeSigned.rho * normSq)
      ≤ Periodic.physicalPeriodicCurlEnergy
          (Bridge.asPeriodicField fieldValue)
    curlLower =
      curlFloorFromHodgeAndDivergence
        LDL.oneSixteenth normSq
        (Periodic.physicalPeriodicCurlEnergy
          (Bridge.asPeriodicField fieldValue))
        divergence
        ((+ 64 / 1) * GaugeSigned.rho * normSq)
        hodgeLower divergenceUpper
  in
  subst
    (λ lower →
      lower ≤ Flat.flatWilsonEnergy fieldValue)
    (trans
      (ℚRing.solve-∀ LDL.oneSixteenth GaugeSigned.rho normSq)
      (sym (Flat.flatWilsonEnergyIsPhysicalPeriodicCurl fieldValue)))
    curlLower

physicalFlatCurlFloorMarginExact :
  LDL.oneSixteenth - (+ 64 / 1) * GaugeSigned.rho
  ≡ (+ 7 / 128)
physicalFlatCurlFloorMarginExact = ℚRing.solve []

physicalWilsonGaugeKernelReserve :
  ∀ background fieldValue →
  GaugeSigned.ConfiguredInverseLinkRadius background →
  PhysicalHodge.PhysicalBondComponentMeanZero fieldValue →
  GaugeSigned.backgroundGaugeEnergy background fieldValue ≡ 0ℚ →
  Signed.PhysicalWilsonSignedLocal background fieldValue →
  (+ 10739 / 196608)
    * Coordinates.physicalSU2BondNormSq fieldValue
  ≤ Wilson.physicalWilsonSecondVariation background fieldValue
physicalWilsonGaugeKernelReserve
    background fieldValue radius meanZero gaugeEnergyZero local =
  let
    normSq = Coordinates.physicalSU2BondNormSq fieldValue
    curlFloor :
      (+ 7 / 128) * normSq ≤ Flat.flatWilsonEnergy fieldValue
    curlFloor =
      subst
        (λ coefficient → coefficient * normSq ≤ Flat.flatWilsonEnergy fieldValue)
        physicalFlatCurlFloorMarginExact
        (physicalFlatCurlFloorFromGaugeKernel
          background fieldValue radius meanZero gaugeEnergyZero)

    defectLower :
      - (Sharp.sharpSixteenAtomBudget * normSq)
      ≤ Wilson.physicalWilsonDefect background fieldValue
    defectLower =
      let localGlobal =
        Signed.physicalWilsonSignedGlobalThirteenTwentyFourths
          background fieldValue local
      in
      subst
        (λ coefficient → - (coefficient * normSq)
          ≤ Wilson.physicalWilsonDefect background fieldValue)
        WilsonSharp.sharpWilsonCoefficientFromRho
        localGlobal

    reserve = signedCurlReserve
      (+ 7 / 128)
      Sharp.sharpSixteenAtomBudget
      normSq
      (Flat.flatWilsonEnergy fieldValue)
      (Wilson.physicalWilsonDefect background fieldValue)
      curlFloor defectLower
  in
  subst
    (λ coefficient → coefficient * normSq
      ≤ Wilson.physicalWilsonSecondVariation background fieldValue)
    (sym
      (ℚRing.solve-∀
        (Wilson.physicalWilsonSecondVariation background fieldValue)
        (Flat.flatWilsonEnergy fieldValue)
        (Wilson.physicalWilsonDefect background fieldValue)))
    (subst
      (λ coefficient → coefficient * normSq
        ≤ Flat.flatWilsonEnergy fieldValue
          + Wilson.physicalWilsonDefect background fieldValue)
      (ℚRing.solve-∀ (+ 7 / 128)
        Sharp.sharpSixteenAtomBudget normSq)
      reserve)

physicalWilsonGaugeKernelReserveMarginExact :
  (+ 7 / 128) - (+ 13 / 24) * (+ 1 / 8192)
  ≡ (+ 10739 / 196608)
physicalWilsonGaugeKernelReserveMarginExact = ℚRing.solve []

-- The signed curl route is already stronger than the conservative P.33 floor.
-- Expose that comparison at the physical Wilson consumer boundary so the
-- forward projection can be joined directly to the terminal P.33 edge.
physicalWilsonGaugeKernelReserveImpliesP33 :
  ∀ background fieldValue →
  GaugeSigned.ConfiguredInverseLinkRadius background →
  PhysicalHodge.PhysicalBondComponentMeanZero fieldValue →
  GaugeSigned.backgroundGaugeEnergy background fieldValue ≡ 0ℚ →
  Signed.PhysicalWilsonSignedLocal background fieldValue →
  P33.p33PhysicalFloor
    * Coordinates.physicalSU2BondNormSq fieldValue
  ≤ Wilson.physicalWilsonSecondVariation background fieldValue
physicalWilsonGaugeKernelReserveImpliesP33
    background fieldValue radius meanZero gaugeEnergyZero local =
  let
    normSq = Coordinates.physicalSU2BondNormSq fieldValue
    p33Scaled :
      P33.p33PhysicalFloor * normSq
      ≤ Terminal.terminalPhysicalCoefficient * normSq
    p33Scaled =
      let
        instance normNN : NonNegative normSq
        normNN = nonNegative
          (Budget.physicalBondNormSqNonnegative fieldValue)
      in
      ℚP.*-monoʳ-≤-nonNeg normSq
          Terminal.oneThirtySecondBelowTerminalCoefficient
  in
  ℚP.≤-trans
    p33Scaled
    (physicalWilsonGaugeKernelReserve
      background fieldValue radius meanZero gaugeEnergyZero local)

physicalWilsonEnergySplit :
  ∀ (data : PhysicalWilsonSignedCurlReserveInput) →
  Wilson.physicalWilsonSecondVariation
      (background data) (fieldValue data)
  ≡ Flat.flatWilsonEnergy (fieldValue data)
    + Wilson.physicalWilsonDefect (background data) (fieldValue data)
physicalWilsonEnergySplit data =
  trans
    (ℚRing.solve-∀
      (Wilson.physicalWilsonSecondVariation
        (background data) (fieldValue data))
      (Flat.flatWilsonEnergy (fieldValue data)))
    (cong
      (λ value → Flat.flatWilsonEnergy (fieldValue data) + value)
      (sym
        (Wilson.physicalWilsonDefectIsBackgroundMinusFlatCurl
          (background data) (fieldValue data))))

physicalWilsonSignedCurlReserve :
  ∀ (data : PhysicalWilsonSignedCurlReserveInput) →
  (curlFloor data - defectBudget data) * normSq data
  ≤ Wilson.physicalWilsonSecondVariation
      (background data) (fieldValue data)
physicalWilsonSignedCurlReserve data =
  subst
    (λ value →
      (curlFloor data - defectBudget data) * normSq data ≤ value)
    (sym (physicalWilsonEnergySplit data))
    (signedCurlReserve
      (curlFloor data)
      (defectBudget data)
      (normSq data)
      (Flat.flatWilsonEnergy (fieldValue data))
      (Wilson.physicalWilsonDefect (background data) (fieldValue data))
      (flatCurlLower data)
      (signedDefectLower data))

------------------------------------------------------------------------
-- Marked-normalization transport into the physical P.33 edge.
------------------------------------------------------------------------
--
-- The signed curl theorem is stated in the physical bond norm.  The P.408
-- middle is stated in the literal marked normalization D=M+epsilon.  These
-- are not definitionally equal.  This lemma performs the only valid scalar
-- transport: the producer must establish D <= ||h||^2 on the same witness;
-- positivity of the surviving signed curl margin then preserves the order.
-- No Gram or response identification is hidden here.

physicalWilsonSignedCurlReserveAtMarkedNormalization :
  ∀ (data : PhysicalWilsonSignedCurlReserveInput)
    (markedNormalization delta : ℚ) →
  0ℚ ≤ markedNormalization →
  markedNormalization
    ≤ normSq data →
  delta
    ≤ curlFloor data - defectBudget data →
  delta * markedNormalization
    ≤ Wilson.physicalWilsonSecondVariation
        (background data) (fieldValue data)
physicalWilsonSignedCurlReserveAtMarkedNormalization
    data markedNormalization delta markedNonnegative
    markedBelowPhysical deltaBelowMargin =
  let
    instance markedNN = nonNegative markedNonnegative

    deltaBelowMarginOnMarked :
      delta * markedNormalization
      ≤ (curlFloor data - defectBudget data) * markedNormalization
    deltaBelowMarginOnMarked =
      ℚP.*-monoʳ-≤-nonNeg
        markedNormalization deltaBelowMargin

    marginNonnegative :
      0ℚ ≤ curlFloor data - defectBudget data
    marginNonnegative = curlMinusDefectPositive data

    instance marginNN = nonNegative marginNonnegative

    markedBelowPhysicalMargin :
      (curlFloor data - defectBudget data) * markedNormalization
      ≤ (curlFloor data - defectBudget data) * normSq data
    markedBelowPhysicalMargin =
      ℚP.*-monoˡ-≤-nonNeg
        (curlFloor data - defectBudget data)
        markedBelowPhysical

    physicalReserve :
      (curlFloor data - defectBudget data) * normSq data
      ≤ Wilson.physicalWilsonSecondVariation
          (background data) (fieldValue data)
    physicalReserve = physicalWilsonSignedCurlReserve data
  in
  ℚP.≤-trans
    deltaBelowMarginOnMarked
    (ℚP.≤-trans markedBelowPhysicalMargin physicalReserve)

------------------------------------------------------------------------
-- The exact P.33 Wilson-only margin arithmetic.
------------------------------------------------------------------------

p33MinusSharpWilsonBudgetPositive :
  0ℚ ≤ (+ 1 / 32) - (+ 13 / 196608)
p33MinusSharpWilsonBudgetPositive =
  ℚP.nonNegative⁻¹ (+ 6131 / 196608)

p33MinusSharpWilsonBudgetExact :
  (+ 1 / 32) - (+ 13 / 196608) ≡ (+ 6131 / 196608)
p33MinusSharpWilsonBudgetExact = ℚRing.solve []

p408SignedCurlReserveLevel : ProofLevel
p408SignedCurlReserveLevel = machineChecked

------------------------------------------------------------------------
-- Promotion boundary: a caller still has to supply the same-witness
-- identification from this Wilson energy reserve to the marked Gram cost.
------------------------------------------------------------------------

p408SignedCurlReserveScope : ProofLevel
p408SignedCurlReserveScope = conditional
