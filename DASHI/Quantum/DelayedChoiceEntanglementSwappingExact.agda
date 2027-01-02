{-# OPTIONS --safe #-}
module DASHI.Quantum.DelayedChoiceEntanglementSwappingExact where

open import DASHI.Core.Prelude
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Empty using (⊥)

import DASHI.Quantum.BoundaryConditionSourceRegistryExact as Sources

------------------------------------------------------------------------
-- FINITE OPERATIONAL RECONSTRUCTION OF DELAYED-CHOICE ENTANGLEMENT SWAPPING
--
-- External source: Ma et al., Nature Physics 8 (2012), 479-484,
-- DOI 10.1038/nphys2294.  The source owns the experiment.  This module is a
-- finite DASHI reconstruction of its operational distinctions: four photons,
-- two prepared pairs, endpoint registration before Victor's choice, a Bell
-- versus product branch, and exact conditional/marginal tables.
--
-- This is deliberately an operational table, not a claim to have formalised
-- the full complex Fock-space apparatus or reproduced the laboratory optics.
------------------------------------------------------------------------

data Photon : Set where
  photon1 photon2 photon3 photon4 : Photon

data PhotonPair : Set where
  pair12 pair34 : PhotonPair

record FourPhotonCarrier : Set where
  constructor fourPhotonCarrier
  field
    firstPreparedPair : PhotonPair
    secondPreparedPair : PhotonPair

canonicalFourPhotonCarrier : FourPhotonCarrier
canonicalFourPhotonCarrier = fourPhotonCarrier pair12 pair34

data VictorChoice : Set where
  delayedBellMeasurement : VictorChoice
  delayedProductMeasurement : VictorChoice

data BellBranch : Set where
  phiPlus phiMinus psiPlus psiMinus : BellBranch

data ProductBranch : Set where
  product00 product01 product10 product11 : ProductBranch

data EndpointRecord : Set where
  endpoint00 endpoint11 endpoint01 endpoint10 : EndpointRecord

bellJointCount : BellBranch → EndpointRecord → Nat
bellJointCount phiPlus endpoint00 = 1
bellJointCount phiPlus endpoint11 = 1
bellJointCount phiPlus endpoint01 = 0
bellJointCount phiPlus endpoint10 = 0
bellJointCount phiMinus endpoint00 = 1
bellJointCount phiMinus endpoint11 = 1
bellJointCount phiMinus endpoint01 = 0
bellJointCount phiMinus endpoint10 = 0
bellJointCount psiPlus endpoint00 = 0
bellJointCount psiPlus endpoint11 = 0
bellJointCount psiPlus endpoint01 = 1
bellJointCount psiPlus endpoint10 = 1
bellJointCount psiMinus endpoint00 = 0
bellJointCount psiMinus endpoint11 = 0
bellJointCount psiMinus endpoint01 = 1
bellJointCount psiMinus endpoint10 = 1

productJointCount : ProductBranch → EndpointRecord → Nat
productJointCount product00 endpoint00 = 2
productJointCount product00 endpoint11 = 0
productJointCount product00 endpoint01 = 0
productJointCount product00 endpoint10 = 0
productJointCount product01 endpoint00 = 0
productJointCount product01 endpoint11 = 2
productJointCount product01 endpoint01 = 0
productJointCount product01 endpoint10 = 0
productJointCount product10 endpoint00 = 0
productJointCount product10 endpoint11 = 0
productJointCount product10 endpoint01 = 2
productJointCount product10 endpoint10 = 0
productJointCount product11 endpoint00 = 0
productJointCount product11 endpoint11 = 0
productJointCount product11 endpoint01 = 0
productJointCount product11 endpoint10 = 2

bellEndpointMarginal : EndpointRecord → Nat
bellEndpointMarginal endpoint00 =
  bellJointCount phiPlus endpoint00 + bellJointCount phiMinus endpoint00
  + bellJointCount psiPlus endpoint00 + bellJointCount psiMinus endpoint00
bellEndpointMarginal endpoint11 =
  bellJointCount phiPlus endpoint11 + bellJointCount phiMinus endpoint11
  + bellJointCount psiPlus endpoint11 + bellJointCount psiMinus endpoint11
bellEndpointMarginal endpoint01 =
  bellJointCount phiPlus endpoint01 + bellJointCount phiMinus endpoint01
  + bellJointCount psiPlus endpoint01 + bellJointCount psiMinus endpoint01
bellEndpointMarginal endpoint10 =
  bellJointCount phiPlus endpoint10 + bellJointCount phiMinus endpoint10
  + bellJointCount psiPlus endpoint10 + bellJointCount psiMinus endpoint10

productEndpointMarginal : EndpointRecord → Nat
productEndpointMarginal endpoint00 =
  productJointCount product00 endpoint00 + productJointCount product01 endpoint00
  + productJointCount product10 endpoint00 + productJointCount product11 endpoint00
productEndpointMarginal endpoint11 =
  productJointCount product00 endpoint11 + productJointCount product01 endpoint11
  + productJointCount product10 endpoint11 + productJointCount product11 endpoint11
productEndpointMarginal endpoint01 =
  productJointCount product00 endpoint01 + productJointCount product01 endpoint01
  + productJointCount product10 endpoint01 + productJointCount product11 endpoint01
productEndpointMarginal endpoint10 =
  productJointCount product00 endpoint10 + productJointCount product01 endpoint10
  + productJointCount product10 endpoint10 + productJointCount product11 endpoint10

-- The later choice only changes which conditional table is selected.  The
-- endpoint marginal is unchanged once all Victor outcomes are included.
sameEndpointMarginalAfterChoice :
  (endpoint : EndpointRecord) →
  bellEndpointMarginal endpoint ≡ productEndpointMarginal endpoint
sameEndpointMarginalAfterChoice endpoint00 = refl
sameEndpointMarginalAfterChoice endpoint11 = refl
sameEndpointMarginalAfterChoice endpoint01 = refl
sameEndpointMarginalAfterChoice endpoint10 = refl

selectedEndpointMarginal : VictorChoice → EndpointRecord → Nat
selectedEndpointMarginal delayedBellMeasurement = bellEndpointMarginal
selectedEndpointMarginal delayedProductMeasurement = productEndpointMarginal

choiceMarginalEqualsBellMarginal :
  (choice : VictorChoice) (endpoint : EndpointRecord) →
  selectedEndpointMarginal choice endpoint ≡ bellEndpointMarginal endpoint
choiceMarginalEqualsBellMarginal delayedBellMeasurement endpoint = refl
choiceMarginalEqualsBellMarginal delayedProductMeasurement endpoint =
  sameEndpointMarginalAfterChoice endpoint

bellPhiPlusIsCorrelated :
  bellJointCount phiPlus endpoint00 + bellJointCount phiPlus endpoint11 ≡ 2
bellPhiPlusIsCorrelated = refl

bellPhiPlusHasNoOppositeParity :
  bellJointCount phiPlus endpoint01 + bellJointCount phiPlus endpoint10 ≡ 0
bellPhiPlusHasNoOppositeParity = refl

product00HasOneEndpointRecord :
  productJointCount product00 endpoint00 ≡ 2
product00HasOneEndpointRecord = refl

product00HasNoOppositeEndpointRecord :
  productJointCount product00 endpoint11
  + productJointCount product00 endpoint01
  + productJointCount product00 endpoint10 ≡ 0
product00HasNoOppositeEndpointRecord = refl

data DelayedChoiceOrder : Set where
  endpointsRegisteredBeforeVictorChoice : DelayedChoiceOrder

record DelayedChoiceExperiment : Set where
  constructor delayedChoiceExperiment
  field
    carrier : FourPhotonCarrier
    twoPreparedPairs : Bool
    endpointReadoutPrecedesChoice : Bool
    choiceIsBellOrProduct : Bool
    choiceIsNotAnEarlierIntervention : Bool
    orderWitness : DelayedChoiceOrder

canonicalDelayedChoiceExperiment : DelayedChoiceExperiment
canonicalDelayedChoiceExperiment =
  delayedChoiceExperiment
    canonicalFourPhotonCarrier
    true true true true
    endpointsRegisteredBeforeVictorChoice

record DelayedChoiceBoundary : Set where
  constructor delayedChoiceBoundary
  field
    source : Sources.BoundaryConditionSource
    finiteCarrierConstructed : Bool
    conditionalBellWitnessConstructed : Bool
    marginalInvarianceConstructed : Bool
    fullFockSpaceReconstruction : Bool
    laboratoryCalibration : Bool
    futureChoiceChangesRecordedEndpoint : Bool

open DelayedChoiceBoundary public

canonicalDelayedChoiceBoundary : DelayedChoiceBoundary
canonicalDelayedChoiceBoundary =
  delayedChoiceBoundary
    Sources.maEtAl2012DelayedChoice
    true true true false false false
