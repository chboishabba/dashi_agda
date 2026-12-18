module DASHI.Reasoning.ModalHyperfabricConsumerExact where

-- Actual typed incidence -> declared accessibility -> qualified valuation.
-- Incidence alone is not semantic accessibility. The application supplies
-- the bidirectional alignment and retains the original stalk and provenance.
open import Agda.Builtin.Bool using (Bool)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (sym)
import DASHI.Reasoning.TypedHyperfabricCore as H
import DASHI.Algebra.TetralemmaBridge as T
import DASHI.Algebra.DisagreementFourViewBoundary as Four
import DASHI.Algebra.ClaimIndexedEvidencePolarityExact as E
import DASHI.Reasoning.IndexedModalCatuskotiExact as Modal
import DASHI.Reasoning.ModalObservationCoverageBidiExact as O
import DASHI.Reasoning.ModalCatuskotiMaskExact as M
import DASHI.Core.ConsumerDescentMinimalObserverExact as Descent
import DASHI.Core.ObserverFactorizedRefinementExact as Factor

open O using (_∈_)

module Receiver {V Edge Claim : Set}
  (fabric : H.TypedHyperfabric V Edge)
  (R : V → V → Set)
  (opposition : E.OppositionDescriptor Claim)
  (negationQualified : E.LogicalNegationQualified opposition)
  (stalkValue : (u : V) → H.vertexStalk fabric u)
  (projectEvidence : (u : V) → H.vertexStalk fabric u →
    E.ClaimFibreEvidence Claim V opposition u) where

  module F = Modal.Frame V R

  evidence : (u : V) → E.ClaimFibreEvidence Claim V opposition u
  evidence u = projectEvidence u (stalkValue u)

  valuation : V → T.TetralemmaPosition
  valuation u = Four.polarPosition (E.polarity (evidence u))

  module At (w : V) (edge : Edge)
    (incidenceSound : (u : V) → H.incidence fabric u edge → R w u)
    (incidenceComplete : (u : V) → R w u → H.incidence fabric u edge) where

    module Sample = O.Observation V R valuation w

    record IncidenceEnumeration : Set where
      field
        contexts : List V
        listedIncident : (u : V) → u ∈ contexts → H.incidence fabric u edge
        incidentListed : (u : V) → H.incidence fabric u edge → u ∈ contexts
    open IncidenceEnumeration public

    soundSample : IncidenceEnumeration → Sample.Sample
    soundSample e = Sample.sample (contexts e)
      (λ u member → incidenceSound u (listedIncident e u member))

    completeSample : (e : IncidenceEnumeration) → Sample.Complete (soundSample e)
    completeSample e u reach = incidentListed e u (incidenceComplete u reach)

    -- The original stalk restriction is retained; it is not equated to truth.
    restrictedAt : (u : V) → H.incidence fabric u edge → H.edgeStalk fabric edge
    restrictedAt u membership = H.restrict fabric membership (stalkValue u)

    pairWitness : (e : IncidenceEnumeration) (u z : V) →
      u ∈ contexts e → z ∈ contexts e → (valuation u ≡ valuation z → ⊥) →
      F.Diverse valuation w
    pairWitness e u z mu mz neq =
      Sample.pairClosesPositive (soundSample e) u z mu mz neq

    uniformBox : (e : IncidenceEnumeration) (x : T.TetralemmaPosition) →
      Sample.UniformOnSample (soundSample e) x →
      F.Box (λ u → valuation u ≡ x) w
    uniformBox e x uniform =
      Sample.uniformWithCoverageClosesBox (soundSample e) (completeSample e) x uniform

    values : List V → List T.TetralemmaPosition
    values [] = []
    values (u ∷ us) = valuation u ∷ values us

    image : IncidenceEnumeration → M.Mask
    image e = M.summarize (values (contexts e))

    literalConsumer : IncidenceEnumeration → Bool
    literalConsumer e = M.modalList (values (contexts e))

    compactConsumer : IncidenceEnumeration → Bool
    compactConsumer e = M.modalMask (image e)

    compactExact : (e : IncidenceEnumeration) →
      compactConsumer e ≡ literalConsumer e
    compactExact e = M.literalMaskExact (values (contexts e))

    imageFactor : Descent.FactorsThrough image literalConsumer
    imageFactor = Factor.factorizedRefinement M.modalMask (λ e → sym (compactExact e))

    imageSufficient : Descent.ConsumerSufficient image literalConsumer
    imageSufficient = Descent.fibreConstantIsConsumerSufficient
      (Descent.factorsThroughImpliesFibreConstant imageFactor)
