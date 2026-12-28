{-# OPTIONS --safe #-}
module DASHI.Ontology.WikidataOntoCleanClassifierSoundnessExact where

------------------------------------------------------------------------
-- FORMAL CLOSURE OF COMPUTED FORBIDDEN CLASSIFICATIONS
--
-- The computational classifier remains total.  A forbidden result is
-- accepted by the semantic layer only with an explicit axis witness.
-- Each witness is discharged by the corresponding modal contradiction
-- theorem; no bare Bool/status can promote an edge to forbidden.
------------------------------------------------------------------------

open import Data.Empty using (⊥)

import DASHI.Ontology.OntoCleanModalSemanticsExact as Modal

data ForbiddenReason {M : Modal.ModalModel}
    (src dst : Modal.SemanticallyAnnotatedNode M) : Set where
  rigidityReason :
    Modal.Rigid (Modal.nodePredicate src) →
    Modal.AntiRigid (Modal.nodePredicate dst) →
    Modal.Inhabited (Modal.nodePredicate src) →
    ForbiddenReason src dst
  identityCarrierReason :
    Modal.CarriesIdentity (Modal.nodePredicate src) →
    Modal.DoesNotCarryIdentity (Modal.nodePredicate dst) →
    ForbiddenReason src dst
  unityReason :
    Modal.Unified (Modal.nodePredicate src) →
    Modal.AntiUnified (Modal.nodePredicate dst) →
    ForbiddenReason src dst
  dependenceReason :
    Modal.Independent (Modal.nodePredicate src) →
    Modal.Dependent (Modal.nodePredicate dst) →
    ForbiddenReason src dst

record ClassifiedForbidden {M : Modal.ModalModel}
    (src dst : Modal.SemanticallyAnnotatedNode M) : Set where
  constructor classified-forbidden
  field
    classifierEvidence :
      Modal.classifyAnnotatedPair src dst
      ≡ Modal.computedForbidden
    reason : ForbiddenReason src dst

open ClassifiedForbidden public

classifiedForbiddenSound :
  {M : Modal.ModalModel} →
  {src dst : Modal.SemanticallyAnnotatedNode M} →
  ClassifiedForbidden src dst →
  Modal.Subsumes
    (Modal.nodePredicate src)
    (Modal.nodePredicate dst) →
  ⊥
classifiedForbiddenSound classified edge with reason classified
... | rigidityReason rigid anti inhabited =
  Modal.rigidCannotBeSubsumedByAntiRigid rigid anti inhabited edge
... | identityCarrierReason carries nonCarries =
  Modal.identityCarrierCannotBeSubsumedByNonCarrier carries nonCarries edge
... | unityReason unified anti =
  Modal.unityCannotBeSubsumedByAntiUnity unified anti edge
... | dependenceReason independent dependent =
  Modal.nonDependentCannotBeSubsumedByDependent independent dependent edge
