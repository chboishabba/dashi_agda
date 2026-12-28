{-# OPTIONS --safe #-}
module DASHI.Ontology.WikidataOntoCleanP0P4Validation where

------------------------------------------------------------------------
-- Kernel-facing P0-P4 regression surface.
------------------------------------------------------------------------

open import DASHI.Ontology.WikidataOntoCleanFullClosureExact
import DASHI.Ontology.OntoCleanModalSemanticsExact as Modal

p0IdentityNotationRegression :
  carrier plusIPlusO ≡ Modal.plusI
p0IdentityNotationRegression = refl

p0SupplierNotationRegression :
  supplier plusIPlusO ≡ Modal.plusO
p0SupplierNotationRegression = refl

p1AnnotationAuthorityRegression :
  AnnotationTruthPromotionPermission → ⊥
p1AnnotationAuthorityRegression = annotationDoesNotCreateOntologyAuthority

p2ForbiddenDispositionRegression :
  disposition antiRigidRoleAboveRigidConstitution ≡ forbidden
p2ForbiddenDispositionRegression =
  antiRigidRoleCannotSubsumeRigidConstitution

p3ComputedBackboneRegression :
  backboneStatus admissibleRoleHierarchyEdge ≡ residualProjection
p3ComputedBackboneRegression =
  roleProjectionDoesNotImplyBackboneMembership

p4RoleProjectionRegression :
  (role : RoleFrameCoordinate)
  (claim : ConstitutionAgencyRoleClaim) →
  constitution (updateRoleFrame role claim) ≡ constitution claim
p4RoleProjectionRegression =
  updateRoleFramePreservesConstitution

p4HistoryProjectionRegression :
  (history : AgencyHistoryCoordinate)
  (claim : ConstitutionAgencyRoleClaim) →
  roleFrame (updateAgencyHistory history claim) ≡ roleFrame claim
p4HistoryProjectionRegression =
  updateAgencyHistoryPreservesRoleFrame

p4ConstitutionProjectionRegression :
  (constitution : ConstitutionCoordinate)
  (claim : ConstitutionAgencyRoleClaim) →
  agencyHistory (updateConstitution constitution claim)
  ≡ agencyHistory claim
p4ConstitutionProjectionRegression =
  updateConstitutionPreservesAgencyHistory

p4AllProjectionLawsRegression : BHFProjectionLaws
p4AllProjectionLawsRegression = canonicalBHFProjectionLaws
