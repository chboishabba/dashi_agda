{-# OPTIONS --safe #-}
module DASHI.Physics.Closure.JointColliderHiggsLikelihoodExact where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.String using (String)

record JointLikelihoodGate : Set where
  field
    carrierParameterTuple : String
    cmsDrellYanBlock : String
    higgsFiducialBlock : String
    stxsWidthBlock : String
    flavourBlock : String
    sourceHashManifest : String
    authorityToken : Bool
    holdoutUntouched : Bool
    nuisanceSet : String
    deltaDof : String
    receiptSigned : Bool
    receiptSignedIsFalse : receiptSigned ≡ false
    empiricalPromotion : Bool
    empiricalPromotionIsFalse : empiricalPromotion ≡ false

canonicalJointLikelihoodGate : JointLikelihoodGate
canonicalJointLikelihoodGate = record
  { carrierParameterTuple = "D derived by CarrierHiggsCubeRootAndGramExact"
  ; cmsDrellYanBlock = "CMS source vector + covariance + declared nuisance basis"
  ; higgsFiducialBlock = "CMS/ATLAS H->gamma gamma and H->ZZ fiducial source blocks"
  ; stxsWidthBlock = "STXS signal strengths and off-shell width source blocks"
  ; flavourBlock = "PDG/authoritative CKM cross-check"
  ; sourceHashManifest = "UNSUPPLIED: raw HEPData/PDG SHA-256 manifest"
  ; authorityToken = false
  ; holdoutUntouched = false
  ; nuisanceSet = "declared luminosity, calibration, PDF and JES/PES terms only"
  ; deltaDof = "0 only after carrier tuple is frozen before holdout"
  ; receiptSigned = false
  ; receiptSignedIsFalse = refl
  ; empiricalPromotion = false
  ; empiricalPromotionIsFalse = refl
  }

record JointLikelihoodBoundary : Set where
  field
    fixtureIsAuthority : Bool
    fixtureIsAuthorityIsFalse : fixtureIsAuthority ≡ false
    fittedTheoryParameterAllowed : Bool
    fittedTheoryParameterAllowedIsFalse : fittedTheoryParameterAllowed ≡ false
    holdoutMayBeReadBeforeFreeze : Bool
    holdoutMayBeReadBeforeFreezeIsFalse : holdoutMayBeReadBeforeFreeze ≡ false
    authorityAndHoldoutRequired : Bool
    authorityAndHoldoutRequiredIsTrue : authorityAndHoldoutRequired ≡ true

canonicalJointLikelihoodBoundary : JointLikelihoodBoundary
canonicalJointLikelihoodBoundary = record
  { fixtureIsAuthority = false
  ; fixtureIsAuthorityIsFalse = refl
  ; fittedTheoryParameterAllowed = false
  ; fittedTheoryParameterAllowedIsFalse = refl
  ; holdoutMayBeReadBeforeFreeze = false
  ; holdoutMayBeReadBeforeFreezeIsFalse = refl
  ; authorityAndHoldoutRequired = true
  ; authorityAndHoldoutRequiredIsTrue = refl
  }
