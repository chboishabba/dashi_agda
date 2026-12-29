{-# OPTIONS --safe #-}
module DASHI.Physics.YangMills.SameCarrierOriginalWilsonLocalizationExact where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.String using (String)

------------------------------------------------------------------------
-- Same-carrier original-Wilson localization proof skeleton.
--
-- The three records below are obligations on the actual SU(N) Wilson
-- plaquette measure. They are not surrogate-kernel assumptions. The
-- canonical object remains uninhabited until the source-specific estimates
-- are proved.
--
-- Scope boundary:
-- character expansion at small beta can establish a finite-volume strong-
-- coupling localization result. It does not by itself establish the
-- weak-coupling a -> 0, V -> infinity Clay mass gap.
------------------------------------------------------------------------

record CharacterCoefficientBound : Set where
  field
    group : String
    betaDomain : String
    WilsonWeight : String
    characterExpansion : String
    coefficientDefinition : String
    rankDefinition : String
    orthogonalitySelection : String
    coefficientBound : String
    representationSumBound : String
    sameOriginalWilsonAction : Bool
    sameOriginalWilsonActionIsTrue :
      sameOriginalWilsonAction ≡ true
    coefficientBoundProved : Bool
    coefficientBoundProvedIsFalse :
      coefficientBoundProved ≡ false

record ConnectedSurfaceTilingBound : Set where
  field
    sourceSupports : String
    HaarLinkRule : String
    connectedCancellation : String
    minimalSurfaceLowerBound : String
    areaDistanceInequality : String
    sourceNormalization : String
    sameOriginalWilsonAction : Bool
    sameOriginalWilsonActionIsTrue :
      sameOriginalWilsonAction ≡ true
    surfaceBoundProved : Bool
    surfaceBoundProvedIsFalse : surfaceBoundProved ≡ false

record SurfaceAnimalCountingBound : Set where
  field
    latticeDimension : Nat
    plaquetteNeighbourBound : Nat
    animalBound : String
    representationPolynomialBound : String
    activityRatio : String
    betaThreshold : String
    localizationMass : String
    geometricSeriesClosure : String
    animalBoundProved : Bool
    animalBoundProvedIsFalse : animalBoundProved ≡ false

record SameCarrierOriginalWilsonLocalization : Set where
  field
    coefficient : CharacterCoefficientBound
    tiling : ConnectedSurfaceTilingBound
    animals : SurfaceAnimalCountingBound
    pointwiseBound : String
    shellPaymentBound : String
    physicalWilsonLocalization : Bool
    physicalWilsonLocalizationIsFalse :
      physicalWilsonLocalization ≡ false
    strongCouplingOnly : Bool
    strongCouplingOnlyIsTrue : strongCouplingOnly ≡ true
    continuumClayPromotion : Bool
    continuumClayPromotionIsFalse : continuumClayPromotion ≡ false
    exactMissingPayment : String

canonicalCharacterCoefficientBound : CharacterCoefficientBound
canonicalCharacterCoefficientBound = record
  { group = "SU(2) or SU(3)"
  ; betaDomain = "0 < beta < beta_0(G), strong-coupling domain only"
  ; WilsonWeight = "w_beta(U_p) = exp((beta/N) Re Tr(U_p))"
  ; characterExpansion = "w_beta = c0 * [1 + sum_(R != 0) d_R*a_R(beta)*chi_R]"
  ; coefficientDefinition = "a_R = c_R/c0; c_R = d_R^(-1) integral w_beta*conj(chi_R)"
  ; rankDefinition = "k(R) = 2j for SU(2); k(R) = p+q for SU(3)"
  ; orthogonalitySelection = "Haar orthogonality annihilates expansion orders m < k(R)"
  ; coefficientBound = "|a_R(beta)| <= beta^k/k! * exp(2 beta)"
  ; representationSumBound = "sum_(R != 0) d_R^2 |a_R| <= C_G*beta*exp(2 beta)"
  ; sameOriginalWilsonAction = true
  ; sameOriginalWilsonActionIsTrue = refl
  ; coefficientBoundProved = false
  ; coefficientBoundProvedIsFalse = refl
  }

canonicalConnectedSurfaceTilingBound : ConnectedSurfaceTilingBound
canonicalConnectedSurfaceTilingBound = record
  { sourceSupports = "disjoint gauge-invariant Wilson supports X and Y"
  ; HaarLinkRule = "integral dU_l product_i R_i(U_l) = 0 unless tensor product contains 1"
  ; connectedCancellation = "disconnected plaquette configurations cancel in the connected cumulant"
  ; minimalSurfaceLowerBound = "every surviving connected foam joins X to Y"
  ; areaDistanceInequality = "sum_p in Sigma_conn k(R_p) >= |Sigma_conn| >= dist(X,Y)"
  ; sourceNormalization = "original Wilson Gibbs measure and normalized Haar link product"
  ; sameOriginalWilsonAction = true
  ; sameOriginalWilsonActionIsTrue = refl
  ; surfaceBoundProved = false
  ; surfaceBoundProvedIsFalse = refl
  }

canonicalSurfaceAnimalCountingBound : SurfaceAnimalCountingBound
canonicalSurfaceAnimalCountingBound = record
  { latticeDimension = 4
  ; plaquetteNeighbourBound = 20
  ; animalBound = "N_surf(A) <= (20*e)^A"
  ; representationPolynomialBound = "P_SU2(k)=(k+1)^2; P_SU3(k)<=1/4*(k+1)*(k+2)^3"
  ; activityRatio = "r(beta)=20*e*C_G*beta*exp(2 beta)"
  ; betaThreshold = "choose beta_0 with r(beta_0)<1"
  ; localizationMass = "m_0(beta) = -log(r(beta)) > 0"
  ; geometricSeriesClosure = "C_loc/(1-exp(-m_0))*exp(-m_0*dist)"
  ; animalBoundProved = false
  ; animalBoundProvedIsFalse = refl
  }

canonicalSameCarrierOriginalWilsonLocalization :
  SameCarrierOriginalWilsonLocalization
canonicalSameCarrierOriginalWilsonLocalization = record
  { coefficient = canonicalCharacterCoefficientBound
  ; tiling = canonicalConnectedSurfaceTilingBound
  ; animals = canonicalSurfaceAnimalCountingBound
  ; pointwiseBound = "|<J_W(x);O_Y>_W| <= C_loc exp(-m_0 dist(x,Y))"
  ; shellPaymentBound = "sum_r |q_shell(r)| <= 8*C_loc*sum_r (r+1)^3 exp(-m_0*r)"
  ; physicalWilsonLocalization = false
  ; physicalWilsonLocalizationIsFalse = refl
  ; strongCouplingOnly = true
  ; strongCouplingOnlyIsTrue = refl
  ; continuumClayPromotion = false
  ; continuumClayPromotionIsFalse = refl
  ; exactMissingPayment =
      "prove coefficient, non-vanishing surface, and animal bounds on the same original Wilson source"
  }

sameCarrierLocalizationSkeletonIsNotPayment : Bool
sameCarrierLocalizationSkeletonIsNotPayment = false
