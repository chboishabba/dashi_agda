{-# OPTIONS --safe #-}
module DASHI.Physics.Closure.CarrierHiggsActionDerivationExact where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.String using (String)

record ExactRational : Set where
  constructor rational
  field numerator denominator : Nat

record QutritWeylGeneratorTraceInterface : Set where
  field
    carrierDimension : Nat
    carrierDimensionIs27 : carrierDimension ≡ 27
    generatorT1Word : String
    generatorT2Word : String
    normalizedTracePairing : String
    g11 : ExactRational
    g12 : ExactRational
    g22 : ExactRational
    traceWordsActuallyDefined : Bool
    traceWordsActuallyDefinedIsFalse :
      traceWordsActuallyDefined ≡ false

record HiggsGramDerivation : Set where
  field
    gram : QutritWeylGeneratorTraceInterface
    determinantG2 : ExactRational
    rhoSquared : ExactRational
    survivalD : ExactRational
    determinantIdentity : String
    rhoIdentity : String
    schurProjector : String
    canonicalMetricIdentity : String
    threeAxisVolumeLaw : String
    cubeRootPoleLaw : String
    dimensionlessMassRatio : String
    poleEquation : String
    vevDerivedFromAction : Bool
    vevDerivedFromActionIsFalse : vevDerivedFromAction ≡ false
    actionDerivedHiggsParameters : Bool
    actionDerivedHiggsParametersIsFalse :
      actionDerivedHiggsParameters ≡ false

canonicalQutritWeylGeneratorTraceInterface :
  QutritWeylGeneratorTraceInterface
canonicalQutritWeylGeneratorTraceInterface = record
  { carrierDimension = 27
  ; carrierDimensionIs27 = refl
  ; generatorT1Word = "UNSUPPLIED: explicit polynomial in X_alpha,Z_alpha"
  ; generatorT2Word = "UNSUPPLIED: explicit Hopf phase-gradient word"
  ; normalizedTracePairing = "(1/27) * Tr(T_a^dagger * T_b)"
  ; g11 = rational 1526 13471
  ; g12 = rational 1616 13471
  ; g22 = rational 238495303 76582635
  ; traceWordsActuallyDefined = false
  ; traceWordsActuallyDefinedIsFalse = refl
  }

canonicalHiggsGramDerivation : HiggsGramDerivation
canonicalHiggsGramDerivation = record
  { gram = canonicalQutritWeylGeneratorTraceInterface
  ; determinantG2 = rational 25914758 76582635
  ; rhoSquared = rational 7423063680 181971916189
  ; survivalD = rational 174548852509 181971916189
  ; determinantIdentity = "det(G2) = G11*G22 - G12^2"
  ; rhoIdentity = "rho^2 = G12^2/(G11*G22); D = 1-rho^2 = det(G2)/(G11*G22)"
  ; schurProjector = "Z^(-1/2) = upper-triangular Schur/Cholesky projector"
  ; canonicalMetricIdentity = "(Z^(-1/2))^T * G2 * Z^(-1/2) = I2"
  ; threeAxisVolumeLaw = "V369 = Phi1*Phi2*Phi3; V369_can = D*V369"
  ; cubeRootPoleLaw = "m_H/tree = (phi*v/pi) * D^(1/3)"
  ; dimensionlessMassRatio = "m_H/v = (phi/pi) * D^(1/3)"
  ; poleEquation = "p^2 - m0^2*D^(2/3) - Re Pi_HH(p^2) = 0"
  ; vevDerivedFromAction = false
  ; vevDerivedFromActionIsFalse = refl
  ; actionDerivedHiggsParameters = false
  ; actionDerivedHiggsParametersIsFalse = refl
  }
