{-# OPTIONS --safe #-}
module DASHI.Physics.Closure.CarrierHiggsCubeRootAndGramExact where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Float using (Float)
open import Agda.Builtin.String using (String)

-- Action-level contract for the proposed three-axis carrier law.
-- This module does not turn a numerical fit into a physical derivation.
record GramVolumeLaw : Set where
  field
    gramDeterminantDefinition : String
    normalizedDeterminantDefinition : String
    threeAxisVolumeDefinition : String
    rescaledVolumeDefinition : String
    perAxisScalingDefinition : String
    massScalingDefinition : String
    derivationFromAction : Bool
    derivationFromActionIsFalse : derivationFromAction ≡ false

record RigidHiggsCouplingVector : Set where
  field
    kappaV : String
    kappaF : String
    kappaLambda : String
    signalStrength : String
    couplingMapSource : String
    physicalProjectionDerived : Bool
    physicalProjectionDerivedIsFalse : physicalProjectionDerived ≡ false

record CarrierHiggsCubeRootReceipt : Set where
  field
    D : Float
    DDefinition : String
    predictedMassGeV : Float
    volumeLaw : GramVolumeLaw
    couplingVector : RigidHiggsCouplingVector
    actionHessianPaid : Bool
    actionHessianPaidIsFalse : actionHessianPaid ≡ false
    physicalHiggsPromoted : Bool
    physicalHiggsPromotedIsFalse : physicalHiggsPromoted ≡ false
    blockers : String

canonicalGramVolumeLaw : GramVolumeLaw
canonicalGramVolumeLaw = record
  { gramDeterminantDefinition = "D = det(G2)/(G11*G22) = 1-rho^2"
  ; normalizedDeterminantDefinition = "canonical kinetic normalization Z = G2"
  ; threeAxisVolumeDefinition = "V369 = Phi1*Phi2*Phi3"
  ; rescaledVolumeDefinition = "V369' = D*V369"
  ; perAxisScalingDefinition = "Phi_eff' = D^(1/3)*Phi_eff"
  ; massScalingDefinition = "m_H' = D^(1/3)*m_0"
  ; derivationFromAction = false
  ; derivationFromActionIsFalse = refl
  }

canonicalRigidHiggsCouplingVector : RigidHiggsCouplingVector
canonicalRigidHiggsCouplingVector = record
  { kappaV = "D^(1/3)"
  ; kappaF = "D^(1/3)"
  ; kappaLambda = "D^(1/3)"
  ; signalStrength = "D^(2/3)"
  ; couplingMapSource = "requires canonicalized kinetic Hessian and physical eigenvector"
  ; physicalProjectionDerived = false
  ; physicalProjectionDerivedIsFalse = refl
  }

canonicalCarrierHiggsCubeRootReceipt : CarrierHiggsCubeRootReceipt
canonicalCarrierHiggsCubeRootReceipt = record
  { D = 0.9592076413
  ; DDefinition = "normalized 2x2 Gram determinant"
  ; predictedMassGeV = 125.063901
  ; volumeLaw = canonicalGramVolumeLaw
  ; couplingVector = canonicalRigidHiggsCouplingVector
  ; actionHessianPaid = false
  ; actionHessianPaidIsFalse = refl
  ; physicalHiggsPromoted = false
  ; physicalHiggsPromotedIsFalse = refl
  ; blockers = "derive G2, VEV, pole equation and physical Higgs projection from one action before fitting data"
  }
