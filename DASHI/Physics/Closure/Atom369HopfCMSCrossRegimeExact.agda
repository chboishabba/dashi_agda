module DASHI.Physics.Closure.Atom369HopfCMSCrossRegimeExact where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.String using (String)

record CMSOwner : Set where
  field
    analysis : String
    publicationDOI : String
    hepDataDOI : String
    tables : String
    observable : String
    attributionBoundary : String

cmsSMP20003 : CMSOwner
cmsSMP20003 = record
  { analysis = "CMS-SMP-20-003"
  ; publicationDOI = "10.1140/epjc/s10052-023-11631-7"
  ; hepDataDOI = "10.17182/hepdata.104472"
  ; tables = "t43,t44"
  ; observable = "below-Z Drell-Yan angular coefficients and covariance"
  ; attributionBoundary = "CMS/HEPData is the experimental owner; this module is only a typed adapter"
  }

record Atom369ParameterTuple : Set where
  field
    kappa : String
    eta : String
    Rphase : String
    Phi : String
    omega0 : String
    Q2 : String

record CMSObservable : Set where
  field
    owner : CMSOwner
    observableName : String
    measuredValue : String
    covarianceReceipt : String

record CrossRegimeAdapter : Set where
  field
    parameters : Atom369ParameterTuple
    colliderObservable : CMSObservable
    predictedC3Modulation : String
    predictedWidthShift : String
    scaleMap : String
    sameTupleDeclared : Bool
    physicalRGMapInhabited : Bool
    positiveAnomalyReceipt : Bool

adapter : CrossRegimeAdapter
adapter = record
  { parameters = record
      { kappa = "kappa"; eta = "eta"; Rphase = "R_phase"; Phi = "Phi"; omega0 = "omega0"; Q2 = "Q^2" }
  ; colliderObservable = record
      { owner = cmsSMP20003
      ; observableName = "CMS below-Z Drell-Yan angular/covariance observable"
      ; measuredValue = "HEPData table payload"
      ; covarianceReceipt = "existing HEPData owner and repository receipt"
      }
  ; predictedC3Modulation = "A_C3(Q^2) = kappa * eta * R_phase * F_CMS(Q^2,Phi)"
  ; predictedWidthShift = "deltaGamma(Q^2) = kappa * eta * R_phase * G_CMS(Q^2,Phi)"
  ; scaleMap = "UNINHABITED: requires a renormalization prescription and fit to data"
  ; sameTupleDeclared = true
  ; physicalRGMapInhabited = false
  ; positiveAnomalyReceipt = false
  }

record CrossRegimeGate : Set where
  field
    finiteCorrespondenceAttached : Bool
    parameterIdentityAttached : Bool
    renormalizationLemma : String
    colliderFitLemma : String
    tabletopFitLemma : String
    promotion : Bool

crossRegimeGate : CrossRegimeGate
crossRegimeGate = record
  { finiteCorrespondenceAttached = true
  ; parameterIdentityAttached = true
  ; renormalizationLemma = "remaining: construct scale-dependent kappa(Q^2), eta(Q^2), R_phase(Q^2)"
  ; colliderFitLemma = "remaining: fit CMS covariance and angular moments without source substitution"
  ; tabletopFitLemma = "remaining: jointly fit clock and force telemetry"
  ; promotion = false
  }
