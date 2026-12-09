module DASHI.Governance.AgnotologyNativeAcquisitionExact where

open import DASHI.Core.Prelude
import DASHI.Core.ConsumerDescentMinimalObserverExact as D
import DASHI.Core.ObserverFactorizedRefinementExact as F
import DASHI.Governance.AgnotologyFiniteLanguageStrictWitnessExact as W
import DASHI.Governance.AgnotologyGeneratedCertificateExact as Certificate

-- Concrete static unit-cost portfolio on the EXISTING native carrier.
-- The probes read actual one-step availability in the declared finite
-- model. All three are admitted in this synthetic portfolio only.
-- No real acquisition authority, adaptive cost or empirical inference.

nonempty : List W.State → Bool
nonempty [] = false
nonempty (_ ∷ _) = true

available : W.State → W.Action → Bool
available s a = nonempty (W.R.advance (s ∷ []) a)

record ProbeSelection : Set where
  constructor selectProbes
  field
    takeA takeB takeC : Bool

open ProbeSelection public

retain : Bool → Bool → Bool
retain false _ = false
retain true selected = selected

surface : ProbeSelection → W.State → Bool × (Bool × Bool)
surface mask s =
  retain (available s W.a) (takeA mask) ,
  (retain (available s W.b) (takeB mask) ,
   retain (available s W.c) (takeC mask))

allSelected : ProbeSelection
allSelected = selectProbes true true true

decode : Bool × (Bool × Bool) → Nat
decode (true , _) = 0
decode (false , (true , false)) = 1
decode (false , (false , true)) = 2
decode (false , (true , true)) = 3
decode (false , (false , false)) = 4

decodeExact : (s : W.State) → Certificate.classOf s ≡ decode (surface allSelected s)
decodeExact W.x = refl
decodeExact W.y = refl
decodeExact W.p = refl
decodeExact W.q = refl
decodeExact W.r = refl
decodeExact W.t = refl

allProbesFactor :
  D.FactorsThrough (surface allSelected) Certificate.classOf
allProbesFactor = F.factorizedRefinement decode decodeExact

allProbesSufficient :
  D.ConsumerSufficient (surface allSelected) Certificate.classOf
allProbesSufficient = D.factorsThroughImpliesFibreConstant allProbesFactor

-- Reverse solve: x/t forces probe a, p/t forces b, q/t forces c.
-- This proves necessity against every subportfolio, not just against
-- the particular executable optimizer's chosen candidate.
allRequired : (mask : ProbeSelection) →
  D.ConsumerSufficient (surface mask) Certificate.classOf →
  mask ≡ allSelected
allRequired (selectProbes false b c) sufficient =
  ⊥-elim (different (sufficient W.x W.t refl))
  where
    different : Certificate.classOf W.x ≡ Certificate.classOf W.t → ⊥
    different ()
allRequired (selectProbes true false c) sufficient =
  ⊥-elim (different (sufficient W.p W.t refl))
  where
    different : Certificate.classOf W.p ≡ Certificate.classOf W.t → ⊥
    different ()
allRequired (selectProbes true true false) sufficient =
  ⊥-elim (different (sufficient W.q W.t refl))
  where
    different : Certificate.classOf W.q ≡ Certificate.classOf W.t → ⊥
    different ()
allRequired (selectProbes true true true) sufficient = refl

unitCost : Bool → Nat
unitCost false = 0
unitCost true = 1

cost : ProbeSelection → Nat
cost mask = unitCost (takeA mask) + unitCost (takeB mask) + unitCost (takeC mask)

-- Every sufficient portfolio has exact cost three; the exhibited one
-- achieves it. This is stronger than a numerical lower bound for this
-- specified catalogue, but says nothing about other probes.
costExact : (mask : ProbeSelection) →
  D.ConsumerSufficient (surface mask) Certificate.classOf →
  cost mask ≡ 3
costExact mask sufficient = cong cost (allRequired mask sufficient)
