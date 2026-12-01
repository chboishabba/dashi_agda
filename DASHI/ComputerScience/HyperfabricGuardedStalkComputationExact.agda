module DASHI.ComputerScience.HyperfabricGuardedStalkComputationExact where

-- Spatial refinement of HyperfabricUniversalHistoryExact.
-- Each selected instruction is a three-lane restriction diagram.
-- The edge label carries control choice; only its declared counter is
-- modified. The two endpoint stalks must agree after local transport.
-- The temporal owner then glues these spatial steps at every time.
-- Reuse TypedHyperfabricCore; do not assert a new physical 369 machine.

open import DASHI.Core.Prelude
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
import DASHI.Reasoning.TypedHyperfabricCore as HF
import DASHI.ComputerScience.HyperfabricUniversalHistoryExact as C

data Lane : Set where
  controlLane counterALane counterBLane : Lane

readLane : Lane → C.Config → Nat
readLane controlLane s = C.control s
readLane counterALane s = C.counterA s
readLane counterBLane s = C.counterB s

targetControl : C.LocalEdge → Nat
targetControl (C.growA q) = q
targetControl (C.growB q) = q
targetControl (C.move q) = q
targetControl (C.takeA q) = q
targetControl (C.takeB q) = q
targetControl (C.emptyA q) = q
targetControl (C.emptyB q) = q

counterEffectA : C.LocalEdge → Nat → Maybe Nat
counterEffectA (C.growA q) n = just (suc n)
counterEffectA (C.takeA q) zero = nothing
counterEffectA (C.takeA q) (suc n) = just n
counterEffectA (C.emptyA q) zero = just zero
counterEffectA (C.emptyA q) (suc n) = nothing
counterEffectA (C.growB q) n = just n
counterEffectA (C.takeB q) n = just n
counterEffectA (C.emptyB q) n = just n
counterEffectA (C.move q) n = just n

counterEffectB : C.LocalEdge → Nat → Maybe Nat
counterEffectB (C.growB q) n = just (suc n)
counterEffectB (C.takeB q) zero = nothing
counterEffectB (C.takeB q) (suc n) = just n
counterEffectB (C.emptyB q) zero = just zero
counterEffectB (C.emptyB q) (suc n) = nothing
counterEffectB (C.growA q) n = just n
counterEffectB (C.takeA q) n = just n
counterEffectB (C.emptyA q) n = just n
counterEffectB (C.move q) n = just n

laneEffect : C.LocalEdge → Lane → Nat → Maybe Nat
laneEffect e controlLane n = just (targetControl e)
laneEffect e counterALane n = counterEffectA e n
laneEffect e counterBLane n = counterEffectB e n

assembleMaybe : Maybe Nat → Maybe Nat → Maybe Nat → Maybe C.Config
assembleMaybe nothing a b = nothing
assembleMaybe (just p) nothing b = nothing
assembleMaybe (just p) (just a) nothing = nothing
assembleMaybe (just p) (just a) (just b) = just (C.cfg p a b)

assemble : C.LocalEdge → C.Config → Maybe C.Config
assemble e s = assembleMaybe
  (laneEffect e controlLane (C.control s))
  (laneEffect e counterALane (C.counterA s))
  (laneEffect e counterBLane (C.counterB s))

factor : (e : C.LocalEdge) (s : C.Config) →
  assemble e s ≡ C.transportEdge e s
factor (C.growA q) (C.cfg p a b) = refl
factor (C.growB q) (C.cfg p a b) = refl
factor (C.move q) (C.cfg p a b) = refl
factor (C.takeA q) (C.cfg p zero b) = refl
factor (C.takeA q) (C.cfg p (suc a) b) = refl
factor (C.takeB q) (C.cfg p a zero) = refl
factor (C.takeB q) (C.cfg p a (suc b)) = refl
factor (C.emptyA q) (C.cfg p zero b) = refl
factor (C.emptyA q) (C.cfg p (suc a) b) = refl
factor (C.emptyB q) (C.cfg p a zero) = refl
factor (C.emptyB q) (C.cfg p a (suc b)) = refl

chooseMaybeLane : Lane → Maybe Nat → Maybe Nat → Maybe Nat → Maybe Nat
chooseMaybeLane controlLane p a b = p
chooseMaybeLane counterALane p a b = a
chooseMaybeLane counterBLane p a b = b

chooseLaneEffect : (e : C.LocalEdge) (s : C.Config) (lane : Lane) →
  chooseMaybeLane lane
    (laneEffect e controlLane (C.control s))
    (laneEffect e counterALane (C.counterA s))
    (laneEffect e counterBLane (C.counterB s))
  ≡ laneEffect e lane (readLane lane s)
chooseLaneEffect e s controlLane = refl
chooseLaneEffect e s counterALane = refl
chooseLaneEffect e s counterBLane = refl

readAssembly : (p a b : Maybe Nat) (t : C.Config) →
  assembleMaybe p a b ≡ just t →
  (lane : Lane) → chooseMaybeLane lane p a b ≡ just (readLane lane t)
readAssembly nothing a b t ()
readAssembly (just p) nothing b t ()
readAssembly (just p) (just a) nothing t ()
readAssembly (just p) (just a) (just b) .(C.cfg p a b) refl controlLane = refl
readAssembly (just p) (just a) (just b) .(C.cfg p a b) refl counterALane = refl
readAssembly (just p) (just a) (just b) .(C.cfg p a b) refl counterBLane = refl

edgeLaw : (e : C.LocalEdge) (s t : C.Config) →
  C.transportEdge e s ≡ just t →
  (lane : Lane) → laneEffect e lane (readLane lane s) ≡ just (readLane lane t)
edgeLaw e s t eq lane =
  trans (sym (chooseLaneEffect e s lane))
    (readAssembly
      (laneEffect e controlLane (C.control s))
      (laneEffect e counterALane (C.counterA s))
      (laneEffect e counterBLane (C.counterB s))
      t (trans (factor e s) eq) lane)

assembleFromLaws : (e : C.LocalEdge) (s t : C.Config) →
  ((lane : Lane) → laneEffect e lane (readLane lane s) ≡ just (readLane lane t)) →
  assemble e s ≡ just t
assembleFromLaws e s (C.cfg p a b) law
  rewrite law controlLane | law counterALane | law counterBLane = refl

data Endpoint : Set where
  source target : Lane → Endpoint

data Touch : Endpoint → Lane → Set where
  sourceTouch : (lane : Lane) → Touch (source lane) lane
  targetTouch : (lane : Lane) → Touch (target lane) lane

restrictLane : (e : C.LocalEdge) → ∀ {v lane} → Touch v lane → Nat → Maybe Nat
restrictLane e (sourceTouch lane) n = laneEffect e lane n
restrictLane e (targetTouch lane) n = just n

fabric : C.LocalEdge → HF.TypedHyperfabric Endpoint Lane
fabric e = record
  { vertexStalk = λ _ → Nat
  ; edgeStalk = λ _ → Maybe Nat
  ; incidence = Touch
  ; restrict = restrictLane e
  ; edgeProvenance = λ _ → "local guarded counter transport" ∷ []
  ; edgeSalience = λ _ → 1
  ; fabricLabel = "three-lane source-target computation"
  }

sectionFromEdge : (e : C.LocalEdge) (s t : C.Config) →
  C.transportEdge e s ≡ just t → HF.GlobalSection (fabric e)
sectionFromEdge e s t eq = record
  { vertexValue = value
  ; edgeValue = λ lane → just (readLane lane t)
  ; compatible = glue
  ; sectionReceipt = "each owned lane is transported, then glued"
  }
  where
  value : Endpoint → Nat
  value (source lane) = readLane lane s
  value (target lane) = readLane lane t

  glue : ∀ {v lane} (m : Touch v lane) →
    restrictLane e m (value v) ≡ just (readLane lane t)
  glue (sourceTouch lane) = edgeLaw e s t eq lane
  glue (targetTouch lane) = refl

sourceConfig : ∀ {e} → HF.GlobalSection (fabric e) → C.Config
sourceConfig section = C.cfg
  (HF.vertexValue section (source controlLane))
  (HF.vertexValue section (source counterALane))
  (HF.vertexValue section (source counterBLane))

targetConfig : ∀ {e} → HF.GlobalSection (fabric e) → C.Config
targetConfig section = C.cfg
  (HF.vertexValue section (target controlLane))
  (HF.vertexValue section (target counterALane))
  (HF.vertexValue section (target counterBLane))

sourceRead : ∀ {e} (section : HF.GlobalSection (fabric e)) (lane : Lane) →
  readLane lane (sourceConfig section) ≡ HF.vertexValue section (source lane)
sourceRead section controlLane = refl
sourceRead section counterALane = refl
sourceRead section counterBLane = refl

targetRead : ∀ {e} (section : HF.GlobalSection (fabric e)) (lane : Lane) →
  readLane lane (targetConfig section) ≡ HF.vertexValue section (target lane)
targetRead section controlLane = refl
targetRead section counterALane = refl
targetRead section counterBLane = refl

sectionLaw : ∀ {e} (section : HF.GlobalSection (fabric e)) (lane : Lane) →
  laneEffect e lane (readLane lane (sourceConfig section))
  ≡ just (readLane lane (targetConfig section))
sectionLaw {e} section lane =
  trans (cong (laneEffect e lane) (sourceRead section lane))
    (trans (HF.compatible section (sourceTouch lane))
      (trans (sym (HF.compatible section (targetTouch lane)))
        (cong just (sym (targetRead section lane)))))

-- BIDI: the local diagram cannot glue a failed guard or a spurious target.
sectionSound : ∀ {e} (section : HF.GlobalSection (fabric e)) →
  C.transportEdge e (sourceConfig section) ≡ just (targetConfig section)
sectionSound {e} section =
  trans (sym (factor e (sourceConfig section)))
    (assembleFromLaws e (sourceConfig section) (targetConfig section)
      (sectionLaw section))

sourceRoundtrip : (e : C.LocalEdge) (s t : C.Config)
  (eq : C.transportEdge e s ≡ just t) →
  sourceConfig (sectionFromEdge e s t eq) ≡ s
sourceRoundtrip e (C.cfg p a b) t eq = refl

targetRoundtrip : (e : C.LocalEdge) (s t : C.Config)
  (eq : C.transportEdge e s ≡ just t) →
  targetConfig (sectionFromEdge e s t eq) ≡ t
targetRoundtrip e s (C.cfg p a b) eq = refl

-- Operational geometry: use the local lane assembly, not the reference ISA.
spatialDispatch : List C.LocalEdge → C.Config → Maybe C.Config
spatialDispatch [] s = nothing
spatialDispatch (e ∷ es) s with assemble e s
... | nothing = spatialDispatch es s
... | just t = just t

dispatchCorrect : (es : List C.LocalEdge) (s : C.Config) →
  spatialDispatch es s ≡ C.chooseEdge es s
dispatchCorrect [] s = refl
dispatchCorrect (e ∷ es) s rewrite factor e s with C.transportEdge e s
... | nothing = dispatchCorrect es s
... | just t = refl

spatialStep : C.Program → C.Config → Maybe C.Config
spatialStep p s =
  spatialDispatch (C.compileEdges (C.fetch p (C.control s))) s

spatialNative : (p : C.Program) (s : C.Config) →
  spatialStep p s ≡ C.nativeStep p s
spatialNative p s = dispatchCorrect (C.compileEdges (C.fetch p (C.control s))) s

spatialReference : (p : C.Program) (s : C.Config) →
  spatialStep p s ≡ C.referenceStep p s
spatialReference p s = trans (spatialNative p s) (C.stepCorrect p s)

module SpatialHistory (p : C.Program) where
  module S = C.Partial C.Config (spatialStep p)
  module N = C.Partial C.Config (C.nativeStep p)

  liftLaw : (s : Maybe C.Config) → S.liftStep s ≡ N.liftStep s
  liftLaw nothing = refl
  liftLaw (just s) = spatialNative p s

  allTime : (seed : C.Config) (n : Nat) → S.at seed n ≡ N.at seed n
  allTime seed zero = refl
  allTime seed (suc n) =
    trans (cong S.liftStep (allTime seed n)) (liftLaw (N.at seed n))

  haltToSpatial : ∀ {seed} → N.Halts seed → S.Halts seed
  haltToSpatial {seed} (n , eq) = n , trans (allTime seed n) eq

  haltFromSpatial : ∀ {seed} → S.Halts seed → N.Halts seed
  haltFromSpatial {seed} (n , eq) = n , trans (sym (allTime seed n)) eq

  divergeToSpatial : ∀ {seed} → N.Diverges seed → S.Diverges seed
  divergeToSpatial {seed} live n with live n
  ... | x , eq = x , trans (allTime seed n) eq

  divergeFromSpatial : ∀ {seed} → S.Diverges seed → N.Diverges seed
  divergeFromSpatial {seed} live n with live n
  ... | x , eq = x , trans (sym (allTime seed n)) eq

  module R = C.Simulation p

  entireSpatialHistoryAgrees : (seed : C.Config) (n : Nat) →
    S.H.pointAt (S.whole seed) n ≡ R.Ref.at seed n
  entireSpatialHistoryAgrees seed n =
    trans (S.encloseAt seed n)
      (trans (allTime seed n) (R.allTimeCorrect seed n))

module Growth = SpatialHistory C.growthProgram

growthLive : Growth.S.LiveEnclosure (C.cfg 0 0 0)
growthLive = Growth.S.divergenceToLiveEnclosure
  (Growth.divergeToSpatial C.growthDiverges)

module Loop = SpatialHistory C.loopProgram

loopLive : Loop.S.LiveEnclosure (C.cfg 0 0 0)
loopLive = Loop.S.divergenceToLiveEnclosure
  (Loop.divergeToSpatial C.loopDiverges)
