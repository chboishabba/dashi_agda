module DASHI.ComputerScience.HyperfabricBalancedExecutionExact where

-- Native signed counter and control stalks; actual local assembly is the
-- executor. Nat exists at the source/reference and compiler boundary only.
-- Reuse C.LocalEdge guards and G.Lane/Endpoint/Touch incidence geometry.
-- Attribution: classical counter-machine simulation; DASHI typed application
-- weld under Johl Brown's 2026-12-01 research direction.
open import DASHI.Core.Prelude
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
import DASHI.ComputerScience.HyperfabricBalancedCounterExact as B
import DASHI.ComputerScience.HyperfabricUniversalHistoryExact as C
import DASHI.ComputerScience.HyperfabricGuardedStalkComputationExact as G
import DASHI.ComputerScience.HyperfabricCM2UniversalityAdapterExact as CM
import DASHI.Reasoning.TypedHyperfabricCore as HF

record Config : Set where
  constructor cfg
  field
    control counterA counterB : B.Counter
open Config public

encode : C.Config → Config
encode (C.cfg p a b) = cfg (B.encode p) (B.encode a) (B.encode b)

decode : Config → C.Config
decode (cfg p a b) = C.cfg (B.decode p) (B.decode a) (B.decode b)

decodeEncode : (s : C.Config) → decode (encode s) ≡ s
decodeEncode (C.cfg p a b)
  rewrite B.decodeEncode p | B.decodeEncode a | B.decodeEncode b = refl

encodeDecode : (s : Config) → encode (decode s) ≡ s
encodeDecode (cfg p a b)
  rewrite B.encodeDecode p | B.encodeDecode a | B.encodeDecode b = refl

mapMaybe : ∀ {X Y : Set} → (X → Y) → Maybe X → Maybe Y
mapMaybe f nothing = nothing
mapMaybe f (just x) = just (f x)

data Edge : Set where
  growA growB move takeA takeB emptyA emptyB : B.Counter → Edge

compileEdge : C.LocalEdge → Edge
compileEdge (C.growA q) = growA (B.encode q)
compileEdge (C.growB q) = growB (B.encode q)
compileEdge (C.move q) = move (B.encode q)
compileEdge (C.takeA q) = takeA (B.encode q)
compileEdge (C.takeB q) = takeB (B.encode q)
compileEdge (C.emptyA q) = emptyA (B.encode q)
compileEdge (C.emptyB q) = emptyB (B.encode q)

compileEdges : List C.LocalEdge → List Edge
compileEdges [] = []
compileEdges (e ∷ es) = compileEdge e ∷ compileEdges es

Program : Set
Program = List (List Edge)

compile : C.Program → Program
compile [] = []
compile (i ∷ is) = compileEdges (C.compileEdges i) ∷ compile is

-- No decoding of the control address: structural program traversal
-- consumes native borrow. Compiled branch labels are already signed.
fetch : Program → B.Counter → List Edge
fetch [] p = []
fetch (es ∷ rest) B.empty = es
fetch (es ∷ rest) (B.positive p) = fetch rest (B.predP p)

fetchCorrect : (p : C.Program) (q : Nat) →
  fetch (compile p) (B.encode q) ≡ compileEdges (C.compileEdges (C.fetch p q))
fetchCorrect [] q = refl
fetchCorrect (i ∷ is) zero = refl
fetchCorrect (i ∷ is) (suc q) rewrite B.predInc (B.encode q) = fetchCorrect is q

readLane : G.Lane → Config → B.Counter
readLane G.controlLane s = control s
readLane G.counterALane s = counterA s
readLane G.counterBLane s = counterB s

targetControl : Edge → B.Counter
targetControl (growA q) = q
targetControl (growB q) = q
targetControl (move q) = q
targetControl (takeA q) = q
targetControl (takeB q) = q
targetControl (emptyA q) = q
targetControl (emptyB q) = q

effectA : Edge → B.Counter → Maybe B.Counter
effectA (growA q) n = just (B.inc n)
effectA (growB q) n = just n
effectA (move q) n = just n
effectA (takeA q) B.empty = nothing
effectA (takeA q) (B.positive p) = just (B.predP p)
effectA (takeB q) n = just n
effectA (emptyA q) B.empty = just B.empty
effectA (emptyA q) (B.positive p) = nothing
effectA (emptyB q) n = just n

effectB : Edge → B.Counter → Maybe B.Counter
effectB (growA q) n = just n
effectB (growB q) n = just (B.inc n)
effectB (move q) n = just n
effectB (takeA q) n = just n
effectB (takeB q) B.empty = nothing
effectB (takeB q) (B.positive p) = just (B.predP p)
effectB (emptyA q) n = just n
effectB (emptyB q) B.empty = just B.empty
effectB (emptyB q) (B.positive p) = nothing

laneEffect : Edge → G.Lane → B.Counter → Maybe B.Counter
laneEffect e G.controlLane n = just (targetControl e)
laneEffect e G.counterALane n = effectA e n
laneEffect e G.counterBLane n = effectB e n

assembleMaybe : Maybe B.Counter → Maybe B.Counter → Maybe B.Counter → Maybe Config
assembleMaybe nothing a b = nothing
assembleMaybe (just p) nothing b = nothing
assembleMaybe (just p) (just a) nothing = nothing
assembleMaybe (just p) (just a) (just b) = just (cfg p a b)

assemble : Edge → Config → Maybe Config
assemble e s = assembleMaybe
  (laneEffect e G.controlLane (control s))
  (laneEffect e G.counterALane (counterA s))
  (laneEffect e G.counterBLane (counterB s))

edgeCorrect : (e : C.LocalEdge) (s : C.Config) →
  assemble (compileEdge e) (encode s) ≡ mapMaybe encode (C.transportEdge e s)
edgeCorrect (C.growA q) (C.cfg p a b) = refl
edgeCorrect (C.growB q) (C.cfg p a b) = refl
edgeCorrect (C.move q) (C.cfg p a b) = refl
edgeCorrect (C.takeA q) (C.cfg p zero b) = refl
edgeCorrect (C.takeA q) (C.cfg p (suc a) b) rewrite B.predInc (B.encode a) = refl
edgeCorrect (C.takeB q) (C.cfg p a zero) = refl
edgeCorrect (C.takeB q) (C.cfg p a (suc b)) rewrite B.predInc (B.encode b) = refl
edgeCorrect (C.emptyA q) (C.cfg p zero b) = refl
edgeCorrect (C.emptyA q) (C.cfg p (suc a) b) = refl
edgeCorrect (C.emptyB q) (C.cfg p a zero) = refl
edgeCorrect (C.emptyB q) (C.cfg p a (suc b)) = refl

dispatch : List Edge → Config → Maybe Config
dispatch [] s = nothing
dispatch (e ∷ es) s with assemble e s
... | nothing = dispatch es s
... | just t = just t

dispatchCorrect : (es : List C.LocalEdge) (s : C.Config) →
  dispatch (compileEdges es) (encode s) ≡ mapMaybe encode (C.chooseEdge es s)
dispatchCorrect [] s = refl
dispatchCorrect (e ∷ es) s rewrite edgeCorrect e s with C.transportEdge e s
... | nothing = dispatchCorrect es s
... | just t = refl

step : Program → Config → Maybe Config
step p s = dispatch (fetch p (control s)) s

stepCorrect : (p : C.Program) (s : C.Config) →
  step (compile p) (encode s) ≡ mapMaybe encode (C.nativeStep p s)
stepCorrect p s@(C.cfg q a b) rewrite fetchCorrect p q =
  dispatchCorrect (C.compileEdges (C.fetch p (C.control s))) s

cm2Compile : CM.CM2Program → Program
cm2Compile p = compile (CM.compile p)

cm2Correct : (p : CM.CM2Program) (s : C.Config) →
  step (cm2Compile p) (encode s) ≡ mapMaybe encode (CM.cm2Step p s)
cm2Correct p s =
  trans (stepCorrect (CM.compile p) s)
    (cong (mapMaybe encode)
      (trans (C.stepCorrect (CM.compile p) s) (CM.referenceCorrect p s)))

-- Actual signed vertex/edge stalks on the inherited incidence geometry.
restrictLane : (e : Edge) → ∀ {v lane} → G.Touch v lane → B.Counter → Maybe B.Counter
restrictLane e (G.sourceTouch lane) n = laneEffect e lane n
restrictLane e (G.targetTouch lane) n = just n

fabric : Edge → HF.TypedHyperfabric G.Endpoint G.Lane
fabric e = record
  { vertexStalk = λ _ → B.Counter
  ; edgeStalk = λ _ → Maybe B.Counter
  ; incidence = G.Touch
  ; restrict = restrictLane e
  ; edgeProvenance = λ _ → "signed carry/borrow guarded local transport" ∷ []
  ; edgeSalience = λ _ → 1
  ; fabricLabel = "balanced ternary source/target computational stalks" }

chooseLane : G.Lane → Maybe B.Counter → Maybe B.Counter → Maybe B.Counter → Maybe B.Counter
chooseLane G.controlLane p a b = p
chooseLane G.counterALane p a b = a
chooseLane G.counterBLane p a b = b

readAssembly : (p a b : Maybe B.Counter) (t : Config) →
  assembleMaybe p a b ≡ just t →
  (lane : G.Lane) → chooseLane lane p a b ≡ just (readLane lane t)
readAssembly nothing a b t ()
readAssembly (just p) nothing b t ()
readAssembly (just p) (just a) nothing t ()
readAssembly (just p) (just a) (just b) .(cfg p a b) refl G.controlLane = refl
readAssembly (just p) (just a) (just b) .(cfg p a b) refl G.counterALane = refl
readAssembly (just p) (just a) (just b) .(cfg p a b) refl G.counterBLane = refl

edgeLaw : (e : Edge) (s t : Config) → assemble e s ≡ just t →
  (lane : G.Lane) → laneEffect e lane (readLane lane s) ≡ just (readLane lane t)
edgeLaw e s t eq G.controlLane = readAssembly _ _ _ t eq G.controlLane
edgeLaw e s t eq G.counterALane = readAssembly _ _ _ t eq G.counterALane
edgeLaw e s t eq G.counterBLane = readAssembly _ _ _ t eq G.counterBLane

sectionFromEdge : (e : Edge) (s t : Config) →
  assemble e s ≡ just t → HF.GlobalSection (fabric e)
sectionFromEdge e s t eq = record
  { vertexValue = value ; edgeValue = λ lane → just (readLane lane t)
  ; compatible = glue ; sectionReceipt = "signed local incidence gluing" }
  where
  value : G.Endpoint → B.Counter
  value (G.source lane) = readLane lane s
  value (G.target lane) = readLane lane t

  glue : ∀ {v lane} (m : G.Touch v lane) →
    restrictLane e m (value v) ≡ just (readLane lane t)
  glue (G.sourceTouch lane) = edgeLaw e s t eq lane
  glue (G.targetTouch lane) = refl

sourceConfig : ∀ {e} → HF.GlobalSection (fabric e) → Config
sourceConfig section = cfg
  (HF.vertexValue section (G.source G.controlLane))
  (HF.vertexValue section (G.source G.counterALane))
  (HF.vertexValue section (G.source G.counterBLane))

targetConfig : ∀ {e} → HF.GlobalSection (fabric e) → Config
targetConfig section = cfg
  (HF.vertexValue section (G.target G.controlLane))
  (HF.vertexValue section (G.target G.counterALane))
  (HF.vertexValue section (G.target G.counterBLane))

sectionLaw : ∀ {e} (section : HF.GlobalSection (fabric e)) (lane : G.Lane) →
  laneEffect e lane (readLane lane (sourceConfig section))
  ≡ just (readLane lane (targetConfig section))
sectionLaw section G.controlLane =
  trans (HF.compatible section (G.sourceTouch G.controlLane))
        (sym (HF.compatible section (G.targetTouch G.controlLane)))
sectionLaw section G.counterALane =
  trans (HF.compatible section (G.sourceTouch G.counterALane))
        (sym (HF.compatible section (G.targetTouch G.counterALane)))
sectionLaw section G.counterBLane =
  trans (HF.compatible section (G.sourceTouch G.counterBLane))
        (sym (HF.compatible section (G.targetTouch G.counterBLane)))

sectionSound : ∀ {e} (section : HF.GlobalSection (fabric e)) →
  assemble e (sourceConfig section) ≡ just (targetConfig section)
sectionSound {e} section
  rewrite sectionLaw section G.controlLane
        | sectionLaw section G.counterALane
        | sectionLaw section G.counterBLane = refl

sourceRoundtrip : (e : Edge) (s t : Config) (eq : assemble e s ≡ just t) →
  sourceConfig (sectionFromEdge e s t eq) ≡ s
sourceRoundtrip e (cfg p a b) t eq = refl

targetRoundtrip : (e : Edge) (s t : Config) (eq : assemble e s ≡ just t) →
  targetConfig (sectionFromEdge e s t eq) ≡ t
targetRoundtrip e s (cfg p a b) eq = refl

module Simulation (p : CM.CM2Program) where
  module Source = C.Partial C.Config (CM.cm2Step p)
  module Native = C.Partial Config (step (cm2Compile p))

  liftCorrect : (s : Maybe C.Config) →
    Native.liftStep (mapMaybe encode s) ≡ mapMaybe encode (Source.liftStep s)
  liftCorrect nothing = refl
  liftCorrect (just s) = cm2Correct p s

  allTime : (seed : C.Config) (n : Nat) →
    Native.at (encode seed) n ≡ mapMaybe encode (Source.at seed n)
  allTime seed zero = refl
  allTime seed (suc n) =
    trans (cong Native.liftStep (allTime seed n)) (liftCorrect (Source.at seed n))

  decodeMap : (s : Maybe C.Config) → mapMaybe decode (mapMaybe encode s) ≡ s
  decodeMap nothing = refl
  decodeMap (just s) = cong just (decodeEncode s)

  allTimeDecoded : (seed : C.Config) (n : Nat) →
    mapMaybe decode (Native.at (encode seed) n) ≡ Source.at seed n
  allTimeDecoded seed n =
    trans (cong (mapMaybe decode) (allTime seed n)) (decodeMap (Source.at seed n))

  wholeAt : (seed : C.Config) (n : Nat) →
    Native.H.pointAt (Native.whole (encode seed)) n ≡ mapMaybe encode (Source.at seed n)
  wholeAt seed n = trans (Native.encloseAt (encode seed) n) (allTime seed n)

  haltForward : ∀ {seed} → Source.Halts seed → Native.Halts (encode seed)
  haltForward {seed} (n , eq) = n , trans (allTime seed n) (cong (mapMaybe encode) eq)

  haltBackward : ∀ {seed} → Native.Halts (encode seed) → Source.Halts seed
  haltBackward {seed} (n , eq) =
    n , trans (sym (allTimeDecoded seed n)) (cong (mapMaybe decode) eq)

  divergeForward : ∀ {seed} → Source.Diverges seed → Native.Diverges (encode seed)
  divergeForward {seed} live n with live n
  ... | s , eq = encode s , trans (allTime seed n) (cong (mapMaybe encode) eq)

  divergeBackward : ∀ {seed} → Native.Diverges (encode seed) → Source.Diverges seed
  divergeBackward {seed} live n with live n
  ... | s , eq = decode s , trans (sym (allTimeDecoded seed n)) (cong (mapMaybe decode) eq)

  SourceReturns : C.Config → C.Config → Set
  SourceReturns seed final = Σ Nat (λ n →
    Source.at seed n ≡ just final × CM.cm2Step p final ≡ nothing)

  NativeReturns : Config → Config → Set
  NativeReturns seed final = Σ Nat (λ n →
    Native.at seed n ≡ just final × step (cm2Compile p) final ≡ nothing)

  returnsForward : (seed final : C.Config) → SourceReturns seed final →
    NativeReturns (encode seed) (encode final)
  returnsForward seed final (n , atFinal , stopped) =
    n , trans (allTime seed n) (cong (mapMaybe encode) atFinal) ,
        trans (cm2Correct p final) (cong (mapMaybe encode) stopped)

  returnsBackward : (seed final : C.Config) →
    NativeReturns (encode seed) (encode final) → SourceReturns seed final
  returnsBackward seed final (n , atFinal , stopped) =
    n , trans (sym (allTimeDecoded seed n))
          (trans (cong (mapMaybe decode) atFinal) (cong just (decodeEncode final))) ,
        trans (sym (decodeMap (CM.cm2Step p final)))
          (trans (cong (mapMaybe decode) (sym (cm2Correct p final)))
                 (cong (mapMaybe decode) stopped))
