module DASHI.Mathematics.CrossPollination.PleccativeFourBlockReceiverExact where

-- Same actual E8 displacement, four original Smith digit streams,
-- separate dependent centre tags, one original ordered word.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.List using (List; []; _∷_)
open import Data.Product using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (cong; trans; sym)
import Data.Vec as Vec
import DASHI.Cognition.Teleodynamics.T5E8RamifiedHistoryExact as H
import DASHI.Analysis.GeometricFourierRamifiedDigitInductionExact as Digit
import DASHI.Mathematics.CrossPollination.PleccativeIndexedFacetSheafExact as S
import DASHI.Mathematics.CrossPollination.PleccativeGF27FrobeniusWeldExact as G
import DASHI.Mathematics.CrossPollination.PleccativePuncturedFacetIncidenceExact as P
import DASHI.Mathematics.CrossPollination.PleccativeRamifiedDivisionExact as D
import DASHI.Mathematics.CrossPollination.PleccativeDivisionWeilTraceExact as T
import DASHI.Moonshine.OggSSPP2BalancedTernaryPuncturedPlaneExact as N
import DASHI.Moonshine.OggSSPP2TrialecticNineCentreResidualBidiExact as Z
import DASHI.Moonshine.OggSSPEllipticNineWeilHeisenbergFiniteActionExact as W
import DASHI.Moonshine.Griess1990Moufang81IbrahimProjective13Exact as F
import DASHI.Foundations.Base369Ternary27HypervoxelFabricGeometryExact as C
import DASHI.Foundations.SSPTritCarrier as Trit
import DASHI.Core.AdmissibleReachability as R
import DASHI.Reasoning.TypedHyperfabricCore as Fabric

open W using (_⊕_; _⊗_)

pair : Vec.Vec Digit.Digit 2 → Digit.Digit × Digit.Digit
pair (y Vec.∷ z Vec.∷ Vec.[]) = y , z

pairs : H.Lattice → H.Four (Digit.Digit × Digit.Digit)
pairs v = H.map4 pair (H.digits4 2 v)

rawPair : (Digit.Digit × Digit.Digit) → Trit.SSPTrit → G.Point
rawPair (y , z) c =
  C.ternary27Point (F.add3 (F.add3 (S.digitTrit y) (S.digitTrit z)) c)
    (F.sub3 c (S.digitTrit z)) c

tracePair : Digit.Digit × Digit.Digit → W.V
tracePair (y , z) = S.digitWeil y , S.digitWeil z

rawFour : H.Lattice → H.Four Trit.SSPTrit → H.Four G.Point
rawFour v c = H.zip4 rawPair (pairs v) c

traceFour : H.Lattice → H.Four W.V
traceFour v = H.map4 tracePair (pairs v)

record CentreTags (xs : H.Four G.Point) : Set where
  constructor tags
  field
    first : Z.CentreResidual (S.phaseRaw (H.Four.first xs))
    second : Z.CentreResidual (S.phaseRaw (H.Four.second xs))
    third : Z.CentreResidual (S.phaseRaw (H.Four.third xs))
    fourth : Z.CentreResidual (S.phaseRaw (H.Four.fourth xs))

centres : ∀ xs → CentreTags xs → H.Four N.DuplicatedCentreNineSheet
centres (H.four a b c d) (tags e f g h) = H.four
  (Z.reopenPhaseNine (S.phaseRaw a) e)
  (Z.reopenPhaseNine (S.phaseRaw b) f)
  (Z.reopenPhaseNine (S.phaseRaw c) g)
  (Z.reopenPhaseNine (S.phaseRaw d) h)

record Source (n : Nat) : Set where
  constructor source
  field
    initial : H.History n
    displacement : H.Lattice
    reference : H.Four Trit.SSPTrit
    centreTags : CentreTags (rawFour displacement reference)
    word : List D.Direction
open Source public

raw : ∀ {n} → Source n → H.Four G.Point
raw s = rawFour (displacement s) (reference s)

fieldChart : ∀ {n} → Source n → H.Four G.Point
fieldChart s = H.map4 G.normal (raw s)

rawChart : ∀ {n} → Source n → H.Four P.FullChart
rawChart s = H.map4 P.project (raw s)

centreChart : ∀ {n} → Source n → H.Four N.DuplicatedCentreNineSheet
centreChart s = centres (raw s) (centreTags s)

fieldReopensFour : ∀ xs → H.map4 G.unNormal (H.map4 G.normal xs) ≡ xs
fieldReopensFour (H.four a b c d)
  rewrite G.normalRoundtrip a | G.normalRoundtrip b
        | G.normalRoundtrip c | G.normalRoundtrip d = refl

rawReopensFour : ∀ xs → H.map4 P.reopen (H.map4 P.project xs) ≡ xs
rawReopensFour (H.four a b c d)
  rewrite P.projectReopens a | P.projectReopens b
        | P.projectReopens c | P.projectReopens d = refl

endpoint : ∀ {n} → Source n → H.History n
endpoint {n} s = D.run n (displacement s) (word s) (initial s)

execution : ∀ {n} (s : Source n) →
  R.Executes (D.system n (displacement s)) (word s) (initial s) (endpoint s)
execution {n} s = D.runProof n (displacement s) (word s) (initial s)

traceOne : List D.Direction → W.V → W.H3
traceOne word v = S.traceFold v word (W.centre W.z)

traceVector : ∀ {n} → Source n → H.Four W.H3
traceVector s = H.map4 (traceOne (word s)) (traceFour (displacement s))

central : W.H3 → W.F3
central (W.heis a v) = a

centralSum : H.Four W.H3 → W.F3
centralSum (H.four a b c d) = ((central a ⊕ central b) ⊕ central c) ⊕ central d

-- Shared central consumer; keep individual residues too because
-- cancellations in this sum need not close any individual block.
trace : ∀ {n} → Source n → W.F3
trace s = centralSum (traceVector s)

atDepth : ∀ {n} m → Source n → Source m
atDepth m (source h v c b w) = source (H.decode4 m (H.encode4 h)) v c b w

depthIdentity : ∀ {n} (s : Source n) → atDepth n s ≡ s
depthIdentity (source h v c b w) =
  cong (λ h' → source h' v c b w) (H.decodeEncode4 h)

depthCompose : ∀ {n} k m (s : Source n) → atDepth k (atDepth m s) ≡ atDepth k s
depthCompose k m (source h v c b w) =
  cong (λ x → source (H.decode4 k x) v c b w) (H.encodeDecode4 m (H.encode4 h))

traceDepth : ∀ {n} m (s : Source n) → traceVector (atDepth m s) ≡ traceVector s
traceDepth m (source h v c b w) = refl

fieldDepth : ∀ {n} m (s : Source n) → fieldChart (atDepth m s) ≡ fieldChart s
fieldDepth m (source h v c b w) = refl

centreDepth : ∀ {n} m (s : Source n) → centreChart (atDepth m s) ≡ centreChart s
centreDepth m (source h v c b w) = refl

-- Reuse actual pointwise incidence descent for all four blocks together.
gluedTrace : ∀ {n} (l : S.LocalFamily (Source n)) v →
  S.glue (S.mapLocal traceVector l) v ≡ traceVector (S.glue l v)
gluedTrace l v = refl

gluedDepth : ∀ {n} m (l : S.LocalFamily (Source n)) v →
  S.glue (S.mapLocal (atDepth m) l) v ≡ atDepth m (S.glue l v)
gluedDepth m l v = refl

-- The selected four-block trace is not the original alternating E8
-- Fourier pairing or the actual Monster 3B source. No identity claimed.


-- The actual directional word acts on the decoded lattice; therefore
-- depth change commutes with the word, not just with the stored trace.
latticeStep : H.Lattice → D.Direction → H.Lattice → H.Lattice
latticeStep v D.expand x = H.addZ x v
latticeStep v D.divide x = D.divisionFirst v x
latticeStep v D.divideAgain x = D.divisionSecond v x

stepReopens : ∀ n v a h →
  H.encode4 (D.step n v a h) ≡ latticeStep v a (H.encode4 h)
stepReopens n v D.expand h = H.encodeDecode4 n (H.addZ (H.encode4 h) v)
stepReopens n v D.divide h = D.firstHistoryReopens n v h
stepReopens n v D.divideAgain h = D.secondHistoryReopens n v h

latticeRun : H.Lattice → List D.Direction → H.Lattice → H.Lattice
latticeRun v [] x = x
latticeRun v (a ∷ as) x = latticeRun v as (latticeStep v a x)

runReopens : ∀ n v as h →
  H.encode4 (D.run n v as h) ≡ latticeRun v as (H.encode4 h)
runReopens n v [] h = refl
runReopens n v (a ∷ as) h =
  trans (runReopens n v as (D.step n v a h))
    (cong (latticeRun v as) (stepReopens n v a h))

endpointDepth : ∀ {n} m (s : Source n) →
  endpoint (atDepth m s) ≡ H.decode4 m (H.encode4 (endpoint s))
endpointDepth {n} m (source h v c b w) =
  trans (sym (H.decodeEncode4 (D.run m v w (H.decode4 m (H.encode4 h)))))
    (cong (H.decode4 m)
      (trans (runReopens m v w (H.decode4 m (H.encode4 h)))
        (trans (cong (latticeRun v w) (H.encodeDecode4 m (H.encode4 h)))
          (sym (runReopens n v w h)))))

-- Literal incidence-port sheaf, same original four-cube facet/vertex
-- site as the selected receiver. Distinct vertices are not identified.
Port : Set
Port = S.Facet × S.Vertex

fabric : Nat → Fabric.TypedHyperfabric S.Vertex Port
fabric n = record
  { vertexStalk = λ _ → Source n
  ; edgeStalk = λ _ → Source n
  ; incidence = λ { v (f , w) → (v ≡ w) × S.OnFacet f w }
  ; restrict = λ _ s → s
  ; edgeProvenance = λ _ → "original Base369 facet and retained four-block E8 source" ∷ []
  ; edgeSalience = λ _ → 1
  ; fabricLabel = "Pleccative four-block indexed incidence ports"
  }

section : ∀ {n} → (S.Vertex → Source n) → Fabric.GlobalSection (fabric n)
section x = record
  { vertexValue = x
  ; edgeValue = λ { (f , v) → x v }
  ; compatible = λ { (refl , p) → refl }
  ; sectionReceipt = "same vertex, same complete source"
  }

-- Actual overlap matching is retained, not inferred from endpoint
-- equality. The earlier pointwise glue theorem supplies each port.
gluedSection : ∀ {n} → S.LocalFamily (Source n) → Fabric.GlobalSection (fabric n)
gluedSection l = section (S.glue l)

gluedSectionRestricts : ∀ {n} (l : S.LocalFamily (Source n)) →
  S.Matching l → ∀ f v (p : S.OnFacet f v) →
  Fabric.edgeValue (gluedSection l) (f , v) ≡ l f v p
gluedSectionRestricts l match f v p = S.glueRestricts l match f v p
