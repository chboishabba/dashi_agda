module DASHI.Mathematics.CrossPollination.PleccativeIndexedFacetSheafExact where

-- Original four direction/two orientation labels. Selected 4D cube
-- atlas, not a claim that original spatial P3^3 has eight outer faces.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.List using (List; []; _∷_)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; sym; trans)
import DASHI.Foundations.Base369FaceSheetPunctureIncidenceIdentityExact as A
import DASHI.Foundations.StageValuationBundleAtlas as B
import DASHI.Mathematics.CrossPollination.PleccativePuncturedFacetIncidenceExact as P
import DASHI.Mathematics.CrossPollination.PleccativeGF27FrobeniusWeldExact as G
import DASHI.Mathematics.CrossPollination.PleccativeRamifiedDivisionExact as D
import DASHI.Cognition.Teleodynamics.T5E8RamifiedHistoryExact as H
import DASHI.Moonshine.OggSSPP2BalancedTernaryPuncturedPlaneExact as N
import DASHI.Moonshine.OggSSPP2TrialecticNineCentreResidualBidiExact as Z
import DASHI.Moonshine.OggSSPEllipticNineWeilHeisenbergFiniteActionExact as W
import DASHI.Core.AdmissibleReachability as R
import DASHI.Mathematics.CrossPollination.PleccativeDivisionWeilTraceExact as T
import DASHI.Analysis.GeometricFourierRamifiedDigitInductionExact as Digit
import DASHI.Foundations.SSPTritCarrier as S
import DASHI.Foundations.Base369Ternary27HypervoxelFabricGeometryExact as C
import DASHI.Moonshine.Griess1990Moufang81IbrahimProjective13Exact as F
import Data.Fin.Base as Fin
import Data.Vec as Vec
import Base369 as Base

Facet : Set
Facet = P.Facet

Vertex : Set
Vertex = A.FaceDirection4 → A.FaceEndpointOrientation2

OnFacet : Facet → Vertex → Set
OnFacet (d , e) v = v d ≡ e

-- Chosen covering facet of each vertex, using actual direction type.
cover : Vertex → Facet
cover v = A.horizontalDirection , v A.horizontalDirection

coverContains : ∀ v → OnFacet (cover v) v
coverContains v = refl

-- Only values on the incident vertices are observations. Compatibility
-- is actual equality on every shared vertex, including proof witnesses.
LocalFamily : Set → Set
LocalFamily X = (f : Facet) → (v : Vertex) → OnFacet f v → X

Matching : ∀ {X} → LocalFamily X → Set
Matching l = ∀ f g v (p : OnFacet f v) (q : OnFacet g v) →
  l f v p ≡ l g v q

glue : ∀ {X} → LocalFamily X → Vertex → X
glue l v = l (cover v) v (coverContains v)

restrict : ∀ {X} → (Vertex → X) → LocalFamily X
restrict x f v p = x v

glueRestricts : ∀ {X} (l : LocalFamily X) → Matching l →
  ∀ f v (p : OnFacet f v) → restrict (glue l) f v p ≡ l f v p
glueRestricts l match f v p = match (cover v) f v (coverContains v) p

restrictMatches : ∀ {X} (x : Vertex → X) → Matching (restrict x)
restrictMatches x f g v p q = refl

glueUniquePointwise : ∀ {X} (l : LocalFamily X) (x : Vertex → X) →
  (∀ f v (p : OnFacet f v) → x v ≡ l f v p) →
  ∀ v → x v ≡ glue l v
glueUniquePointwise l x agrees v = agrees (cover v) v (coverContains v)

mapLocal : ∀ {X Y} → (X → Y) → LocalFamily X → LocalFamily Y
mapLocal h l f v p = h (l f v p)

mapMatching : ∀ {X Y} (h : X → Y) (l : LocalFamily X) →
  Matching l → Matching (mapLocal h l)
mapMatching h l m f g v p q = cong h (m f g v p q)

mapGlue : ∀ {X Y} (h : X → Y) (l : LocalFamily X) v →
  glue (mapLocal h l) v ≡ h (glue l v)
mapGlue h l v = refl

-- Exact source history and word. The endpoint and phase are derived
-- from the retained source, not free unverified copies.
record Receipt (n : Nat) : Set where
  constructor receipt
  field
    raw : G.Point
    markedCentre : N.DuplicatedCentreNineSheet
    initialHistory : H.History n
    displacement : H.Lattice
    word : List D.Direction
    traceInput : W.V
open Receipt public

rawChart : ∀ {n} → Receipt n → P.FullChart
rawChart r = P.project (raw r)

fieldChart : ∀ {n} → Receipt n → G.Point
fieldChart r = G.normal (raw r)

endpoint : ∀ {n} → Receipt n → H.History n
endpoint {n} r = D.run n (displacement r) (word r) (initialHistory r)

execution : ∀ {n} (r : Receipt n) →
  R.Executes (D.system n (displacement r)) (word r) (initialHistory r) (endpoint r)
execution {n} r = D.runProof n (displacement r) (word r) (initialHistory r)

-- The centre constructor reopens through the original dependent residual.
centreReopens : ∀ {n} (r : Receipt n) →
  Z.reopenPhaseNine (Z.projectToPhaseNine (markedCentre r))
    (Z.centreResidualOf (markedCentre r)) ≡ markedCentre r
centreReopens r = Z.reopenPhaseNineExact (markedCentre r)

fieldReopens : ∀ {n} (r : Receipt n) → G.unNormal (fieldChart r) ≡ raw r
fieldReopens r = G.normalRoundtrip (raw r)

rawReopens : ∀ {n} (r : Receipt n) → P.reopen (rawChart r) ≡ raw r
rawReopens r = P.projectReopens (raw r)

-- Reindex the entire digit/tail history, not a lossy finite quotient.
atDepth : ∀ {n} m → Receipt n → Receipt m
atDepth m (receipt raw centre h v w t) =
  receipt raw centre (H.decode4 m (H.encode4 h)) v w t

depthReopens : ∀ {n} m (r : Receipt n) →
  H.encode4 (initialHistory (atDepth m r)) ≡ H.encode4 (initialHistory r)
depthReopens m (receipt raw centre h v w t) = H.encodeDecode4 m (H.encode4 h)

depthIdentity : ∀ {n} (r : Receipt n) → atDepth n r ≡ r
depthIdentity (receipt raw centre h v w t) =
  cong (λ h' → receipt raw centre h' v w t) (H.decodeEncode4 h)

depthCompose : ∀ {n} k m (r : Receipt n) →
  atDepth k (atDepth m r) ≡ atDepth k r
depthCompose k m (receipt raw centre h v w t) =
  cong (λ x → receipt raw centre (H.decode4 k x) v w t)
    (H.encodeDecode4 m (H.encode4 h))

depthWord : ∀ {n} m (r : Receipt n) → word (atDepth m r) ≡ word r
depthWord m (receipt raw centre h v w t) = refl

-- Naturality of glued receipts under exact depth change.
depthGlue : ∀ {n} m (l : LocalFamily (Receipt n)) v →
  glue (mapLocal (atDepth m) l) v ≡ atDepth m (glue l v)
depthGlue m l v = refl

-- Original BundleSheaf interface: actual facet-indexed payload with a
-- common source receipt. This is in addition to the overlap theorem above.
Global : Set → Set → Set
Global X Q = (Facet → X) × Q

Local : Set → Set → Set
Local X Q = X × Q

sameSource : ∀ {X Q} → (Facet → Local X Q) → Set
sameSource l = ∀ f → proj₂ (l f) ≡ proj₂ (l (A.horizontalDirection , A.positiveEndpoint))

bundle : ∀ {X Q} → B.BundleSheaf Facet (Local X Q) (Global X Q)
bundle = record
  { restrict = λ { (values , source) f → values f , source }
  ; compatible = sameSource
  ; glue = λ l m → (λ f → proj₁ (l f)) , proj₂ (l (A.horizontalDirection , A.positiveEndpoint))
  ; glueRestricts = λ l m f → cong₂ _,_ refl (sym (m f))
  }

-- This source record retains distinct source operands (no assertion
-- that traceInput or markedCentre are canonical functions of raw).
-- Their same-object identification requires an additional producer.


-- An executable same-source selection: first original Eisenstein
-- block, first two ramified digits, plus the retained reference.
-- y=a+b, z=-b conjugates the raw relative phase to the signed shear.
digitTrit : Digit.Digit → S.SSPTrit
digitTrit Fin.zero = S.sspZero
digitTrit (Fin.suc Fin.zero) = S.sspPosOne
digitTrit (Fin.suc (Fin.suc Fin.zero)) = S.sspNegOne

digitWeil : Digit.Digit → W.F3
digitWeil Fin.zero = W.z
digitWeil (Fin.suc Fin.zero) = W.p
digitWeil (Fin.suc (Fin.suc Fin.zero)) = W.m

selectedDigits : H.Lattice → Digit.Digit × Digit.Digit
selectedDigits v with H.Four.first (H.digits4 2 v)
... | y Vec.∷ z Vec.∷ Vec.[] = y , z

selectedRaw : H.Lattice → S.SSPTrit → G.Point
selectedRaw v c with selectedDigits v
... | y , z =
  C.ternary27Point (F.add3 (F.add3 (digitTrit y) (digitTrit z)) c)
    (F.sub3 c (digitTrit z)) c

selectedTraceInput : H.Lattice → W.V
selectedTraceInput v with selectedDigits v
... | y , z = digitWeil y , digitWeil z

phaseRaw : G.Point → Base.TriTruth × Base.TriTruth
phaseRaw raw with G.difference raw
... | a , b = S.toTriTruth a , S.toTriTruth b

-- Centre tag comes from the original dependent residual family, not
-- an unrelated independent choice off the zero locus.
linkedReceipt : ∀ {n} (h : H.History n) (v : H.Lattice)
  (c : S.SSPTrit) → Z.CentreResidual (phaseRaw (selectedRaw v c)) →
  List D.Direction → Receipt n
linkedReceipt h v c branch word =
  receipt (selectedRaw v c) (Z.reopenPhaseNine (phaseRaw (selectedRaw v c)) branch)
    h v word (selectedTraceInput v)

-- Compute the ordered central product from the SAME retained word.
traceStep : W.V → D.Direction → W.H3
traceStep v D.expand = W.heis W.z v
traceStep v D.divide = W.heis W.z (T.rotateDigit v)
traceStep v D.divideAgain = W.heis W.z (T.rotateDigit (T.rotateDigit v))

traceFold : W.V → List D.Direction → W.H3 → W.H3
traceFold v [] state = state
traceFold v (a ∷ as) state = traceFold v as (W.hprod state (traceStep v a))

traceWord : ∀ {n} → Receipt n → W.H3
traceWord r = traceFold (traceInput r) (word r) (W.centre W.z)

traceDepth : ∀ {n} m (r : Receipt n) →
  traceWord (atDepth m r) ≡ traceWord r
traceDepth m (receipt raw centre h v w t) = refl

linkedDepth : ∀ {n} m (h : H.History n) v c branch word →
  atDepth m (linkedReceipt h v c branch word) ≡
    linkedReceipt (H.decode4 m (H.encode4 h)) v c branch word
linkedDepth m h v c branch word = refl
