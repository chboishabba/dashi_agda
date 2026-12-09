module DASHI.Mathematics.CrossPollination.PleccativeC6IndexedCubeExact where

-- Reuse the original governed six-face theorem, original HexTruth
-- half-turn and original support/sign codec. The finite chamber action
-- is a selected regular C6 chart; actual lattice action verification is
-- separate in check_pleccative_mixed_glue_cube.py.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.List using (List; []; _∷_)
open import Data.Product using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; sym; trans)
import Base369 as Base
import DASHI.Foundations.Base369MobiusTransport as M
import DASHI.Foundations.Base369BinaryTernaryRefinement as R
import DASHI.Core.GovernedIndexedResidualCubeExact as C
import DASHI.Core.GovernedDiagramCore as G
import DASHI.Biology.SelfIndexingHyperfabricTetrationExact as H
import DASHI.Mathematics.CrossPollination.PleccativeGF27FrobeniusWeldExact as F
import DASHI.Foundations.Base369Ternary27HypervoxelFabricGeometryExact as P
import DASHI.Moonshine.Griess1990Moufang81IbrahimProjective13Exact as A
import DASHI.Codec.TriadicMaskSignFactorization as Mask
import DASHI.Codec.TriadicMaskSignSSPBridge as Bridge
import DASHI.Cognition.Teleodynamics.T5E8RamifiedHistoryExact as E
import DASHI.Foundations.SSPTritCarrier as S
open import Data.Empty using (⊥)

-- +4 mod6 advances mod3 and preserves mod2. The original Smith +3
-- half-turn is reused verbatim; CRT parity is not the original high-half
-- orientation observer. No identification with modular reflection.
phase : Base.HexTruth → Base.HexTruth
phase Base.hex-0 = Base.hex-4
phase Base.hex-1 = Base.hex-5
phase Base.hex-2 = Base.hex-0
phase Base.hex-3 = Base.hex-1
phase Base.hex-4 = Base.hex-2
phase Base.hex-5 = Base.hex-3

phaseCube : ∀ h → phase (phase (phase h)) ≡ h
phaseCube Base.hex-0 = refl
phaseCube Base.hex-1 = refl
phaseCube Base.hex-2 = refl
phaseCube Base.hex-3 = refl
phaseCube Base.hex-4 = refl
phaseCube Base.hex-5 = refl

chamberCommute : ∀ h → M.mobiusTransport (phase h) ≡ phase (M.mobiusTransport h)
chamberCommute Base.hex-0 = refl
chamberCommute Base.hex-1 = refl
chamberCommute Base.hex-2 = refl
chamberCommute Base.hex-3 = refl
chamberCommute Base.hex-4 = refl
chamberCommute Base.hex-5 = refl

antipode : F.Point → F.Point
antipode (P.ternary27Point p n t) = P.ternary27Point (A.neg3 p) (A.neg3 n) (A.neg3 t)

rawCommute : ∀ x → antipode (F.rotateRaw x) ≡ F.rotateRaw (antipode x)
rawCommute (P.ternary27Point p n t) = refl

-- Generic literal 8-vertex cube: two commuting source actions and an
-- exact (possibly heterogeneous) reversible chart on the third axis.
module Transport {X Y : Set}
  (p q : X → X)
  (encode : X → Y) (decode : Y → X)
  (left : ∀ x → decode (encode x) ≡ x)
  (commute : ∀ x → q (p x) ≡ p (q x)) where

  lift : (X → X) → Y → Y
  lift act y = encode (act (decode y))

  liftSquare : ∀ act x → lift act (encode x) ≡ encode (act x)
  liftSquare act x = cong (λ z → encode (act z)) (left x)

  liftCommute : ∀ y → lift q (lift p y) ≡ lift p (lift q y)
  liftCommute y = trans (liftSquare q (p (decode y)))
    (trans (cong encode (commute (decode y))) (sym (liftSquare p (q (decode y)))))

  cube : C.Cube
  cube = record
    { A = X ; B = X ; C = X ; D = X
    ; E = Y ; F = Y ; H = Y ; I = Y
    ; x00 = p ; x10 = p ; x01 = lift p ; x11 = lift p
    ; y00 = q ; y10 = q ; y01 = lift q ; y11 = lift q
    ; z00 = encode ; z10 = encode ; z01 = encode ; z11 = encode
    }

  faces : C.Faces cube
  faces = record
    { Rxy0 = λ _ → ⊤ ; Rxz0 = λ _ → ⊤ ; Ryz0 = λ _ → ⊤
    ; Rxy1 = λ _ → ⊤ ; Rxz1 = λ _ → ⊤ ; Ryz1 = λ _ → ⊤ }

  exact : C.ExactFaces cube faces
  exact = record
    { pxy0 = G.commutingSquareWitness commute
    ; pxz0 = G.commutingSquareWitness (λ x → sym (liftSquare p x))
    ; pyz0 = G.commutingSquareWitness (λ x → sym (liftSquare q x))
    ; pxy1 = G.commutingSquareWitness liftCommute
    ; pxz1 = G.commutingSquareWitness (λ x → sym (liftSquare p x))
    ; pyz1 = G.commutingSquareWitness (λ x → sym (liftSquare q x))
    }

  endpoint : ∀ x → C.xyz cube x ≡ C.zyx cube x
  endpoint = C.xyz-zyx exact

  terminalReopen : ∀ x → decode (C.xyz cube x) ≡ q (p x)
  terminalReopen x = left (q (p x))

  -- Typed path attachment to the ORIGINAL Hyperfibre interface.
  data Vertex : Set where
    a b c d e f h i : Vertex

  State : Vertex → Set
  State a = X
  State b = X
  State c = X
  State d = X
  State e = Y
  State f = Y
  State h = Y
  State i = Y

  data Edge : Vertex → Vertex → Set where
    ab : Edge a b
    cd : Edge c d
    ef : Edge e f
    hi : Edge h i
    ac : Edge a c
    bd : Edge b d
    eh : Edge e h
    fi : Edge f i
    ae : Edge a e
    bf : Edge b f
    ch : Edge c h
    di : Edge d i

  move : ∀ {u v} → Edge u v → State u → State v
  move ab = C.x00 cube
  move cd = C.x10 cube
  move ef = C.x01 cube
  move hi = C.x11 cube
  move ac = C.y00 cube
  move bd = C.y10 cube
  move eh = C.y01 cube
  move fi = C.y11 cube
  move ae = C.z00 cube
  move bf = C.z10 cube
  move ch = C.z01 cube
  move di = C.z11 cube

  data Path : Vertex → Vertex → Set where
    done : ∀ {u} → Path u u
    next : ∀ {u v w} → Edge u v → Path v w → Path u w

  walk : ∀ {u v} → Path u v → State u → State v
  walk done x = x
  walk (next edge tail) x = walk tail (move edge x)

  reopenAt : (v : Vertex) → State v → X
  reopenAt a x = x
  reopenAt b x = x
  reopenAt c x = x
  reopenAt d x = x
  reopenAt e x = decode x
  reopenAt f x = decode x
  reopenAt h x = decode x
  reopenAt i x = decode x

  hyperfibre : ∀ {Residual : Set} → (X → Residual) → H.Hyperfibre State
  hyperfibre {Residual} observe = H.hyperfibre (λ _ → Residual) Path walk
    (λ {source} {target} p x → observe (reopenAt target (walk p x)))
    (λ _ → H.resolution3)

  xyzPath zyxPath : Path a i
  xyzPath = next ab (next bd (next di done))
  zyxPath = next ae (next eh (next hi done))

  pathEndpoints : ∀ x → walk xyzPath x ≡ walk zyxPath x
  pathEndpoints = endpoint

  pathDistinct : xyzPath ≡ zyxPath → ⊥
  pathDistinct ()

  pathResidualAgrees : ∀ {Residual : Set} (observe : X → Residual) x →
    observe (reopenAt i (walk xyzPath x)) ≡ observe (reopenAt i (walk zyxPath x))
  pathResidualAgrees observe x = cong (λ y → observe (decode y)) (pathEndpoints x)

-- The original support/sign codec on the raw ternary point, with the
-- chamber retained. Both raw and factorized carriers have the zero.
Raw : Set
Raw = Base.HexTruth × F.Point

Factored : Set
Factored = Base.HexTruth × Mask.Triple Mask.FactorizedTrit

encodeRaw : Raw → Factored
encodeRaw (h , P.ternary27Point p n t) =
  h , Mask.triple (Bridge.encodeSSPTrit p) (Bridge.encodeSSPTrit n) (Bridge.encodeSSPTrit t)

decodeRaw : Factored → Raw
decodeRaw (h , Mask.triple p n t) =
  h , P.ternary27Point (Bridge.decodeSSPTrit p) (Bridge.decodeSSPTrit n) (Bridge.decodeSSPTrit t)

rawLeft : ∀ x → decodeRaw (encodeRaw x) ≡ x
rawLeft (h , P.ternary27Point p n t)
  rewrite Bridge.decodeSSP-encodeSSP p | Bridge.decodeSSP-encodeSSP n
        | Bridge.decodeSSP-encodeSSP t = refl

rawRight : ∀ x → encodeRaw (decodeRaw x) ≡ x
rawRight (h , Mask.triple p n t)
  rewrite Bridge.encodeSSP-decodeSSP p | Bridge.encodeSSP-decodeSSP n
        | Bridge.encodeSSP-decodeSSP t = refl

pRaw qRaw : Raw → Raw
pRaw (h , x) = phase h , F.rotateRaw x
qRaw (h , x) = M.mobiusTransport h , antipode x

commuteRaw : ∀ x → qRaw (pRaw x) ≡ pRaw (qRaw x)
commuteRaw (h , x) = cong₂ _,_ (chamberCommute h) (rawCommute x)

module RawCube = Transport pRaw qRaw encodeRaw decodeRaw rawLeft commuteRaw

-- Independent 2^a3^b refinement and phase transport instantiate the
-- same original governed cube, with no equation of binary/ternary depth.
Mixed : Set
Mixed = Base.HexTruth × R.Resolution23

binary ternary chamber : Mixed → Mixed
binary (h , r) = h , R.binaryRefine r
ternary (h , r) = h , R.ternaryRefine r
chamber (h , r) = phase h , r

bt : ∀ x → ternary (binary x) ≡ binary (ternary x)
bt (h , r) = cong (λ s → h , s) (sym (R.binary-ternary-refinement-commutes r))

bc : ∀ x → chamber (binary x) ≡ binary (chamber x)
bc (h , r) = refl

tc : ∀ x → chamber (ternary x) ≡ ternary (chamber x)
tc (h , r) = refl

mixedCube : C.Cube
mixedCube = record
  { A = Mixed ; B = Mixed ; C = Mixed ; D = Mixed
  ; E = Mixed ; F = Mixed ; H = Mixed ; I = Mixed
  ; x00 = binary ; x10 = binary ; x01 = binary ; x11 = binary
  ; y00 = ternary ; y10 = ternary ; y01 = ternary ; y11 = ternary
  ; z00 = chamber ; z10 = chamber ; z01 = chamber ; z11 = chamber }

mixedFaces : C.Faces mixedCube
mixedFaces = record
  { Rxy0 = λ _ → ⊤ ; Rxz0 = λ _ → ⊤ ; Ryz0 = λ _ → ⊤
  ; Rxy1 = λ _ → ⊤ ; Rxz1 = λ _ → ⊤ ; Ryz1 = λ _ → ⊤ }

mixedExact : C.ExactFaces mixedCube mixedFaces
mixedExact = record
  { pxy0 = G.commutingSquareWitness bt ; pxz0 = G.commutingSquareWitness bc
  ; pyz0 = G.commutingSquareWitness tc ; pxy1 = G.commutingSquareWitness bt
  ; pxz1 = G.commutingSquareWitness bc ; pyz1 = G.commutingSquareWitness tc }

mixedEndpoint : ∀ x → C.xyz mixedCube x ≡ C.zyx mixedCube x
mixedEndpoint = C.xyz-zyx mixedExact

-- Actual history rechart on the original full digit/tail carrier.
depth : ∀ {n} m → E.History n → E.History m
depth m h = E.decode4 m (E.encode4 h)

depthReopens : ∀ {n} m (h : E.History n) →
  E.encode4 (depth m h) ≡ E.encode4 h
depthReopens m h = E.encodeDecode4 m (E.encode4 h)

depthComposes : ∀ {n} k m (h : E.History n) →
  depth k (depth m h) ≡ depth k h
depthComposes k m h = cong (E.decode4 k) (depthReopens m h)


-- The retained chamber and actual selected reference trit, computed
-- from the reopened raw point; no assumption of minimality.
referenceResidual : Raw → Base.HexTruth × S.SSPTrit
referenceResidual (h , P.ternary27Point p n t) = h , t

rawHyperfibre : H.Hyperfibre RawCube.State
rawHyperfibre = RawCube.hyperfibre referenceResidual

-- Match the original history/time/depth/Frobenius/version index. This
-- assigns the certified local diagram, not arbitrary cross-time dynamics.
indexedRawHyperfibre : ∀ {History Time Depth Frob Version : Set} →
  C.Index History Time Depth Frob Version → H.Hyperfibre RawCube.State
indexedRawHyperfibre k = rawHyperfibre
