module DASHI.Cognition.PNF.X369BinaryOuterT27HyperfabricExact where

-- Existing Base369 mixed-depth, Boolean Subset4, Walsh inversion,
-- original first-Tits and indexed six-face owners. Classical finite
-- Boolean Fourier (O'Donnell), original Leech-LILA Kornienko.
-- No physical Wilson identification; this is a neural address weld.
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.List using (List; []; _∷_)
open import Data.Product using (Σ; _×_; _,_; proj₁)
open import Data.Rational using (ℚ)
open import Relation.Binary.PropositionalEquality using (cong; sym; trans)
import DASHI.Reasoning.TypedHyperfabricCore as Stalk
import DASHI.Foundations.Base369BinaryTernaryRefinement as R
import DASHI.Physics.YangMills.BalabanWilsonBooleanFourCubeExact as B
import DASHI.Physics.YangMills.BalabanBooleanFourCubeWalshCharacterExact as W
import DASHI.Physics.YangMills.BalabanBooleanFourCubeWalshInversionExact as Inv
import DASHI.Mathematics.Algebra.Ternary27FirstTitsAlbertExact as T
import DASHI.Biology.IITCubeFirstTitsSL3TranslationIntersectionExact as C
import DASHI.Cognition.PNF.X369CompletedTorusZeroZetaWeldExact as Z
import DASHI.Core.GovernedIndexedResidualCubeExact as Q
import DASHI.Core.GovernedDiagramCore as D
import DASHI.ComputerScience.BinaryBalancedTernarySubcarrierExact as Sign
import DASHI.Cognition.PNF.X369TernarySupportOrientationConsumerExact as Signed
import DASHI.Codec.BalancedTritBitFibre as Fibre
import DASHI.Foundations.SSPTritCarrier as SSP

outerCount : R.sectorCount (R.resolution23 4 0) ≡ 16
outerCount = refl

completedCount : R.sectorCount (R.resolution23 4 3) ≡ 432
completedCount = refl

record Bits4 : Set where
  constructor bits4
  field
    b0 b1 b2 b3 : Bool
open Bits4 public

encode : Bits4 → B.Subset4
encode (bits4 a b c d) = W.subsetFromBits a b c d

decode : B.Subset4 → Bits4
decode s = bits4 (B.contains B.slot0 s) (B.contains B.slot1 s)
                 (B.contains B.slot2 s) (B.contains B.slot3 s)

encodeDecode : ∀ s → encode (decode s) ≡ s
encodeDecode B.empty = refl
encodeDecode B.s0 = refl
encodeDecode B.s1 = refl
encodeDecode B.s01 = refl
encodeDecode B.s2 = refl
encodeDecode B.s02 = refl
encodeDecode B.s12 = refl
encodeDecode B.s012 = refl
encodeDecode B.s3 = refl
encodeDecode B.s03 = refl
encodeDecode B.s13 = refl
encodeDecode B.s013 = refl
encodeDecode B.s23 = refl
encodeDecode B.s023 = refl
encodeDecode B.s123 = refl
encodeDecode B.s0123 = refl

decodeEncode : ∀ bs → decode (encode bs) ≡ bs
decodeEncode (bits4 false false false false) = refl
decodeEncode (bits4 true false false false) = refl
decodeEncode (bits4 false true false false) = refl
decodeEncode (bits4 true true false false) = refl
decodeEncode (bits4 false false true false) = refl
decodeEncode (bits4 true false true false) = refl
decodeEncode (bits4 false true true false) = refl
decodeEncode (bits4 true true true false) = refl
decodeEncode (bits4 false false false true) = refl
decodeEncode (bits4 true false false true) = refl
decodeEncode (bits4 false true false true) = refl
decodeEncode (bits4 true true false true) = refl
decodeEncode (bits4 false false true true) = refl
decodeEncode (bits4 true false true true) = refl
decodeEncode (bits4 false true true true) = refl
decodeEncode (bits4 true true true true) = refl

-- The four binary sign endpoints use the original nonzero-trit
-- embedding. Face wildcard zero is a separate incidence type,
-- not an observed zero value or a missing expert.
data FaceAxis : Set where
  fixed : Bool → FaceAxis
  free : FaceAxis

faceAccepts : FaceAxis → Bool → Bool
faceAccepts free x = true
faceAccepts (fixed false) false = true
faceAccepts (fixed false) true = false
faceAccepts (fixed true) false = false
faceAccepts (fixed true) true = true

faceFreeBoth : ∀ b → faceAccepts free b ≡ true
faceFreeBoth b = refl

-- Actual mixed label carrier, not an arithmetic equality alone.
Address : Set
Address = B.Subset4 × T.TitsBasisSlot

outer : B.Subset4 → Address → Address
outer m (s , t) = W.symmetricDifference m s , t

row col sector : Address → Address
row (s , t) = s , C.rowCycleSlot t
col (s , t) = s , C.columnCycleSlot t
sector (s , t) = s , Z.sectorCycleSlot t

outerRow : ∀ m x → row (outer m x) ≡ outer m (row x)
outerRow m (s , t) = refl

outerCol : ∀ m x → col (outer m x) ≡ outer m (col x)
outerCol m (s , t) = refl

outerSector : ∀ m x → sector (outer m x) ≡ outer m (sector x)
outerSector m (s , t) = refl

rowSector : ∀ x → sector (row x) ≡ row (sector x)
rowSector (s , t) = cong (λ u → s , u) (Z.sectorRowCommute t)

rowCol : ∀ x → col (row x) ≡ row (col x)
rowCol (s , t) = cong (λ u → s , u) (sym (C.rowColumnSlotCommute t))

colSector : ∀ x → sector (col x) ≡ col (sector x)
colSector (s , t) = cong (λ u → s , u) (Z.sectorColumnCommute t)

-- Instantiate the ORIGINAL generic six-face theorem on an actual
-- binary translation and two ternary actions. All eight vertices keep
-- the complete address; arbitrary consumer applied AFTER transport.
mixedCube : B.Subset4 → Q.Cube
mixedCube m = record
  { A = Address ; B = Address ; C = Address ; D = Address
  ; E = Address ; F = Address ; H = Address ; I = Address
  ; x00 = outer m ; x10 = outer m ; x01 = outer m ; x11 = outer m
  ; y00 = row ; y10 = row ; y01 = row ; y11 = row
  ; z00 = sector ; z10 = sector ; z01 = sector ; z11 = sector
  }

mixedFaces : ∀ m → Q.Faces (mixedCube m)
mixedFaces m = record
  { Rxy0 = λ _ → ⊤ ; Rxz0 = λ _ → ⊤ ; Ryz0 = λ _ → ⊤
  ; Rxy1 = λ _ → ⊤ ; Rxz1 = λ _ → ⊤ ; Ryz1 = λ _ → ⊤ }

mixedExact : ∀ m → Q.ExactFaces (mixedCube m) (mixedFaces m)
mixedExact m = record
  { pxy0 = D.commutingSquareWitness (outerRow m)
  ; pxz0 = D.commutingSquareWitness (outerSector m)
  ; pyz0 = D.commutingSquareWitness rowSector
  ; pxy1 = D.commutingSquareWitness (outerRow m)
  ; pxz1 = D.commutingSquareWitness (outerSector m)
  ; pyz1 = D.commutingSquareWitness rowSector }

mixedConsumer : ∀ {Y : Set} m (consume : Address → Y) x →
  consume (Q.xyz (mixedCube m) x) ≡ consume (Q.zyx (mixedCube m) x)
mixedConsumer m consume x = cong consume (Q.xyz-zyx (mixedExact m) x)

-- Actual Walsh inverse independently at EACH inner first-Tits slot.
-- No loss of outer DC, cross-degree couplings or nonconstant modes.
Field : Set
Field = Address → ℚ

coeff : Field → T.TitsBasisSlot → B.Subset4 → ℚ
coeff f t = W.walshCoefficient (λ s → f (s , t))

reopen : Field → Address → ℚ
reopen f (s , t) = Inv.walshReconstruct (λ u → f (u , t)) s

outerWalshBidiAt : ∀ f x → reopen f x ≡ f x
outerWalshBidiAt f (s , t) = Inv.walshReconstructionExact (λ u → f (u , t)) s

-- Time/history/authority remain explicit payloads; we do not
-- infer a time evolution from a static binary address change.
retainIndex : ∀ {K : Set} → (Address → Address) → K × Address → K × Address
retainIndex act (k , x) = k , act x

indexedOuterRow : ∀ {K : Set} m (x : K × Address) →
  retainIndex row (retainIndex (outer m) x) ≡
  retainIndex (outer m) (retainIndex row x)
indexedOuterRow m (k , x) = cong (λ u → k , u) (outerRow m x)


-- Actual four-bit group law through the original Subset4 map.
xorBits : Bits4 → Bits4 → Bits4
xorBits (bits4 a b c d) (bits4 e f g h) =
  bits4 (W._xor_ a e) (W._xor_ b f) (W._xor_ c g) (W._xor_ d h)

decodeDifference : ∀ m n →
  decode (W.symmetricDifference m n) ≡ xorBits (decode m) (decode n)
decodeDifference m n = decodeEncode (xorBits (decode m) (decode n))

decodeInjective : ∀ {m n} → decode m ≡ decode n → m ≡ n
decodeInjective {m} {n} p =
  trans (sym (encodeDecode m)) (trans (cong encode p) (encodeDecode n))

bitAssoc : ∀ a b c →
  W._xor_ (W._xor_ a b) c ≡ W._xor_ a (W._xor_ b c)
bitAssoc false false false = refl
bitAssoc true false false = refl
bitAssoc false true false = refl
bitAssoc true true false = refl
bitAssoc false false true = refl
bitAssoc true false true = refl
bitAssoc false true true = refl
bitAssoc true true true = refl

bitsAssoc : ∀ a b c → xorBits (xorBits a b) c ≡ xorBits a (xorBits b c)
bitsAssoc (bits4 a b c d) (bits4 e f g h) (bits4 i j k l)
  rewrite bitAssoc a e i | bitAssoc b f j | bitAssoc c g k | bitAssoc d h l = refl

differenceAssoc : ∀ a b c →
  W.symmetricDifference (W.symmetricDifference a b) c
  ≡ W.symmetricDifference a (W.symmetricDifference b c)
differenceAssoc a b c = decodeInjective (proof a b c)
  where
  proof : ∀ a b c →
    decode (W.symmetricDifference (W.symmetricDifference a b) c)
    ≡ decode (W.symmetricDifference a (W.symmetricDifference b c))
  proof a b c
    rewrite decodeDifference (W.symmetricDifference a b) c
          | decodeDifference a b
          | decodeDifference a (W.symmetricDifference b c)
          | decodeDifference b c = bitsAssoc (decode a) (decode b) (decode c)

outerCompose : ∀ a b x →
  outer a (outer b x) ≡ outer (W.symmetricDifference a b) x
outerCompose a b (s , t) = cong (λ u → u , t) (sym (differenceAssoc a b s))

outerTwice : ∀ a x → outer a (outer a x) ≡ x
outerTwice a (s , t)
  rewrite sym (differenceAssoc a a s)
        | W.symmetricDifferenceSelf a | W.symmetricDifferenceEmptyLeft s = refl

outerCommute : ∀ a b x → outer a (outer b x) ≡ outer b (outer a x)
outerCommute a b x =
  trans (outerCompose a b x)
    (trans (cong (λ m → outer m x) (W.symmetricDifferenceCommutative a b))
           (sym (outerCompose b a x)))


-- Interpret the ACTUAL Subset4 index as a signed endpoint chart.
-- This is the full-support fibre of the ternary address projection,
-- not the sixteen-element support-mask base of that projection.
bitSign : Bool → Fibre.Sign
bitSign false = Fibre.negativeSign
bitSign true = Fibre.positiveSign

cornerSigns : Bits4 → List Fibre.Sign
cornerSigns (bits4 a b c d) =
  bitSign a ∷ bitSign b ∷ bitSign c ∷ bitSign d ∷ []

nativeCornerWord : B.Subset4 → List SSP.SSPTrit
nativeCornerWord s = Signed.cornerWord (cornerSigns (decode s))

nativeCornerAllOccupied : ∀ s →
  Signed.wordSupport (nativeCornerWord s) ≡ true ∷ true ∷ true ∷ true ∷ []
nativeCornerAllOccupied s with decode s
... | bits4 a b c d = Signed.cornerWordSupport (cornerSigns (bits4 a b c d))

nativeCornerSupportCannotDistinguish : ∀ s t →
  Signed.wordSupport (nativeCornerWord s) ≡
  Signed.wordSupport (nativeCornerWord t)
nativeCornerSupportCannotDistinguish s t =
  trans (nativeCornerAllOccupied s) (sym (nativeCornerAllOccupied t))


-- Actual dependent face incidence over the signed endpoint chart.
-- Edge is an incidence port (face, address), not a claim that
-- different corner values agree on a single scalar stalk.
record Face4 : Set where
  constructor face4
  field a0 a1 a2 a3 : FaceAxis
open Face4 public

faceMatches : Face4 → Bits4 → Set
faceMatches (face4 a b c d) (bits4 u v w z) =
  (faceAccepts a u ≡ true) × ((faceAccepts b v ≡ true) ×
  ((faceAccepts c w ≡ true) × (faceAccepts d z ≡ true)))

FacePort : Set
FacePort = Face4 × Address

portIncidence : Address → FacePort → Set
portIncidence x (f , y) = (x ≡ y) × faceMatches f (decode (proj₁ y))

-- Instantiate the existing typed sheaf-like fabric owner with
-- dependent payloads. Unknown interior samples are not vertices of
-- this native chart. Optional DC / source history / model revision
-- may be retained in the dependent Payload, never invented.
nativeStalkFabric : (Payload : Address → Set) → Stalk.TypedHyperfabric Address FacePort
nativeStalkFabric Payload = record
  { vertexStalk = Payload
  ; edgeStalk = λ e → Payload (portAddress e)
  ; incidence = portIncidence
  ; restrict = restrictPort
  ; edgeProvenance = λ _ → "X369 actual signed corner incidence" ∷ []
  ; edgeSalience = λ _ → 1
  ; fabricLabel = "indexed native outer / T27 incidence ports"
  }
  where
  portAddress : FacePort → Address
  portAddress (_ , y) = y

  restrictPort : ∀ {x e} → portIncidence x e → Payload x → Payload (portAddress e)
  restrictPort {e = (_ , y)} (refl , _) value = value

nativeStalkSection :
  (Payload : Address → Set) → ((x : Address) → Payload x) →
  Stalk.GlobalSection (nativeStalkFabric Payload)
nativeStalkSection Payload valueAt = record
  { vertexValue = valueAt
  ; edgeValue = λ { (_ , y) → valueAt y }
  ; compatible = λ { {edge = (_ , y)} (refl , _) → refl }
  ; sectionReceipt = "same-address incidence restriction; no cross-corner equality"
  }

allFreePort : ∀ x → portIncidence x (face4 free free free free , x)
allFreePort (s , t) with decode s
... | bits4 a b c d = refl , (refl , (refl , refl))


-- Actual native-face cover: local sections retain the payload TYPE at
-- each signed address. A coverage witness picks an incident face for
-- every address. Overlap equality concerns that SAME address, not
-- equality of distinct corners or a fabricated interior sample.
module NativeFaceCover (Payload : Address → Set) where

  LocalSection : Set
  LocalSection = (f : Face4) (x : Address) →
    faceMatches f (decode (proj₁ x)) → Payload x

  Compatible : LocalSection → Set
  Compatible local = (f g : Face4) (x : Address) →
    (i : faceMatches f (decode (proj₁ x))) →
    (j : faceMatches g (decode (proj₁ x))) →
    local f x i ≡ local g x j

  Coverage : Set
  Coverage = (x : Address) →
    Σ Face4 (λ f → faceMatches f (decode (proj₁ x)))

  glue : Coverage → LocalSection → (x : Address) → Payload x
  glue cover local x with cover x
  ... | f , i = local f x i

  restrictGlue : (cover : Coverage) (local : LocalSection) →
    Compatible local → (f : Face4) (x : Address) →
    (i : faceMatches f (decode (proj₁ x))) →
    glue cover local x ≡ local f x i
  restrictGlue cover local compatible f x i with cover x
  ... | g , j = compatible g f x j i

  gluedSection : Coverage → LocalSection →
    Stalk.GlobalSection (nativeStalkFabric Payload)
  gluedSection cover local = nativeStalkSection Payload (glue cover local)

  -- A second choice of covering face yields the same address value,
  -- provided the original overlap condition is paid.
  coverIndependent : (c d : Coverage) (local : LocalSection) →
    Compatible local → (x : Address) →
    glue c local x ≡ glue d local x
  coverIndependent c d local compatible x with c x | d x
  ... | f , i | g , j = compatible f g x i j
