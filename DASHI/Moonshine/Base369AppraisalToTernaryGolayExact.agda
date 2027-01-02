module DASHI.Moonshine.Base369AppraisalToTernaryGolayExact where

------------------------------------------------------------------------
-- BASE369 APPRAISAL FIBRE -> EXPLICIT TERNARY GOLAY [12,6,6] CODE
--
-- This is an exact finite coordinate theorem:
--
--   AppraisalFibrePoint
--     = T^3 × T^3
--     = six SSP trits
--     -> six TriTruth message coordinates
--     -> ExplicitCode729.encode
--     -> one of the 729 explicit [12,6,6]_3 codewords.
--
-- It is stronger than 729 = 3^6: the source and message carriers have
-- an explicit BIDI, and the Golay systematic left inverse reopens the
-- source appraisal point after encoding.
--
-- It does NOT claim that the X369 carrier is already an M12 action,
-- a Leech lattice, a Monster representation, or a Griess-algebra
-- subrepresentation.  Those require separate action/intertwiner data.
------------------------------------------------------------------------

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)

import DASHI.Foundations.Base369Ternary27HypervoxelFabricGeometryExact as H
import DASHI.Foundations.SSPTritCarrier as SSP
import DASHI.Foundations.TernaryGolay.CodeBoundary as Code
import DASHI.Foundations.TernaryGolay.ExplicitCode729 as Golay

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl yz = yz

cong :
  ∀ {A B : Set} (f : A → B) {x y : A} →
  x ≡ y → f x ≡ f y
cong f refl = refl


------------------------------------------------------------------------
-- Coordinate BIDI between the two six-trit carriers.
------------------------------------------------------------------------

appraisalToMessage :
  H.AppraisalFibrePoint →
  Code.Message6
appraisalToMessage
  (H.appraisalFibrePoint
    (H.ternary27Point a b c)
    (H.ternary27Point d e f)) =
  Code.vec6
    (SSP.toTriTruth a)
    (SSP.toTriTruth b)
    (SSP.toTriTruth c)
    (SSP.toTriTruth d)
    (SSP.toTriTruth e)
    (SSP.toTriTruth f)

messageToAppraisal :
  Code.Message6 →
  H.AppraisalFibrePoint
messageToAppraisal
  (Code.vec6 a b c d e f) =
  H.appraisalFibrePoint
    (H.ternary27Point
      (SSP.fromTriTruth a)
      (SSP.fromTriTruth b)
      (SSP.fromTriTruth c))
    (H.ternary27Point
      (SSP.fromTriTruth d)
      (SSP.fromTriTruth e)
      (SSP.fromTriTruth f))

messageToAppraisalRoundTrip :
  (message : Code.Message6) →
  appraisalToMessage (messageToAppraisal message) ≡ message
messageToAppraisalRoundTrip
  (Code.vec6 a b c d e f)
  rewrite
    SSP.toTriTruth-fromTriTruth a
    | SSP.toTriTruth-fromTriTruth b
    | SSP.toTriTruth-fromTriTruth c
    | SSP.toTriTruth-fromTriTruth d
    | SSP.toTriTruth-fromTriTruth e
    | SSP.toTriTruth-fromTriTruth f = refl

appraisalToMessageRoundTrip :
  (point : H.AppraisalFibrePoint) →
  messageToAppraisal (appraisalToMessage point) ≡ point
appraisalToMessageRoundTrip
  (H.appraisalFibrePoint
    (H.ternary27Point a b c)
    (H.ternary27Point d e f))
  rewrite
    SSP.fromTriTruth-toTriTruth a
    | SSP.fromTriTruth-toTriTruth b
    | SSP.fromTriTruth-toTriTruth c
    | SSP.fromTriTruth-toTriTruth d
    | SSP.fromTriTruth-toTriTruth e
    | SSP.fromTriTruth-toTriTruth f = refl

------------------------------------------------------------------------
-- The explicit Golay embedding and its exact decoder.
------------------------------------------------------------------------

appraisalToGolay :
  H.AppraisalFibrePoint →
  Code.Word12
appraisalToGolay point =
  Golay.encode (appraisalToMessage point)

golayToAppraisal :
  Code.Word12 →
  H.AppraisalFibrePoint
golayToAppraisal word =
  messageToAppraisal (Golay.decodeSystematic word)

golayToAppraisalReopens :
  (point : H.AppraisalFibrePoint) →
  golayToAppraisal (appraisalToGolay point) ≡ point
golayToAppraisalReopens point =
  trans
    (cong messageToAppraisal
      (Golay.decodeEncode (appraisalToMessage point)))
    (appraisalToMessageRoundTrip point)

------------------------------------------------------------------------
-- Injection and exact image characterization by the systematic message
-- coordinates.  Every appraisal point has a unique codeword, and every
-- explicit Golay codeword comes from exactly one appraisal point.
------------------------------------------------------------------------

appraisalToGolayInjective :
  {left right : H.AppraisalFibrePoint} →
  appraisalToGolay left ≡ appraisalToGolay right →
  left ≡ right
appraisalToGolayInjective {left} {right} encodedEqual =
  trans
    (sym (golayToAppraisalReopens left))
    (trans
      (cong golayToAppraisal encodedEqual)
      (golayToAppraisalReopens right))

messageCodewordReopens :
  (message : Code.Message6) →
  golayToAppraisal (Golay.encode message)
  ≡ messageToAppraisal message
messageCodewordReopens message =
  trans
    (cong messageToAppraisal (Golay.decodeEncode message))
    refl

------------------------------------------------------------------------
-- The source carrier count is now attached to the explicit code, rather
-- than merely compared numerically.
------------------------------------------------------------------------

appraisalFibreCountIsGolayMessageCount :
  H.appraisalFibreStateCount ≡ Golay.listCount Golay.allMessages
appraisalFibreCountIsGolayMessageCount =
  trans H.appraisalFibreStateCountIs729
    (sym Golay.allMessagesCountIs729)

explicitGolayCodewordCountIsAppraisalFibreCount :
  Golay.listCount Golay.allCodewords ≡ H.appraisalFibreStateCount
explicitGolayCodewordCountIsAppraisalFibreCount =
  trans Golay.allCodewordsEnumeratedCountIs729
    (sym H.appraisalFibreStateCountIs729)

------------------------------------------------------------------------
-- Scope boundary: this is an exact code embedding, not a Monster claim.
------------------------------------------------------------------------

record AppraisalGolayAuthorityBoundary : Set where
  constructor appraisalGolayAuthorityBoundary
  field
    coordinateBidiProved : Bool
    explicitGolayEncodingUsed : Bool
    codewordCountMatched : Bool
    coordinateF3LinearityDerived : Bool
    m12ActionDerived : Bool
    leechLatticeDerived : Bool
    monsterRepresentationDerived : Bool

open AppraisalGolayAuthorityBoundary public

canonicalAppraisalGolayAuthorityBoundary :
  AppraisalGolayAuthorityBoundary
canonicalAppraisalGolayAuthorityBoundary =
  appraisalGolayAuthorityBoundary
    true true true false false false false
