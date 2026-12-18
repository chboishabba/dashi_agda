module DASHI.Philosophy.NonginRetainedCompletionSeamExact where

-- Johl Brown / DASHI, ChatGPT-assisted, 2026-12-13.
-- Native consolidation, not a new stage ontology. Original owners:
-- DiachronicFieldZeroToNine, LogicTlurey, StageQuotient, StageAtlasZeroToEleven,
-- ComputationalReductionismBoundary, ZeroFibreContextuality.
-- Abramsky & Brandenburger (2011), NJP 13:113036,
-- DOI 10.1088/1367-2630/13/11/113036, inherited contextuality calibration.
-- Philosophy sources and limits in GeneratedRelationalCompletion20261213,
-- PhilosophyCompletionGluingCrossPollination20261204. User-supplied nongin
-- relational arithmetic is the motivating reading, not an arithmetic,
-- psychological, physical or cultural universality theorem.

open import DASHI.Core.Prelude using
  (Bool; true; false; Nat; ⊥; ⊤; tt; Σ; _×_; _,_; proj₁; proj₂;
   _≡_; refl; sym; trans; cong)
open import Agda.Builtin.Nat using (suc)
open import Data.Sum using (_⊎_; inj₁; inj₂)
import DASHI.Foundations.DiachronicFieldZeroToNine as D
import DASHI.Foundations.StageAtlasZeroToEleven as Atlas
import DASHI.Algebra.StageQuotient as Q
import LogicTlurey as T
import Base369 as B
import Ontology.BrainComputer.LogicTlureyQuotientBridge as TB
import DASHI.Philosophy.ComputationalReductionismBoundary as FR
import DASHI.Philosophy.CompletionRegression as CR
import DASHI.Cognition.ZeroFibreContextuality as Zero
import DASHI.Cognition.Base369ZeroFibre as F
import DASHI.Reasoning.CoherentUniversalInhabitationExact as U
import DASHI.Reasoning.CoherentRetainedPacketExact as Packet
import DASHI.Philosophy.CoherentExistentialCompletionExact as E
import DASHI.Philosophy.GeneratedRelationalCompletionExact as G
import DASHI.Core.IntersectionalNonFactorability as NF
import DASHI.Algebra.TetralemmaBridge as Tet
import DASHI.Interop.SensibLawResidualLattice as Residual

------------------------------------------------------------------------
-- Source support must be stronger than nonempty output. A protected
-- source consumer must actually reopen from the emitted result.
-- This is a consumer-relative law, not global injectivity of every
-- visible transformation. Residuals can pay the obligation.
------------------------------------------------------------------------
record ProtectedTransition {A B V : Set} (q : A → V) (f : A → B) : Set where
  field
    read : B → V
    retains : (x : A) → read (f x) ≡ q x

open ProtectedTransition public

constantCannotRetainDifference : ∀ {A B V : Set}
  (q : A → V) (b : B) (x y : A) →
  (q x ≡ q y → ⊥) →
  ProtectedTransition q (λ _ → b) → ⊥
constantCannotRetainDifference q b x y differs p =
  differs (trans (sym (retains p x)) (retains p y))

composeProtected : ∀ {A B C V : Set} {q : A → V}
  {f : A → B} {g : B → C} →
  (p : ProtectedTransition q f) →
  ProtectedTransition (read p) g →
  ProtectedTransition q (λ x → g (f x))
composeProtected p r = record
  { read = read r
  ; retains = λ x → trans (retains r _) (retains p x)
  }

-- Two input consumers are retained independently by a synthesis.
-- Their visible outputs may merge, but their declared source coordinates
-- must not silently disappear.
record ProtectedSynthesis {A B C V W : Set}
    (qa : A → V) (qb : B → W) (join : A → B → C) : Set where
  field
    leftRead : C → V
    rightRead : C → W
    retainsLeft : (a : A) (b : B) → leftRead (join a b) ≡ qa a
    retainsRight : (a : A) (b : B) → rightRead (join a b) ≡ qb b

-- Legitimate constant visible observation with a retained source sheet.
constantVisibleWithTrace : ∀ {A B V : Set} (q : A → V) (b : B) →
  ProtectedTransition q (λ x → b , q x)
constantVisibleWithTrace q b = record { read = proj₂ ; retains = λ _ → refl }

------------------------------------------------------------------------
-- Actual earlier stage embedding: closure commutation does NOT imply
-- identity reflection. Retain the opposition and viewpoint, recover
-- the claim from the actual six-field pastView.
------------------------------------------------------------------------
stage3Left stage3Right : D.TriadicResolution
stage3Left = D.resolved D.transOpposition D.embodiedSelf D.transClaim
stage3Right = D.resolved D.transOpposition D.socialOther D.transClaim

stage3Collision : NF.NonFactorabilityWitness D.embed3Into6 D.TriadicResolution.viewpoint
stage3Collision = NF.nonFactorabilityWitness stage3Left stage3Right refl (λ ())

oldClosurePreservation = D.threeInsideSix

oldEmbeddingCannotReopen :
  ProtectedTransition D.TriadicResolution.viewpoint D.embed3Into6 → ⊥
oldEmbeddingCannotReopen p =
  NF.witnessRulesOutEveryFlatFactorisation stage3Collision
    (NF.factorsThrough (read p) (λ x → sym (retains p x)))

Stage3Sheet : Set
Stage3Sheet = D.Opposition × D.Viewpoint

stage3Sheet : D.TriadicResolution → Stage3Sheet
stage3Sheet r = D.TriadicResolution.tension r , D.TriadicResolution.viewpoint r

retained3Into6 : D.TriadicResolution → D.SixField × Stage3Sheet
retained3Into6 r = D.embed3Into6 r , stage3Sheet r

reopen3 : D.SixField × Stage3Sheet → D.TriadicResolution
reopen3 (s , (o , v)) = D.resolved o v (D.SixField.pastView s)

reopen3Exact : (r : D.TriadicResolution) → reopen3 (retained3Into6 r) ≡ r
reopen3Exact (D.resolved o v c) = refl

retained3Reflects : (x y : D.TriadicResolution) →
  retained3Into6 x ≡ retained3Into6 y → x ≡ y
retained3Reflects x y same =
  trans (sym (reopen3Exact x)) (trans (cong reopen3 same) (reopen3Exact y))

stage3FibreAware : FR.FibreAwareRepresentation D.TriadicResolution D.SixField Stage3Sheet
stage3FibreAware = record
  { visibleCode = D.embed3Into6
  ; sheetLabel = stage3Sheet
  ; enrichedCodeInjective = λ {x} {y} → retained3Reflects x y
  }

retainedSixClosure : D.LocalClosure D.stage6
retainedSixClosure = record
  { Carrier = D.SixField × Stage3Sheet
  ; close = λ { (s , sheet) → D.LocalClosure.close D.stage6Closure s , sheet }
  ; close-idempotent = λ { (s , sheet) → cong (λ z → z , sheet)
      (D.LocalClosure.close-idempotent D.stage6Closure s) }
  }

faithfulThreeInsideSix : D.PreservesLower D.stage3Closure retainedSixClosure
faithfulThreeInsideSix = record
  { embed = retained3Into6
  ; preservesClosure = λ r → cong (λ s → s , stage3Sheet r)
      (D.PreservesLower.preservesClosure D.threeInsideSix r)
  }

-- Compose the actual six->nine embedding and keep the stage3 sheet.
retained3Into9 : D.TriadicResolution → D.NineField × Stage3Sheet
retained3Into9 r = D.embed6Into9 (D.embed3Into6 r) , stage3Sheet r

reopen9 : D.NineField × Stage3Sheet → D.TriadicResolution
reopen9 (n , sheet) = reopen3 (D.NineField.sixViewAt n D.embodiedSelf , sheet)

reopen9Exact : (r : D.TriadicResolution) → reopen9 (retained3Into9 r) ≡ r
reopen9Exact r = reopen3Exact r

------------------------------------------------------------------------
-- Original four-stage cycle. Two low-tone states differ, and their
-- next tones separate. One overflow bit suffices on this carrier.
------------------------------------------------------------------------
overflowBit : T.Stage → Bool
overflowBit T.overflow = true
overflowBit _ = false

stageCode : T.Stage → B.TriTruth × Bool
stageCode s = Q.q s , overflowBit s

stageDecode : B.TriTruth × Bool → T.Stage
stageDecode (B.tri-low , false) = T.seed
stageDecode (B.tri-low , true) = T.overflow
stageDecode (B.tri-mid , _) = T.counter
stageDecode (B.tri-high , _) = T.resonance

stageRoundtrip : (s : T.Stage) → stageDecode (stageCode s) ≡ s
stageRoundtrip T.seed = refl
stageRoundtrip T.counter = refl
stageRoundtrip T.resonance = refl
stageRoundtrip T.overflow = refl

stageFibreAware : FR.FibreAwareRepresentation T.Stage B.TriTruth Bool
stageFibreAware = record
  { visibleCode = Q.q
  ; sheetLabel = overflowBit
  ; enrichedCodeInjective = λ {x} {y} eq →
      trans (sym (stageRoundtrip x)) (trans (cong stageDecode eq) (stageRoundtrip y))
  }

nextToneCollision : NF.NonFactorabilityWitness Q.q (λ s → Q.q (T.next s))
nextToneCollision = NF.nonFactorabilityWitness T.overflow T.seed
  TB.overflow-seed-collapse (λ ())

-- This lift is an explicit history extension, NOT a theorem that the
-- original four-cycle alone is an enriched spiral or physical topology.
History : Set
History = Nat × T.Stage

carryNext : History → History
carryNext (n , T.overflow) = suc n , T.next T.overflow
carryNext (n , T.seed) = n , T.next T.seed
carryNext (n , T.counter) = n , T.next T.counter
carryNext (n , T.resonance) = n , T.next T.resonance

carryRetainsResidue : (h : History) →
  proj₂ (carryNext h) ≡ T.next (proj₂ h)
carryRetainsResidue (n , T.seed) = refl
carryRetainsResidue (n , T.counter) = refl
carryRetainsResidue (n , T.resonance) = refl
carryRetainsResidue (n , T.overflow) = refl

revolutionNumber : Atlas.StageAtlasRevolution → Nat
revolutionNumber Atlas.rev-0 = 0
revolutionNumber Atlas.rev-1 = 1
revolutionNumber Atlas.rev-2 = 2

atlasHistory : Atlas.StageAtlasZeroToEleven → History
atlasHistory x = revolutionNumber (Atlas.revolution-of x) , Atlas.residue-of x

firstReentry : carryNext (atlasHistory Atlas.atlas-3) ≡ atlasHistory Atlas.atlas-4
firstReentry = refl

secondReentry : carryNext (atlasHistory Atlas.atlas-7) ≡ atlasHistory Atlas.atlas-8
secondReentry = refl

-- No wrap to atlas-0: the new coordinate is outside the twelve-chart.
thirdReentry : carryNext (atlasHistory Atlas.atlas-11) ≡ (3 , T.seed)
thirdReentry = refl

noResetAfterOverflow : carryNext (atlasHistory Atlas.atlas-11) ≡ atlasHistory Atlas.atlas-0 → ⊥
noResetAfterOverflow ()

-- A single internal stage tone does not itself yield cross-claim contradiction.
stageToneDoesNotSupplyContradiction : (s : T.Stage) →
  Tet.stageResidualTone s ≡ Residual.contradiction → ⊥
stageToneDoesNotSupplyContradiction = Tet.stageResidualTone-excludes-contradiction

stageNineRemainsProvisional = CR.stageNineRemainsProvisional

------------------------------------------------------------------------
-- Actual original contextual zero triangle: ALL three edges flip.
-- This is not the earlier two-identity/one-flip presentation.
------------------------------------------------------------------------
zeroDiagram : U.ContextDiagram U.Corner U.CycleArrow (λ _ → F.Orientation)
zeroDiagram = record { transport = λ a → Zero.flip }

toOriginalZero : U.UniversalExists zeroDiagram → Zero.GlobalZeroSection
toOriginalZero s = Zero.globalZeroSection
  (U.choose s U.A) (U.choose s U.B) (U.choose s U.C)
  (U.coherent s U.ab) (U.coherent s U.bc) (U.coherent s U.ca)

noZeroSection : U.UniversalExists zeroDiagram → ⊥
noZeroSection s = Zero.noGlobalZeroSection (toOriginalZero s)

module ZP = Packet.PacketTheory zeroDiagram

zeroCompound : ZP.CoherentPacket
zeroCompound = record
  { Member = λ c x → ⊤
  ; inhabited = λ c → F.forward , tt
  ; forward = λ a x p → tt
  ; backward = λ a y p → Zero.flip y , (tt , Zero.flipTwice y)
  }

noZeroSelector : ZP.CoherentSelector zeroCompound → ⊥
noZeroSelector s = noZeroSection (ZP.selectorSection zeroCompound s)

-- The compound is forced by the actual closed loop, not freely adjoined.
module LoopGenerated (Member : F.Orientation → Set)
    (closed : (x : F.Orientation) → Member x → Member (Zero.loopHolonomy x)) where

  allFromForward : Member F.forward → (x : F.Orientation) → Member x
  allFromForward p F.forward = p
  allFromForward p F.reverse = closed F.forward p

  allFromReverse : Member F.reverse → (x : F.Orientation) → Member x
  allFromReverse p F.forward = closed F.reverse p
  allFromReverse p F.reverse = p

module ZeroSurrogate = E.AdjoinOne zeroDiagram

zeroSurrogateCannotReopen : ZeroSurrogate.M.Reopening → ⊥
zeroSurrogateCannotReopen = ZeroSurrogate.noReopeningIfOriginallyEmpty noZeroSection

-- The lawful packet has original constituents, but no atomic selector.
-- It cannot be used to settle the original obstruction or a Bell claim.

------------------------------------------------------------------------
-- Exact source support over the EXISTING generated grammar. The
-- operation inventory supplies the laws; derivation cannot synthesize
-- an unsupported token. This is a conservative token-set contract:
-- operations that legitimately transform token identities require a
-- different, explicitly typed transport of support.
------------------------------------------------------------------------
module ExactSupport (X Token : Set)
    (Seed : X → Set) (Unary : X → X → Set)
    (Binary : X → X → X → Set)
    (Support : X → Token → Set)
    (unaryForward : ∀ {x y} → Unary x y → (t : Token) →
      Support x t → Support y t)
    (unaryBackward : ∀ {x y} → Unary x y → (t : Token) →
      Support y t → Support x t)
    (binaryForward : ∀ {x y z} → Binary x y z → (t : Token) →
      (Support x t ⊎ Support y t) → Support z t)
    (binaryBackward : ∀ {x y z} → Binary x y z → (t : Token) →
      Support z t → (Support x t ⊎ Support y t)) where

  module Gen = G.Grammar X Seed Unary Binary

  -- Retain branch identity in the derivation, rather than a mere
  -- Boolean that some ancestor was once present.
  LeafSupport : ∀ {x} → Gen.Generated x → Token → Set
  LeafSupport (Gen.origin {x} seed) t = Support x t
  LeafSupport (Gen.transform op h) t = LeafSupport h t
  LeafSupport (Gen.combine op h j) t = LeafSupport h t ⊎ LeafSupport j t

  toLeaves : ∀ {x} (h : Gen.Generated x) (t : Token) →
    Support x t → LeafSupport h t
  toLeaves (Gen.origin seed) t p = p
  toLeaves (Gen.transform op h) t p =
    toLeaves h t (unaryBackward op t p)
  toLeaves (Gen.combine op h j) t p with binaryBackward op t p
  ... | inj₁ left = inj₁ (toLeaves h t left)
  ... | inj₂ right = inj₂ (toLeaves j t right)

  fromLeaves : ∀ {x} (h : Gen.Generated x) (t : Token) →
    LeafSupport h t → Support x t
  fromLeaves (Gen.origin seed) t p = p
  fromLeaves (Gen.transform op h) t p =
    unaryForward op t (fromLeaves h t p)
  fromLeaves (Gen.combine op h j) t (inj₁ p) =
    binaryForward op t (inj₁ (fromLeaves h t p))
  fromLeaves (Gen.combine op h j) t (inj₂ p) =
    binaryForward op t (inj₂ (fromLeaves j t p))

  noFabricatedSupport : ∀ {x} (h : Gen.Generated x) (t : Token) →
    (LeafSupport h t → ⊥) → Support x t → ⊥
  noFabricatedSupport h t absent p = absent (toLeaves h t p)

  noErasedSupport : ∀ {x} (h : Gen.Generated x) (t : Token) →
    (Support x t → ⊥) → LeafSupport h t → ⊥
  noErasedSupport h t absent p = absent (fromLeaves h t p)

-- Concrete distinction between the two admissible tracks: the
-- retained stage identity reopens; the visible closure can be lossy.
stage3Protected : ProtectedTransition (λ (x : D.TriadicResolution) → x) retained3Into6
stage3Protected = record { read = reopen3 ; retains = reopen3Exact }

stage3ToNineProtected : ProtectedTransition (λ (x : D.TriadicResolution) → x) retained3Into9
stage3ToNineProtected = record { read = reopen9 ; retains = reopen9Exact }
