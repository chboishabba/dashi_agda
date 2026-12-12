module DASHI.Geometry.SeaMeInItMorphologyHyperfabricExact where

open import DASHI.Core.Prelude
open import Agda.Builtin.Int using (Int; pos; negsuc)
import Data.Integer as Z
import DASHI.Reasoning.TypedHyperfabricCore as H
import DASHI.Geometry.SeaMeInItMaterialFibreExact as M
import DASHI.Core.ConsumerDescentMinimalObserverExact as C
import DASHI.Interop.SeaMeInItROMKernelFormalism as R

-- One shared material address, with separate evidence in each stalk.
-- Incidence is inhabited for every role; agreement is not vacuous.
data Role : Set where
  captureRole bodyRole motionRole fieldRole garmentRole : Role

data Interface : Set where
  materialIdentity : Interface

data Incidence : Role → Interface → Set where
  participates : ∀ {r} → Incidence r materialIdentity

MaterialFabric : (Role → M.MaterialPoint → Set) →
                 H.TypedHyperfabric Role Interface
MaterialFabric Local = record
  { vertexStalk = λ r → Σ M.MaterialPoint (Local r)
  ; edgeStalk = λ _ → M.MaterialPoint
  ; incidence = Incidence
  ; restrict = λ participates value → proj₁ value
  ; edgeProvenance = λ _ → "shared ordered material address" ∷ []
  ; edgeSalience = λ _ → 1
  ; fabricLabel = "SMII persistent material fibre"
  }

sameMaterialAtEveryRole :
  ∀ {Local} (s : H.GlobalSection (MaterialFabric Local)) (r t : Role) →
  proj₁ (H.vertexValue s r) ≡ proj₁ (H.vertexValue s t)
sameMaterialAtEveryRole s r t =
  trans (H.compatible s (participates {r = r}))
        (sym (H.compatible s (participates {r = t})))

localAtSharedAddress :
  ∀ {Local} (s : H.GlobalSection (MaterialFabric Local)) (r : Role) →
  Local r (H.edgeValue s materialIdentity)
localAtSharedAddress {Local} s r =
  subst (Local r) (H.compatible s (participates {r = r}))
    (proj₂ (H.vertexValue s r))

-- Reverse solve: a body/motion/garment mismatch is an obstruction to
-- an actual compatible section, even if both local candidates are valid.
mismatchBlocksSection :
  ∀ {Local} (s : H.GlobalSection (MaterialFabric Local)) (r t : Role) →
  (proj₁ (H.vertexValue s r) ≡ proj₁ (H.vertexValue s t) → ⊥) → ⊥
mismatchBlocksSection s r t different =
  different (sameMaterialAtEveryRole s r t)

assembleSection :
  (Local : Role → M.MaterialPoint → Set) (p : M.MaterialPoint) →
  ((r : Role) → Local r p) → H.GlobalSection (MaterialFabric Local)
assembleSection Local p local = record
  { vertexValue = λ r → p , local r
  ; edgeValue = λ _ → p
  ; compatible = λ participates → refl
  ; sectionReceipt = "common material address with role-indexed witnesses"
  }

-- Goblin: two observation-indistinguishable candidates can have distinct
-- consumer values. The existing descent theorem excludes a sufficient
-- observation-only reconstruction. This does not classify atypical anatomy.
data Candidate : Set where
  shallow deep : Candidate

frontObservation : Candidate → Nat
frontObservation _ = 1

depthConsumer : Candidate → Nat
depthConsumer shallow = 1
depthConsumer deep = 2

depthCollision : C.ConsumerNonDescentWitness frontObservation depthConsumer
depthCollision = C.consumerNonDescentWitness shallow deep refl (λ ())

frontCannotDetermineDepth : C.ConsumerSufficient frontObservation depthConsumer → ⊥
frontCannotDetermineDepth = C.nonDescentWitnessBlocksSufficiency depthCollision

sideObservation : Candidate → Nat × Nat
sideObservation x = frontObservation x , depthConsumer x

sideDeterminesDepth : C.ConsumerSufficient sideObservation depthConsumer
sideDeterminesDepth _ _ eq = cong proj₂ eq

-- Ogre: exact integer specimen. Two opposite quarter-turns of the segment
-- with endpoints (-1,0),(1,0) each have squared length 4. The sum of
-- corresponding endpoints is zero at both ends (twice the mean).
Point : Set
Point = Int × Int

addPoint : Point → Point → Point
addPoint (x , y) (u , v) = (x Z.+ u) , (y Z.+ v)

lengthSquared : Point → Point → Int
lengthSquared (x , y) (u , v) =
  ((x Z.- u) Z.* (x Z.- u)) Z.+ ((y Z.- v) Z.* (y Z.- v))

leftA leftB rightA rightB : Point
leftA = pos 0 , negsuc 0
leftB = pos 0 , pos 1
rightA = pos 0 , pos 1
rightB = pos 0 , negsuc 0

leftPreservesLength : lengthSquared leftA leftB ≡ pos 4
leftPreservesLength = refl

rightPreservesLength : lengthSquared rightA rightB ≡ pos 4
rightPreservesLength = refl

aggregateCollapses : lengthSquared (addPoint leftA rightA)
                                   (addPoint leftB rightB) ≡ pos 0
aggregateCollapses = refl

aggregateNotLengthPreserving :
  lengthSquared (addPoint leftA rightA) (addPoint leftB rightB) ≡ pos 4 → ⊥
aggregateNotLengthPreserving ()

-- Flailing: admissibility is conjunctive, not a compensating score.
-- Reuse the existing ROM tri-gate and prove inversion of the meet.
gateLeft : (a b : R.TriGate) →
  R.gateAnd a b ≡ R.gateAdmissible → a ≡ R.gateAdmissible
gateLeft R.gateReject b ()
gateLeft R.gateDiagnostic R.gateReject ()
gateLeft R.gateDiagnostic R.gateDiagnostic ()
gateLeft R.gateDiagnostic R.gateAdmissible ()
gateLeft R.gateAdmissible b _ = refl

gateRight : (a b : R.TriGate) →
  R.gateAnd a b ≡ R.gateAdmissible → b ≡ R.gateAdmissible
gateRight R.gateReject b ()
gateRight R.gateDiagnostic R.gateReject ()
gateRight R.gateDiagnostic R.gateDiagnostic ()
gateRight R.gateDiagnostic R.gateAdmissible ()
gateRight R.gateAdmissible b proof = proof

motionGate : R.TriGate → R.TriGate → R.TriGate → R.TriGate → R.TriGate
motionGate joint coupling geometry contact =
  R.gateAnd joint (R.gateAnd coupling (R.gateAnd geometry contact))

geometryRequired : (j c g t : R.TriGate) →
  motionGate j c g t ≡ R.gateAdmissible → g ≡ R.gateAdmissible
geometryRequired j c g t proof =
  gateLeft g t (gateRight c (R.gateAnd g t)
    (gateRight j (R.gateAnd c (R.gateAnd g t)) proof))

contactRequired : (j c g t : R.TriGate) →
  motionGate j c g t ≡ R.gateAdmissible → t ≡ R.gateAdmissible
contactRequired j c g t proof =
  gateRight g t (gateRight c (R.gateAnd g t)
    (gateRight j (R.gateAnd c (R.gateAnd g t)) proof))

-- Pointwise pose admissibility is not a time-indexed trajectory proof.
-- A static sweep has no temporal ordering obligation.
data SampleKind : Set where
  unorderedSweep timeTrajectory : SampleKind

TemporalObligation : SampleKind → Set → Set
TemporalObligation unorderedSweep P = ⊤
TemporalObligation timeTrajectory P = P

-- No API identifies a demand field with an embedding. A realization
-- must be constructed explicitly over the persistent material carrier.
data Representation (Geometry Demand : Set) : Set where
  embedding : Geometry → Representation Geometry Demand
  demandField : Demand → Representation Geometry Demand

data IsEmbedding {Geometry Demand : Set} :
  Representation Geometry Demand → Set where
  geometric : (g : Geometry) → IsEmbedding (embedding g)

fieldIsNotEmbedding : ∀ {Geometry Demand : Set} (d : Demand) →
  IsEmbedding (demandField {Geometry = Geometry} d) → ⊥
fieldIsNotEmbedding d ()
