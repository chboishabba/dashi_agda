module DASHI.ArithmeticGeometry.GliderIndexTriangleExact where

-- Supplied screenshots, received 2026-12-18, labelled Jim Santsaver,
-- Max and Ryan Hendrix. Descriptive titles below, no priority adjudication.
-- DASHI extension of 4a782721eb98f34ccec98bd2ea70e626b6ac2538.
-- See Docs/proofs/GliderIndexTriangle.md for evidence boundaries.
open import DASHI.Core.Prelude using
  (String; Bool; true; false; _≡_; refl; sym; trans; _×_; _,_; ⊥; []; _∷_)
import DASHI.Core.AttributedSourceCore as A
import DASHI.Core.ScientificWorkAttributionExact as W
import DASHI.Core.SnowballAttributionProvenanceInvariantExact as S
import DASHI.Core.ConsumerDescentMinimalObserverExact as D
import DASHI.Core.ObserverFactorizedRefinementExact as F
import DASHI.Core.ObserverRefinementLatticeExact as O
import DASHI.ArithmeticGeometry.GliderConsumerExact as C

data Image : Set where
  tokens wires comparison : Image

credit : Image → String
credit tokens = "Jim Santsaver (@santsaver)"
credit wires = "Max (@Maxwh18)"
credit comparison = "Ryan Hendrix (@WhatMathMeans)"

locator : Image → String
locator tokens = "image(20261218-044925).webp"
locator wires = "image(20261218-044934).webp"
locator comparison = "image(20261218-044958).webp"

topic : Image → String
topic tokens = "Petri conservation, recursive identity and FVR proposal"
topic wires = "Matrix multiplication as a triangle of wires"
topic comparison = "Braided Glyphic Algebra and Arithmetic Tensor Geometry diagram"

relationship : Image → String
relationship tokens = "Motivates independent conservation and identity tests only"
relationship wires = "Motivates the trace contraction check"
relationship comparison = "Motivates comparison of a cycle and a shared index"

source : Image → A.AttributedSource
source i = A.mkNoDOISource (credit i) (topic i)
  (locator i) "received 2026-12-18" "" A.communitySource
  (relationship i) A.controlledAttribution

role : Image → W.ScientificWorkAttribution
role i = W.scientific-work-attribution (credit i) (topic i)
  "supplied screenshot" W.reportedRelationshipOnly W.unresolvedSourceStrength
  (locator i) (relationship i) W.externalSourceOwner

preserved : (i : Image) → S.SourceRoleSnowballReceipt (source i)
preserved i = S.canonicalSourceRoleSnowballReceipt (source i)

atlas : A.AttributedSourceAtlas
atlas = A.mkSourceAtlas "Index triangle" "DASHI"
  (source tokens ∷ source wires ∷ source comparison ∷
   A.mkDOISource "Matthias Christandl and Jeroen Zuiddam"
     "Tensor surgery and tensor rank" "Computational Complexity"
     "2019" "10.1007/s00037-018-0164-8" "https://doi.org/10.1007/s00037-018-0164-8"
     A.academicArticleSource "Triangle graph context" A.publicAttribution ∷
   A.mkDOISource "Tadao Murata" "Petri nets: Properties, analysis and applications"
     "Proceedings of the IEEE" "1989" "10.1109/5.24143" "https://doi.org/10.1109/5.24143"
     A.academicArticleSource "Place invariants" A.publicAttribution ∷ [])
  "Motivation and prior art. DASHI owns the following reconstruction."

-- The endpoint may use a different chart. A label return gives a state
-- return only after supplying an injective observation on the initial space.
module Cycle {X Y Z L : Set} (μ₃ : X → Y) (μ₂ : Y → Z) (μ₁ : Z → X)
  (a : X → L) (b : Y → L) (c : Z → L) where

  end : X → X
  end x = μ₁ (μ₂ (μ₃ x))

  Diagonal : X → Set
  Diagonal x = (a x ≡ b (μ₃ x)) × (b (μ₃ x) ≡ c (μ₂ (μ₃ x)))

  Last : X → Set
  Last x = c (μ₂ (μ₃ x)) ≡ a (end x)

  labelsReturn : (x : X) → Diagonal x → Last x → a x ≡ a (end x)
  labelsReturn x (p , q) r = trans p (trans q r)

  identityFromLabels : ((u v : X) → a u ≡ a v → u ≡ v) →
    (x : X) → Diagonal x → Last x → end x ≡ x
  identityFromLabels inj x d r = inj (end x) x (sym (labelsReturn x d r))

  lastFromIdentity : (x : X) → Diagonal x → end x ≡ x → Last x
  lastFromIdentity x (p , q) eq rewrite eq = sym (trans p q)

flipBit : Bool → Bool
flipBit true = false
flipBit false = true

same : Bool → Bool
same x = x

module Swap = Cycle flipBit flipBit same same same same

closed : (x : Bool) → Swap.end x ≡ x
closed true = refl
closed false = refl

notDiagonal : Swap.Diagonal true → ⊥
notDiagonal (() , _)

-- Endpoint-only observation discards which of two histories occurred.
data History : Set where
  straight cancelled : History

endpoint : History → Bool
endpoint straight = true
endpoint cancelled = Swap.end true

middle : History → Bool
middle straight = true
middle cancelled = flipBit true

lost : D.ConsumerNonDescentWitness endpoint middle
lost = D.consumerNonDescentWitness straight cancelled refl (λ ())

blocked : D.FactorsThrough endpoint middle → ⊥
blocked = D.nonDescentWitnessBlocksFactorization lost

changed : History → Bool
changed straight = false
changed cancelled = true

decode : Bool × Bool → Bool
decode (v , false) = v
decode (v , true) = flipBit v

restored : (x : History) → middle x ≡ decode (endpoint x , changed x)
restored straight = refl
restored cancelled = refl

repair : D.FactorsThrough (O.pairObserver endpoint changed) middle
repair = F.factorizedRefinement decode restored

module Repaired = C.Weld (O.pairObserver endpoint changed) middle repair
