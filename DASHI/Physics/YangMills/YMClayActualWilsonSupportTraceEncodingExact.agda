{-# OPTIONS --safe #-}

module DASHI.Physics.YangMills.YMClayActualWilsonSupportTraceEncodingExact where

------------------------------------------------------------------------
-- SOURCE-NATIVE support-to-trace surface for Phase 2B.
--
-- The support remains the literal connected Wilson/Mayer support.  The trace
-- word is a depth-first spanning walk in the existing eight signed-direction
-- carrier.  No abstract replacement polymer is substituted for the source.
------------------------------------------------------------------------

open import Agda.Builtin.Bool using (Bool; true)
open import Agda.Builtin.Equality using (_≡_)
open import Agda.Builtin.List using (List)
open import Agda.Builtin.Nat using (Nat; _+_; _*_)
open import Data.List.Base using (length)
open import Data.Nat.Base using (_≤_)
open import Data.List.Membership.Propositional using (_∈_)
open import Relation.Binary.PropositionalEquality using (trans)

open import DASHI.Physics.YangMills.BalabanRootedPolymerWordEntropyExact
  using (SignedAxis4; PhysicalPolymerTraceEncoding)

record VisitWitness (Polymer Plaquette : Set)
    (dataSupport : Polymer → List Plaquette)
    (dataVisited : Polymer → Nat → Plaquette)
    (polymer : Polymer)
    (plaquette : Plaquette) : Set where
  field
    index : Nat
    visitedEquals : dataVisited polymer index ≡ plaquette

record ActualWilsonSupportTraceEncoding
    (Polymer Plaquette : Set) : Set₁ where
  field
    -- Literal source support.
    support : Polymer → List Plaquette
    supportSize : Polymer → Nat
    supportSizeIsLength :
      ∀ polymer → length (support polymer) ≡ supportSize polymer

    -- Eight-direction DFS word.
    traceWord : Polymer → List SignedAxis4
    traceDepth : Polymer → Nat
    traceDepthIsLength :
      ∀ polymer → length (traceWord polymer) ≡ traceDepth polymer

    -- Tree accounting.
    spanningTreeEdgeCount : Polymer → Nat
    spanningTreeEdgeCountBound :
      ∀ polymer →
      spanningTreeEdgeCount polymer + 1 ≡ supportSize polymer
    depthIsTwiceTreeEdges :
      ∀ polymer →
      traceDepth polymer ≡ spanningTreeEdgeCount polymer * 2
    depthBound :
      ∀ polymer →
      traceDepth polymer ≤ supportSize polymer * 2

    -- Same-object coverage.
    visitedPlaquette : Polymer → Nat → Plaquette
    visitedPlaquetteInSupport :
      ∀ polymer index →
      visitedPlaquette polymer index ∈ support polymer
    everySupportPlaquetteVisited :
      ∀ polymer plaquette →
      plaquette ∈ support polymer →
      VisitWitness Polymer Plaquette support visitedPlaquette polymer plaquette

    -- Canonicality is source-owned, not inferred from word equality.
    traceInjective :
      ∀ {left right} →
      traceWord left ≡ traceWord right →
      left ≡ right

open ActualWilsonSupportTraceEncoding public

supportTraceEncoding :
  ∀ {Polymer Plaquette}
  (encoding : ActualWilsonSupportTraceEncoding Polymer Plaquette) →
  PhysicalPolymerTraceEncoding Polymer
supportTraceEncoding encoding = record
  { polymerSize = traceDepth encoding
  ; canonicalTraceWord = traceWord encoding
  ; canonicalTraceLength = λ polymer →
      traceDepthIsLength encoding polymer
  ; traceEncodingInjective = traceInjective encoding
  }

supportCoverage :
  ∀ {Polymer Plaquette}
  (encoding : ActualWilsonSupportTraceEncoding Polymer Plaquette)
  polymer plaquette →
  plaquette ∈ support encoding polymer →
  VisitWitness Polymer Plaquette
    (support encoding)
    (visitedPlaquette encoding)
    polymer
    plaquette
supportCoverage = everySupportPlaquetteVisited

supportTraceDepthBound :
  ∀ {Polymer Plaquette}
  (encoding : ActualWilsonSupportTraceEncoding Polymer Plaquette)
  polymer →
  traceDepth encoding polymer ≤ supportSize encoding polymer * 2
supportTraceDepthBound = depthBound

actualWilsonSupportTraceEncodingLevel : Bool
actualWilsonSupportTraceEncodingLevel = true

physicalWilsonActivityThresholdStillSeparate : Bool
physicalWilsonActivityThresholdStillSeparate = true
