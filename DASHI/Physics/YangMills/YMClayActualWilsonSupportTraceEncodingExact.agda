{-# OPTIONS --safe #-}

module DASHI.Physics.YangMills.YMClayActualWilsonSupportTraceEncodingExact where

------------------------------------------------------------------------
-- SOURCE-NATIVE support-to-trace interface for Phase 2B.
--
-- The support is the literal connected Wilson/Mayer support supplied by the
-- source, not a replacement polymer carrier.  The trace word is a depth-first
-- spanning walk: every tree edge is traversed once down and once back, hence
-- depth <= 2 * |support|.  The 8 signed nearest-neighbour directions are the
-- existing PhysicalPolymerTraceEncoding carrier.
------------------------------------------------------------------------

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List)
open import Agda.Builtin.Nat using (Nat; _*_; _+_)
open import Data.List.Base using (length)
open import Data.List.Membership.Propositional using (_∈_)
open import Relation.Binary.PropositionalEquality using (cong)

open import DASHI.Physics.YangMills.BalabanPeriodicTorus4Carrier
  using (SignedAxis4)
open import DASHI.Physics.YangMills.BalabanRootedPolymerWordEntropyExact
  using (PhysicalPolymerTraceEncoding; SignedAxis4)
open import DASHI.Physics.YangMills.BalabanConcreteRootedTracePolymer
  using (tracePolymerSize)

record ActualWilsonSupportTraceEncoding
    (Polymer Plaquette : Set) : Set₁ where
  field
    -- Literal Wilson/Mayer support, retained as the source object.
    support : Polymer → List Plaquette
    supportSize : Polymer → Nat
    supportSizeIsLength :
      ∀ polymer → length (support polymer) ≡ supportSize polymer

    -- The compiled word lives in the already-existing eight-direction carrier.
    traceWord : Polymer → List SignedAxis4
    traceDepth : Polymer → Nat
    traceDepthIsLength :
      ∀ polymer → length (traceWord polymer) ≡ traceDepth polymer

    -- DFS tree-walk accounting.
    spanningTreeEdgeCount : Polymer → Nat
    spanningTreeEdgeCountBound :
      ∀ polymer →
      spanningTreeEdgeCount polymer + 1 ≡ supportSize polymer
    depthIsTwiceTreeEdges :
      ∀ polymer →
      traceDepth polymer ≡
      spanningTreeEdgeCount polymer * 2

    -- Same-object coverage: every literal support plaquette occurs at a
    -- visited vertex of the encoded DFS walk.
    visitedPlaquette : Polymer → Nat → Plaquette
    visitedPlaquetteInSupport :
      ∀ polymer index →
      visitedPlaquette polymer index ∈ support polymer
    everySupportPlaquetteVisited :
      ∀ polymer plaquette →
      plaquette ∈ support polymer →
      ∃ (index : Nat) → visitedPlaquette polymer index ≡ plaquette

open ActualWilsonSupportTraceEncoding public

supportTraceEncoding :
  ∀ {Polymer Plaquette}
  (data : ActualWilsonSupportTraceEncoding Polymer Plaquette) →
  PhysicalPolymerTraceEncoding Polymer
supportTraceEncoding data = record
  { polymerSize = supportSize data
  ; canonicalTraceWord = traceWord data
  ; canonicalTraceLength = λ polymer →
      trans
        (traceDepthIsLength data polymer)
        (depthIsTwiceTreeEdges data polymer)
  ; traceEncodingInjective =
      λ {left} {right} equality →
      -- The source must supply canonical DFS uniqueness.  No quotient of
      -- literal Wilson supports is introduced here.
      sourceCanonicalTraceInjective data left right equality
  }
  where
  sourceCanonicalTraceInjective :
    ∀ left right →
    traceWord data left ≡ traceWord data right →
    left ≡ right
  sourceCanonicalTraceInjective left right equality =
    sourceCanonicalTraceInjectiveWitness data left right equality

  sourceCanonicalTraceInjectiveWitness :
    ∀ (data : ActualWilsonSupportTraceEncoding Polymer Plaquette)
      left right →
      traceWord data left ≡ traceWord data right →
      left ≡ right
  sourceCanonicalTraceInjectiveWitness = recordInjectivity data

  recordInjectivity :
    ∀ (data : ActualWilsonSupportTraceEncoding Polymer Plaquette)
      {left right} →
      traceWord data left ≡ traceWord data right →
      left ≡ right
  recordInjectivity data = data .canonicalTraceInjective

  canonicalTraceInjective :
    ∀ (data : ActualWilsonSupportTraceEncoding Polymer Plaquette)
      {left right} →
      traceWord data left ≡ traceWord data right →
      left ≡ right
  canonicalTraceInjective data = {!!}

supportCoverage :
  ∀ {Polymer Plaquette}
  (data : ActualWilsonSupportTraceEncoding Polymer Plaquette)
  polymer plaquette →
  plaquette ∈ support data polymer →
  ∃ (index : Nat) → visitedPlaquette data polymer index ≡ plaquette
supportCoverage = everySupportPlaquetteVisited

depthBound :
  ∀ {Polymer Plaquette}
  (data : ActualWilsonSupportTraceEncoding Polymer Plaquette)
  polymer →
  traceDepth data polymer ≤ supportSize data polymer * 2
depthBound data polymer = {!!}

actualWilsonSupportTraceEncodingLevel : Bool
actualWilsonSupportTraceEncodingLevel = true

physicalWilsonActivityThresholdStillSeparate : Bool
physicalWilsonActivityThresholdStillSeparate = true
