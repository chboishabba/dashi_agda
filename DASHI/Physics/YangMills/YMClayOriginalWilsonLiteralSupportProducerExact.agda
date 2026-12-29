{-# OPTIONS --safe #-}

module DASHI.Physics.YangMills.YMClayOriginalWilsonLiteralSupportProducerExact where

------------------------------------------------------------------------
-- Literal Wilson support producer.
--
-- Input is the actual connected periodic polymer, not the overcount carrier.
-- Existing repository BFS/DFS data are consumed directly:
--   * polymer.blocks is the literal plaquette/block support;
--   * the canonical parent tree is the source support tree;
--   * decoder.traversalWord is the signed eight-direction DFS word;
--   * decoder.decodeCanonicalTrace is the exact coverage/reconstruction
--     witness.
------------------------------------------------------------------------

open import Agda.Builtin.Bool using (Bool; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List)
open import Agda.Builtin.Nat using (Nat; _*_)
open import Data.List.Base using (length)
open import Data.Nat.Base using (_≤_)
open import Relation.Binary.PropositionalEquality using (trans)

open import DASHI.Physics.YangMills.BalabanRootedPolymerWordEntropyExact
  using (SignedAxis4)
import DASHI.Physics.YangMills.BalabanClayT2PeriodicBlockPolymerCarrierExact as Periodic
import DASHI.Physics.YangMills.BalabanClayT2PeriodicAdjacencyBFSExact as Graph

record LiteralWilsonSupportTraceProducer
    {n : Nat}
    (polymer : Graph.ConnectedPeriodicPolymer n)
    (bfs : Graph.CertifiedPeriodicBreadthFirstData n polymer)
    (decoder : Graph.CertifiedPeriodicTreeDecoder n polymer bfs) : Set₁ where
  field
    literalSupport :
      Periodic.PeriodicPolymer n
    literalSupportIsSource :
      literalSupport ≡ Graph.blocks polymer

    dfsWord :
      List SignedAxis4
    dfsWordIsSource :
      dfsWord ≡ Graph.traversalWord decoder

    treeEdgeCount : Nat
    dfsDepth :
      Nat
    dfsDepthIsWordLength :
      dfsDepth ≡ length dfsWord
    dfsDepthBound :
      dfsDepth ≤ treeEdgeCount * 2
    treeEdgeCountBound :
      treeEdgeCount ≤ length literalSupport

    -- Exact same-object coverage: replaying the produced word reconstructs
    -- the original literal polymer support.
    coverageWitness :
      Graph.decodePolymer decoder
        (Graph.root bfs)
        dfsWord
      ≡
      literalSupport

open LiteralWilsonSupportTraceProducer public

literalWilsonSupportProducer :
  ∀ {n}
    (polymer : Graph.ConnectedPeriodicPolymer n)
    (bfs : Graph.CertifiedPeriodicBreadthFirstData n polymer)
    (decoder : Graph.CertifiedPeriodicTreeDecoder n polymer bfs)
    (treeEdgeCount : Nat)
    → length (Graph.traversalWord decoder) ≤ treeEdgeCount * 2
    → treeEdgeCount ≤ length (Graph.blocks polymer)
    → LiteralWilsonSupportTraceProducer polymer bfs decoder
literalWilsonSupportProducer polymer bfs decoder treeEdgeCount
  depthBound treeBound = record
  { literalSupport = Graph.blocks polymer
  ; literalSupportIsSource = refl
  ; dfsWord = Graph.traversalWord decoder
  ; dfsWordIsSource = refl
  ; treeEdgeCount = treeEdgeCount
  ; dfsDepth = length (Graph.traversalWord decoder)
  ; dfsDepthIsWordLength = refl
  ; dfsDepthBound = depthBound
  ; treeEdgeCountBound = treeBound
  ; coverageWitness =
      trans
        (Graph.decodeCanonicalTrace decoder)
        refl
  }

literalWilsonSupportCoverage :
  ∀ {n}
    {polymer : Graph.ConnectedPeriodicPolymer n}
    {bfs : Graph.CertifiedPeriodicBreadthFirstData n polymer}
    {decoder : Graph.CertifiedPeriodicTreeDecoder n polymer bfs}
    (producer : LiteralWilsonSupportTraceProducer polymer bfs decoder)
  →
  Graph.decodePolymer decoder
    (Graph.root bfs)
    (dfsWord producer)
  ≡
  literalSupport producer
literalWilsonSupportCoverage producer = coverageWitness producer

literalWilsonSupportDepthBound :
  ∀ {n}
    {polymer : Graph.ConnectedPeriodicPolymer n}
    {bfs : Graph.CertifiedPeriodicBreadthFirstData n polymer}
    {decoder : Graph.CertifiedPeriodicTreeDecoder n polymer bfs}
    (producer : LiteralWilsonSupportTraceProducer polymer bfs decoder)
  →
  dfsDepth producer ≤ treeEdgeCount producer * 2
literalWilsonSupportDepthBound producer = dfsDepthBound producer

literalWilsonSupportProducerLevel : Bool
literalWilsonSupportProducerLevel = true
