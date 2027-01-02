{-# OPTIONS --safe #-}
module DASHI.Quantum.BoundaryConditionSourceRegistryExact where

open import DASHI.Core.Prelude
open import Agda.Builtin.String using (String)

------------------------------------------------------------------------
-- SOURCE REGISTRY
--
-- The following entries are external source metadata.  The finite Agda
-- reconstructions in the neighbouring modules are DASHI extensions; they are
-- not being attributed to the paper authors.
------------------------------------------------------------------------

record BoundaryConditionSource : Set where
  constructor boundaryConditionSource
  field
    authors : String
    title : String
    venue : String
    year : Nat
    doiOrIdentifier : String
    boundedRole : String

open BoundaryConditionSource public

maEtAl2012DelayedChoice : BoundaryConditionSource
maEtAl2012DelayedChoice = boundaryConditionSource
  "Xiao-song Ma; Stefan Zotter; Johannes Kofler; Rupert Ursin; Thomas Jennewein; Caslav Brukner; Anton Zeilinger"
  "Experimental delayed-choice entanglement swapping"
  "Nature Physics 8, 479-484"
  2012
  "10.1038/nphys2294"
  "four-photon delayed-choice entanglement-swapping experiment; source of the operational carrier, not a DASHI theorem"

abl1964TimeSymmetry : BoundaryConditionSource
abl1964TimeSymmetry = boundaryConditionSource
  "Yakir Aharonov; Peter G. Bergmann; Joel L. Lebowitz"
  "Time Symmetry in the Quantum Process of Measurement"
  "Physical Review 134, B1410-B1416"
  1964
  "10.1103/PhysRev.134.B1410"
  "pre/post-selection and time-symmetric measurement precedent; not a claim of controllable retrocausality"

michalskiDraganStories : BoundaryConditionSource
michalskiDraganStories = boundaryConditionSource
  "Patryk Michalski; Andrzej Dragan"
  "Stories in the two-state vector formalism"
  "Journal of Physics Communications 9, 115003"
  2025
  "10.1088/2399-6528/ae0b2c"
  "story compatibility and strictly non-separable two-state-vector terminology; source-owned definitions, not DASHI priority"

lloydEtAl2011PCTC : BoundaryConditionSource
lloydEtAl2011PCTC = boundaryConditionSource
  "Seth Lloyd; Lorenzo Maccone; Raul Garcia-Patron; Vittorio Giovannetti; Yutaka Shikano; Stefano Pirandola; et al."
  "Closed Timelike Curves via Postselection: Theory and Experimental Test of Consistency"
  "Physical Review Letters 106, 040403"
  2011
  "10.1103/PhysRevLett.106.040403"
  "postselected-teleportation CTC proposal; separate from ordinary delayed-choice swapping and TSVF interpretation"

record BoundaryConditionAttributionBoundary : Set where
  constructor boundaryConditionAttributionBoundary
  field
    delayedChoiceExternal : Bool
    ablExternal : Bool
    storiesExternal : Bool
    pctcExternal : Bool
    dashiFiniteReconstructionsAreExtensions : Bool
    frameworksAreNotDeclaredPhysicallyIdentical : Bool

open BoundaryConditionAttributionBoundary public

canonicalBoundaryConditionAttributionBoundary : BoundaryConditionAttributionBoundary
canonicalBoundaryConditionAttributionBoundary =
  boundaryConditionAttributionBoundary
    true true true true true true
