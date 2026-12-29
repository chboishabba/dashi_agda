module DASHI.Biology.AliceBrownUnderReviewInventoryGapExact where

open import Agda.Builtin.Bool using (Bool; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.String using (String)

------------------------------------------------------------------------
-- The CV reports eight papers under review but does not identify them.
-- This is a metadata gap, not eight invented source records.
------------------------------------------------------------------------

underReviewCount : Nat
underReviewCount = 8

underReviewCountIsEight : underReviewCount ≡ 8
underReviewCountIsEight = refl

underReviewTitlesAvailable : Bool
underReviewTitlesAvailable = false

underReviewMetadataBoundary : String
underReviewMetadataBoundary =
  "No title, author list, venue, year, DOI or claim is inferred until the eight records are supplied."

underReviewFormalisationStatus : String
underReviewFormalisationStatus =
  "Inventory gap recorded for later completion; no bibliographic or promotion claim is generated from the count alone."
