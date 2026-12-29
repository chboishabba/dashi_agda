module DASHI.Biology.AliceBrownUnderReviewInventoryGapExact where

open import Agda.Builtin.Bool using (Bool; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.String using (String)

------------------------------------------------------------------------
-- The CV summary reports eight papers under review. Six are named in the
-- CV and formalised separately; two remain unidentified.
------------------------------------------------------------------------

underReviewCount : Nat
underReviewCount = 8

underReviewCountIsEight : underReviewCount ≡ 8
underReviewCountIsEight = refl

identifiedUnderReviewCount : Nat
identifiedUnderReviewCount = 6

identifiedUnderReviewCountIsSix : identifiedUnderReviewCount ≡ 6
identifiedUnderReviewCountIsSix = refl

unidentifiedUnderReviewCount : Nat
unidentifiedUnderReviewCount = 2

unidentifiedUnderReviewCountIsTwo : unidentifiedUnderReviewCount ≡ 2
unidentifiedUnderReviewCountIsTwo = refl

underReviewTitlesPartiallyAvailable : Bool
underReviewTitlesPartiallyAvailable = true

underReviewMetadataBoundary : String
underReviewMetadataBoundary =
  "Six under-review entries are named and two remain unidentified; no metadata is invented for the two unresolved entries."

underReviewFormalisationStatus : String
underReviewFormalisationStatus =
  "The six named entries are source-local records. Possible version overlap is retained as a boundary and not counted as duplicate publication evidence."
