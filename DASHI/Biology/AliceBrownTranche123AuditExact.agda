module DASHI.Biology.AliceBrownTranche123AuditExact where

open import Agda.Builtin.Bool using (Bool; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; _+_)
open import Agda.Builtin.String using (String)

import DASHI.Biology.EducationCorpusSourceRegistry as Sources
import DASHI.Biology.AliceBrownTranche1TenSourcesExact as T1
import DASHI.Biology.AliceBrownTranche2TenSourcesExact as T2
import DASHI.Biology.AliceBrownTranche3TenSourcesExact as T3

------------------------------------------------------------------------
-- Audit aggregate for the Alice Brown tranche formalisation branch.
--
-- This module is intentionally an audit attachment, not a promotion into
-- the canonical nine-fibre loom. It makes the branch's actual 30 source-local
-- rows visible and records the distinction between formalisation, source-family
-- admission, manifestation lineage and Digital-ESD evidence admission.
------------------------------------------------------------------------

length : {a : Set} -> List a -> Nat
length [] = 0
length (_ ∷ xs) = 1 + length xs

append : {a : Set} -> List a -> List a -> List a
append [] ys = ys
append (x ∷ xs) ys = x ∷ append xs ys

allAliceBrownTrancheSources : List T1.TrancheSource
allAliceBrownTrancheSources =
  append T1.tranche1TenSources
    (append T2.tranche2TenSources T3.tranche3TenSources)

allAliceBrownTrancheSourcesCount : Nat
allAliceBrownTrancheSourcesCount = length allAliceBrownTrancheSources

allAliceBrownTrancheSourcesCountIsThirty :
  allAliceBrownTrancheSourcesCount ≡ 30
allAliceBrownTrancheSourcesCountIsThirty = refl

tranche1CountIsTen : T1.tranche1SourceCount ≡ 10
tranche1CountIsTen = refl

tranche2CountIsTen : T2.tranche2SourceCount ≡ 10
tranche2CountIsTen = refl

tranche3CountIsTen : T3.tranche3SourceCount ≡ 10
tranche3CountIsTen = refl

canonicalLoomSourceCount : Nat
canonicalLoomSourceCount = length Sources.canonicalEducationCorpusPapers

canonicalLoomSourceCountIsNine : canonicalLoomSourceCount ≡ 9
canonicalLoomSourceCountIsNine = refl

sourceLocalFormalisationIsNotAdmission : Bool
sourceLocalFormalisationIsNotAdmission = true

sourceLocalFormalisationIsNotAdmissionIsTrue :
  sourceLocalFormalisationIsNotAdmission ≡ true
sourceLocalFormalisationIsNotAdmissionIsTrue = refl

manifestationLineageStillRequired : Bool
manifestationLineageStillRequired = true

manifestationLineageStillRequiredIsTrue :
  manifestationLineageStillRequired ≡ true
manifestationLineageStillRequiredIsTrue = refl

independentReviewStillRequired : Bool
independentReviewStillRequired = true

independentReviewStillRequiredIsTrue :
  independentReviewStillRequired ≡ true
independentReviewStillRequiredIsTrue = refl

digitalESDEffectNotAsserted : Bool
digitalESDEffectNotAsserted = true

digitalESDEffectNotAssertedIsTrue :
  digitalESDEffectNotAsserted ≡ true
digitalESDEffectNotAssertedIsTrue = refl

auditReading : String
auditReading =
  "The branch formalises 30 source-local rows in three ten-row tranches. The
   existing canonical Alice loom remains nine source-bound fibres. These rows
   are not admitted to that loom merely by being represented, and they do not
   constitute reviewed Digital-ESD evidence or an ESD effect."
