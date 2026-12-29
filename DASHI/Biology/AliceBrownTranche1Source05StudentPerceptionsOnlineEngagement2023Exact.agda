module DASHI.Biology.AliceBrownTranche1Source05StudentPerceptionsOnlineEngagement2023Exact where

open import Agda.Builtin.Bool using (Bool; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.String using (String)

import DASHI.Biology.AliceBrownTranche1TenSourcesExact as T
import DASHI.Biology.CrossPaperDialecticalDevelopment as Development

------------------------------------------------------------------------
-- Source-local formalisation: StudentPerceptions2023
--
-- This module prints the formalisation of one document explicitly. It
-- reuses the shared tranche record but exposes the document's own source
-- object, claim register, contribution, boundary and prior-art anchor.
------------------------------------------------------------------------

sourceFormalisation : T.TrancheSource
sourceFormalisation = T.studentPerceptions2023

sourceFormalisationIsSourceClaim :
  T.claimRegister sourceFormalisation ≡ Development.sourcePaperClaim
sourceFormalisationIsSourceClaim = refl

sourceFormalisationPriorArt : T.PriorArtAnchor
sourceFormalisationPriorArt = T.engagementObservationAnchor

sourceFormalisationContribution : String
sourceFormalisationContribution = T.sourceContribution sourceFormalisation

sourceFormalisationBoundary : String
sourceFormalisationBoundary = T.sourceBoundary sourceFormalisation

sourceFormalisationRejectsCrossPaperPromotion : Bool
sourceFormalisationRejectsCrossPaperPromotion =
  T.sourceRecordIsNotCrossPaperInference sourceFormalisation

sourceFormalisationRejectsCrossPaperPromotionIsTrue :
  sourceFormalisationRejectsCrossPaperPromotion ≡ true
sourceFormalisationRejectsCrossPaperPromotionIsTrue = refl

documentSpecificBoundary : String
documentSpecificBoundary = "Situated perception record; no complete student-state claim."

formalisationCredit : String
formalisationCredit =
  "Johl Brown / DASHI source-local formalisation; original document authorship remains with the listed source authors."
