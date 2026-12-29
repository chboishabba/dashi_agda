module DASHI.Biology.AliceBrownTranche1Source08AIFeedback2024Exact where

open import Agda.Builtin.Bool using (Bool; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.String using (String)

import DASHI.Biology.AliceBrownTranche1TenSourcesExact as T
import DASHI.Biology.CrossPaperDialecticalDevelopment as Development

------------------------------------------------------------------------
-- Source-local formalisation: AIFeedback2024
--
-- This module prints the formalisation of one document explicitly. It
-- reuses the shared tranche record but exposes the document's own source
-- object, claim register, contribution, boundary and prior-art anchor.
------------------------------------------------------------------------

sourceFormalisation : T.TrancheSource
sourceFormalisation = T.aiFeedback2024

sourceFormalisationIsSourceClaim :
  T.claimRegister sourceFormalisation ≡ Development.sourcePaperClaim
sourceFormalisationIsSourceClaim = refl

sourceFormalisationPriorArt : T.PriorArtAnchor
sourceFormalisationPriorArt = T.feedbackClassificationAnchor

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
documentSpecificBoundary = "Bounded classifier-feasibility record; no student meaning or pedagogical authority."

formalisationCredit : String
formalisationCredit =
  "Johl Brown / DASHI source-local formalisation; original document authorship remains with the listed source authors."
