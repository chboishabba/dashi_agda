module DASHI.Biology.AliceBrownTranche4Source10OnlineEngagementHandbookChapter2024Exact where

open import Agda.Builtin.Bool using (Bool; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.String using (String)

import DASHI.Biology.AliceBrownTranche1TenSourcesExact as T
import DASHI.Biology.AliceBrownTranche4TenSourcesExact as U
import DASHI.Biology.CrossPaperDialecticalDevelopment as Development

------------------------------------------------------------------------
-- Source-local formalisation: Online engagement handbook chapter 2024
------------------------------------------------------------------------

sourceFormalisation : T.TrancheSource
sourceFormalisation = U.onlineEngagementHandbookChapter2024

sourceFormalisationIsSourceClaim :
  T.claimRegister sourceFormalisation ≡ Development.sourcePaperClaim
sourceFormalisationIsSourceClaim = refl

sourceFormalisationPriorArt : T.PriorArtAnchor
sourceFormalisationPriorArt = T.priorArtAnchor sourceFormalisation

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

formalisationCredit : String
formalisationCredit =
  "Johl Brown / DASHI source-local formalisation; original document authorship remains with the listed source authors."
