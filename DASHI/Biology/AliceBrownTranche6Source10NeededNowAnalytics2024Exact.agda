module DASHI.Biology.AliceBrownTranche6Source10NeededNowAnalytics2024Exact where

open import Agda.Builtin.Bool using (Bool; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.String using (String)

import DASHI.Biology.AliceBrownTranche1TenSourcesExact as T
import DASHI.Biology.AliceBrownTranche6TenSourcesExact as U
import DASHI.Biology.CrossPaperDialecticalDevelopment as Development

------------------------------------------------------------------------
-- Source-local formalisation: Learning analytics 2024
------------------------------------------------------------------------

sourceFormalisation : U.Tranche6Source
sourceFormalisation = U.neededNowAnalytics2024

sourceFormalisationIsSourceClaim :
  U.claimRegister sourceFormalisation ≡ Development.sourcePaperClaim
sourceFormalisationIsSourceClaim = refl

sourceFormalisationOutputKind : U.OutputKind
sourceFormalisationOutputKind = U.outputKind sourceFormalisation

sourceFormalisationPriorArt : T.PriorArtAnchor
sourceFormalisationPriorArt = U.priorArtAnchor sourceFormalisation

sourceFormalisationContribution : String
sourceFormalisationContribution = U.sourceContribution sourceFormalisation

sourceFormalisationBoundary : String
sourceFormalisationBoundary = U.sourceBoundary sourceFormalisation

sourceFormalisationRejectsCrossPaperPromotion : Bool
sourceFormalisationRejectsCrossPaperPromotion =
  U.sourceRecordIsNotCrossPaperInference sourceFormalisation

sourceFormalisationRejectsCrossPaperPromotionIsTrue :
  sourceFormalisationRejectsCrossPaperPromotion ≡ true
sourceFormalisationRejectsCrossPaperPromotionIsTrue = refl

formalisationCredit : String
formalisationCredit =
  "Johl Brown / DASHI source-local formalisation; original document authorship remains with the listed source authors."
