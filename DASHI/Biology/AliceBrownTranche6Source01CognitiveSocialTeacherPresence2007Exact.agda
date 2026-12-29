module DASHI.Biology.AliceBrownTranche6Source01CognitiveSocialTeacherPresence2007Exact where

open import Agda.Builtin.Bool using (Bool; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.String using (String)

import DASHI.Biology.AliceBrownTranche1TenSourcesExact as T
import DASHI.Biology.AliceBrownTranche6TenSourcesExact as U
import DASHI.Biology.CrossPaperDialecticalDevelopment as Development

------------------------------------------------------------------------
-- Source-local formalisation: Cognitive social teacher presence 2007
------------------------------------------------------------------------

sourceFormalisation : U.Tranche6Source
sourceFormalisation = U.cognitiveSocialTeacherPresence2007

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
