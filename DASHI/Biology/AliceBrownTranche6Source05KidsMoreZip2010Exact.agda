module DASHI.Biology.AliceBrownTranche6Source05KidsMoreZip2010Exact where

open import Agda.Builtin.Bool using (Bool; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.String using (String)

import DASHI.Biology.AliceBrownTranche1TenSourcesExact as T
import DASHI.Biology.AliceBrownTranche6TenSourcesExact as U
import DASHI.Biology.CrossPaperDialecticalDevelopment as Development

------------------------------------------------------------------------
-- Source-local formalisation: Kids with more Zip 2010
------------------------------------------------------------------------

sourceFormalisation : U.Tranche6Source
sourceFormalisation = U.kidsMoreZip2010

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
