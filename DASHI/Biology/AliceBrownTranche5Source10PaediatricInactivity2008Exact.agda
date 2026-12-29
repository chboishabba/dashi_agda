module DASHI.Biology.AliceBrownTranche5Source10PaediatricInactivity2008Exact where

open import Agda.Builtin.Bool using (Bool; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.String using (String)

import DASHI.Biology.AliceBrownTranche1TenSourcesExact as T
import DASHI.Biology.AliceBrownTranche5TenSourcesExact as U
import DASHI.Biology.CrossPaperDialecticalDevelopment as Development

------------------------------------------------------------------------
-- Source-local formalisation: Paediatric inactivity 2008
------------------------------------------------------------------------

sourceFormalisation : T.TrancheSource
sourceFormalisation = U.paediatricInactivity2008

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
