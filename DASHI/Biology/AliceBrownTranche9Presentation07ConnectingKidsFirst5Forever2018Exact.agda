module DASHI.Biology.AliceBrownTranche9Presentation07ConnectingKidsFirst5Forever2018Exact where

open import Agda.Builtin.Bool using (Bool; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.String using (String)

import DASHI.Biology.AliceBrownTranche1TenSourcesExact as T
import DASHI.Biology.AliceBrownTranche9PresentationsExact as U
import DASHI.Biology.CrossPaperDialecticalDevelopment as Development

sourceFormalisation : U.PresentationSource
sourceFormalisation = U.07connectingkidsfirst5forever2018

sourceFormalisationIsSourceClaim :
  U.claimRegister sourceFormalisation ≡ Development.sourcePaperClaim
sourceFormalisationIsSourceClaim = refl

sourceFormalisationKind : U.PresentationKind
sourceFormalisationKind = U.presentationKind sourceFormalisation

sourceFormalisationPriorArt : T.PriorArtAnchor
sourceFormalisationPriorArt = U.priorArtAnchor sourceFormalisation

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
  "Johl Brown / DASHI source-local formalisation; original presentation authorship remains with the listed presenters."
