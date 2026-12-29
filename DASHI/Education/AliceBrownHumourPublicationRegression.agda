module DASHI.Education.AliceBrownHumourPublicationRegression where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using ([]; _∷_)

import DASHI.Biology.EducationCorpusSourceRegistry as S
import DASHI.Biology.HumourOnlineEngagementFramework as H
import DASHI.Biology.AliceBrownCorpusLoom as L
import DASHI.Biology.CrossPaperDialecticalDevelopment as D
import DASHI.Education.DigitalESDTransferablePedagogicalPrinciplesExact as P
import DASHI.Education.DigitalESDTransformativePrincipleMatrixExact as M
import DASHI.Education.DigitalESDWorldSourceCoverageCensusExact as C
import DASHI.Education.DigitalESDResearchWorldCorpusCensusExact as W
import DASHI.Education.DigitalESDTransferablePrincipleDerivationMethodExact as Derivation
import DASHI.Education.DigitalESDReciprocalBraidExact as Braid

fibreCount : C.length S.canonicalEducationCorpusPapers ≡ 9
fibreCount = refl

versionCount : C.length L.corpusPublicationIndex ≡ 10
versionCount = refl

discoveryCount : C.length L.corpusBibliographicIndex ≡ 11
discoveryCount = refl

claimIndexCount : C.length H.canonicalPublishedClaims ≡ 17
claimIndexCount = refl

tableOrder :
  H.decodePublishedRows H.publishedTable2Rows ≡ H.canonicalHumourConsiderations
tableOrder = H.publishedOrderPreserved

voiceRelationUsesBothVersions :
  D.relationSourcePublicationVersions D.humourToVoiceRelation ≡
    S.humourFrameworkVersions
voiceRelationUsesBothVersions = refl

engagementIncludesPublication :
  P.principlePublicationIndex P.situatedRelationalEngagementRow ≡
    (S.humourFrameworkPaper ∷ S.humourFrameworkPublishedPaper ∷
     S.onlineSupportStrategiesPaper ∷ S.ecologyOfDataPaper ∷ [])
engagementIncludesPublication = refl

agencyIncludesPublication :
  P.principlePublicationIndex P.constitutiveLearnerAgencyRow ≡
    (S.voiceAgencyPaper ∷ S.onlineSupportStrategiesPaper ∷
     S.humourFrameworkPaper ∷ S.humourFrameworkPublishedPaper ∷ [])
agencyIncludesPublication = refl

matrixUsesOriginalSupport :
  M.matrixRowPedagogicalPublicationIndex M.situatedRelationalEngagementConstraintRow ≡
    P.principlePublicationIndex P.situatedRelationalEngagementRow
matrixUsesOriginalSupport = refl

derivationIndexAgrees :
  Derivation.derivationPublicationIndex ≡ L.corpusPublicationIndex
derivationIndexAgrees = refl

reciprocalIndexAgrees :
  Braid.reciprocalBraidPublicationIndex ≡ L.corpusPublicationIndex
reciprocalIndexAgrees = refl

expandedWorldCount : C.length W.combinedPublicationOccurrences ≡ 40
expandedWorldCount = W.expandedPublicationOccurrenceCount
