module DASHI.Culture.XiDialecticalStrategicSource20261208Exact where

open import DASHI.Core.Prelude
import DASHI.Core.AttributedSourceCore as Source
import DASHI.Core.DialecticalMaterialRevisionExact as Revision
import DASHI.Culture.DialecticalMaterialismObserverRevisionCrossPollinationExact as Marx

-- Historical attribution, not imported proof or a claim of DASHI ancestry.
finance2024 : Source.AttributedSource
finance2024 = Source.mkNoDOISource
  "Xi Jinping"
  "Pursuing a Financial Development Path with Chinese Characteristics to Boost China's Strength in Finance"
  "TheoryChina official English translation, 2026-06-10; speech 2024-01-16"
  "2024"
  "https://en.theorychina.org.cn/c/2026-06-10/1546489.shtml"
  Source.governmentSource
  "Finance should serve the real economy; unchecked internal circulation and expansion can lead to crisis. Normative doctrine, not empirical calibration."
  Source.publicAttribution

opportunity2020 : Source.AttributedSource
opportunity2020 = Source.mkNoDOISource
  "Xi Jinping"
  "Speech at the Symposium of Experts in Economic and Social Fields"
  "Xinhua 2020-08-24; Georgetown CSET translation"
  "2020"
  "https://cset.georgetown.edu/publication/xi-jinping-speech-at-the-symposium-of-experts-in-economic-and-social-fields/"
  Source.institutionalSource
  "Dialectically assess opportunities and challenges; domestic circulation and continued external cooperation."
  Source.publicAttribution

dependence2020 : Source.AttributedSource
dependence2020 = Source.mkNoDOISource
  "Xi Jinping"
  "Certain Major Issues for Our National Medium- to Long-Term Economic and Social Development Strategy"
  "Speech 2020-04-10; Georgetown CSET translation"
  "2020"
  "https://cset.georgetown.edu/publication/xi-jinping-certain-major-issues-for-our-national-medium-to-long-term-economic-and-social-development-strategy/"
  Source.institutionalSource
  "Long-term strategic positioning; reduce vulnerable dependencies and strengthen others' reliance on domestic supply chains."
  Source.publicAttribution

data PriorAxis : Set where
  productiveAnchor strategicRechart asymmetricDependence : PriorAxis

sourceFor : PriorAxis → Source.AttributedSource
sourceFor productiveAnchor = finance2024
sourceFor strategicRechart = opportunity2020
sourceFor asymmetricDependence = dependence2020

atlas : Source.AttributedSourceAtlas
atlas = Source.mkSourceAtlas
  "Xi economic dialectics"
  "DASHI.Culture.XiDialecticalStrategicSource20261208Exact"
  (finance2024 ∷ opportunity2020 ∷ dependence2020 ∷ [])
  "Attributed political-economic doctrine; no causal, predictive or historical derivation authority."

existingMaterialRevision : Revision.DialecticalMaterialRevisionBoundary
existingMaterialRevision = Revision.canonicalDialecticalMaterialRevisionBoundary

existingMarxBoundary : Marx.DialecticalMaterialismObserverRevisionBoundary
existingMarxBoundary = Marx.canonicalDialecticalMaterialismObserverRevisionBoundary

-- Separate comparative genealogy. Mao's texts are historical philosophical
-- priors, not sources of the arithmetic cut or a theorem of policy success.
maoContradiction1937 : Source.AttributedSource
maoContradiction1937 = Source.mkNoDOISource
  "Mao Zedong" "On Contradiction"
  "Selected Works, Volume I; historical English translation mirror" "1937-08"
  "https://www.marxists.org/reference/archive/mao/selected-works/volume-1/mswv1_17.htm"
  Source.archivalSource
  "Particularity, principal contradiction, principal aspect and changes of material conditions; comparative philosophical provenance, not a numerical causal-ranking rule."
  Source.publicAttribution

maoPractice1937 : Source.AttributedSource
maoPractice1937 = Source.mkNoDOISource
  "Mao Zedong" "On Practice"
  "Selected Works, Volume I; historical English translation mirror" "1937-07"
  "https://www.marxists.info/reference/archive/mao/selected-works/volume-1/mswv1_16.htm"
  Source.archivalSource
  "Knowledge and practice, revision through changed conditions; not a proof of any particular contemporary policy."
  Source.publicAttribution

comparativeAtlas : Source.AttributedSourceAtlas
comparativeAtlas = Source.mkSourceAtlas
  "Mao and Xi comparative material-dialectical priors"
  "DASHI.Culture.XiDialecticalStrategicSource20261208Exact"
  (maoPractice1937 ∷ maoContradiction1937 ∷ opportunity2020 ∷
   dependence2020 ∷ finance2024 ∷ [])
  "Separate historical sources; comparative correspondence does not establish literal formal derivation or political authority."
