module DASHI.Philosophy.SpectralPoliticsOfDifferenceExact where

-- DASHI / Johl Brown, ChatGPT-assisted, 2026-12-13.
-- Iris Marion Young, Justice and the Politics of Difference (Princeton,
-- 1990); Structural injustice and the politics of difference, in Social
-- Justice and Public Policy (Policy Press, 2008), pp.76–104,
-- DOI 10.1332/policypress/9781861349347.003.0005.
-- Inclusion and Democracy source reused from the existing Cohn/Ibrahim
-- owner. These motivate distinctions, NOT the finite theorems below.
-- Original spectral owners and attribution in ZetaRetainedRelationalPacket
-- and GeneratedRelationalCompletion roadmaps; no analytic-zeta promotion.

open import DASHI.Core.Prelude using
  (Bool; true; false; ⊤; tt; ⊥; Σ; _×_; _,_; proj₁; proj₂;
   Nat; _+_;
   _≡_; refl; sym; trans; cong; []; _∷_)
import DASHI.Core.AttributedSourceCore as Source
import DASHI.Culture.CohnInstitutionalIbrahimDeweyAcquisitionExtensionFourExact as Young
import DASHI.Core.IntersectionalNonFactorability as NF
import DASHI.Algebra.TriadicDepthOneCharacters as P
import DASHI.Reasoning.ZetaRetainedPacketExact as Z
import DASHI.Moonshine.C3CyclotomicAmplitudeAlgebraExact as C
import DASHI.Philosophy.GeneratedRelationalCompletionExact as G
import DASHI.Culture.IndigenousKnowledgeStoryTwoEyedSeeingBidiExact as IK
open import Data.Rational.Base using (0ℚ; 1ℚ)

youngDifferenceBook : Source.AttributedSource
youngDifferenceBook = Source.mkNoDOISource
  "Iris Marion Young" "Justice and the Politics of Difference"
  "Princeton University Press (original 1990; publisher reissue ISBN 9780691235165)"
  "1990" "https://press.princeton.edu/books/paperback/9780691235165/justice-and-the-politics-of-difference"
  Source.academicBookSource
  "Justice exceeds distribution; structural difference and domination require separate attention. Conceptual calibration only."
  Source.publicAttribution

youngPositionalCultural : Source.AttributedSource
youngPositionalCultural = Source.mkDOISource
  "Iris Marion Young" "Structural injustice and the politics of difference"
  "Social Justice and Public Policy: Seeking Fairness in Diverse Societies, Policy Press, pp.76–104"
  "2008" "10.1332/policypress/9781861349347.003.0005"
  "https://doi.org/10.1332/policypress/9781861349347.003.0005"
  Source.academicChapterSource
  "Positional and cultural difference are distinct questions of justice; neither is reducible to the other or to the spectral model."
  Source.publicAttribution

sources : Source.AttributedSourceAtlas
sources = Source.mkSourceAtlas "Politics of difference"
  "DASHI.Philosophy.SpectralPoliticsOfDifferenceExact"
  (youngDifferenceBook ∷ youngPositionalCultural ∷ Young.youngInclusionAndDemocracy ∷ [])
  "Source calibration, not imported mathematical proofs or political authority"

-- Minimality of the native C3 packet: any occupied rotation-closed
-- predicate contains all three phases. Closure is a supplied witness.
module Orbit (Member : P.C3Phase → Set)
  (advance : (x : P.C3Phase) → Member x → Member (Z.step Z.advance x)) where

  fromOne : Member P.phase0 → (y : P.C3Phase) → Member y
  fromOne p P.phase0 = p
  fromOne p P.phase1 = advance P.phase0 p
  fromOne p P.phase2 = advance P.phase1 (advance P.phase0 p)

  allFromAny : (x : P.C3Phase) → Member x →
    (y : P.C3Phase) → Member y
  allFromAny P.phase0 p = fromOne p
  allFromAny P.phase1 p = fromOne (advance P.phase2 (advance P.phase1 p))
  allFromAny P.phase2 p = fromOne (advance P.phase2 p)

-- Source pair is minimal under C2 among supports containing phase1.
-- Unlike C3, this does NOT exclude the distinct singleton {1}.
conjugatePairMinimal : (Member : P.C3Phase → Set) →
  ((x : P.C3Phase) → Member x → Member (Z.step Z.reflect x)) →
  Member P.phase1 → (x : P.C3Phase) → Z.Opposed x → Member x
conjugatePairMinimal Member closed p P.phase0 ()
conjugatePairMinimal Member closed p P.phase1 q = p
conjugatePairMinimal Member closed p P.phase2 q = closed P.phase1 p

------------------------------------------------------------------------
-- Formal presence and effective uptake are different observations.
-- Synthetic model only: phase addresses are not people or demographic
-- identities. Each arrangement has all three positions formally present,
-- exactly one effective uptake position, and identical aggregate counts.
-- The positional relation (which participant can influence) differs.
------------------------------------------------------------------------

data Arrangement : Set where
  uptakeOne uptakeZeta uptakeSquared : Arrangement

formalPresence : Arrangement → Z.PhaseMass
formalPresence _ = Z.phaseMass 1ℚ 1ℚ 1ℚ 0ℚ

uptake : Arrangement → P.C3Phase → Bool
uptake uptakeOne P.phase0 = true
uptake uptakeOne _ = false
uptake uptakeZeta P.phase1 = true
uptake uptakeZeta _ = false
uptake uptakeSquared P.phase2 = true
uptake uptakeSquared _ = false

indicator : Bool → Nat
indicator true = 1
indicator false = 0

uptakeCount : Arrangement → Nat
uptakeCount a =
  indicator (uptake a P.phase0) + indicator (uptake a P.phase1) +
  indicator (uptake a P.phase2)

exactlyOneUptake : (a : Arrangement) → uptakeCount a ≡ 1
exactlyOneUptake uptakeOne = refl
exactlyOneUptake uptakeZeta = refl
exactlyOneUptake uptakeSquared = refl

summary : Arrangement → Z.PhaseMass × Nat
summary a = formalPresence a , uptakeCount a

consumer : Arrangement → Bool
consumer a = uptake a P.phase1

sameSummaryDifferentInfluence : NF.NonFactorabilityWitness summary consumer
sameSummaryDifferentInfluence =
  NF.nonFactorabilityWitness uptakeOne uptakeZeta refl (λ ())

noSummaryOnlyInfluence : NF.FactorsThrough summary consumer → ⊥
noSummaryOnlyInfluence =
  NF.witnessRulesOutEveryFlatFactorisation sameSummaryDifferentInfluence

-- The Fourier moment of the uptake mask, using the ACTUAL phase mass
-- observer, distinguishes which position has uptake.
uptakeMass : Arrangement → Z.PhaseMass
uptakeMass uptakeOne = Z.phaseMass 1ℚ 0ℚ 0ℚ 0ℚ
uptakeMass uptakeZeta = Z.phaseMass 0ℚ 1ℚ 0ℚ 0ℚ
uptakeMass uptakeSquared = Z.phaseMass 0ℚ 0ℚ 1ℚ 0ℚ

uptakeMoment : Arrangement → C.Cyclotomic3
uptakeMoment a = Z.moment (uptakeMass a)

uptakeMomentOne : uptakeMoment uptakeOne ≡ C.one
uptakeMomentOne = refl

uptakeMomentZeta : uptakeMoment uptakeZeta ≡ C.zeta
uptakeMomentZeta = refl

uptakeMomentSquared : uptakeMoment uptakeSquared ≡ C.zetaSquared
uptakeMomentSquared = refl

presenceMomentZero : (a : Arrangement) → Z.moment (formalPresence a) ≡ C.zero
presenceMomentZero a = refl

-- Keep positional and cultural consumers separately indexed. The
-- latter is a synthetic pair from the actual situated knowledge owner.
record SituatedArrangement : Set where
  constructor situated
  field
    position : Arrangement
    knowledge : IK.KnowledgeCarrier

open SituatedArrangement public

positionSummary : SituatedArrangement → Z.PhaseMass × Nat
positionSummary x = summary (position x)

positionQuery : SituatedArrangement → Bool
positionQuery x = consumer (position x)

culturalPermission : SituatedArrangement → IK.PermissionStatus
culturalPermission x = IK.permission (knowledge x)

-- Neither keeping the entire positional arrangement nor its spectrum
-- determines permission. Conversely a common permission/knowledge
-- history does not determine the positional uptake relation.
positionCannotGrantPermission :
  NF.FactorsThrough position culturalPermission → ⊥
positionCannotGrantPermission =
  NF.witnessRulesOutEveryFlatFactorisation
    (NF.nonFactorabilityWitness
      (situated uptakeOne IK.indigenousMedicinalStoryCarrier)
      (situated uptakeOne IK.scientificMedicinalPaperCarrier)
      refl (λ ()))

knowledgeCannotDeterminePosition :
  NF.FactorsThrough knowledge positionQuery → ⊥
knowledgeCannotDeterminePosition =
  NF.witnessRulesOutEveryFlatFactorisation
    (NF.nonFactorabilityWitness
      (situated uptakeOne IK.indigenousMedicinalStoryCarrier)
      (situated uptakeZeta IK.indigenousMedicinalStoryCarrier)
      refl (λ ()))

-- The pair is sufficient for these declared consumers, not universally
-- sufficient for social analysis. Permission is not generated by Fourier
-- inversion, and the existing AdmittedUse requires additional evidence.
retainedObserver : SituatedArrangement → Arrangement × IK.KnowledgeCarrier
retainedObserver x = position x , knowledge x

positionFactors :
  NF.FactorsThrough retainedObserver positionQuery
positionFactors = NF.factorsThrough (λ p → consumer (proj₁ p)) (λ _ → refl)

permissionFactors :
  NF.FactorsThrough retainedObserver culturalPermission
permissionFactors = NF.factorsThrough (λ p → IK.permission (proj₂ p)) (λ _ → refl)

-- Generic authorization remains indexed by the actual generated object.
-- Neither spectral coherence nor a source citation constructs this record.
-- See G.AdmittedUse for the independent domain-authorization record.
