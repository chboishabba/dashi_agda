module DASHI.Education.DigitalESDSpectralDifferentiatedUniversalityExact where

------------------------------------------------------------------------
-- Johl Brown / DASHI, ChatGPT-assisted, 2026-12-13.
-- Source-bound bridge, not a new ESD evidence schema or empirical result.
-- See Docs/roadmaps/DigitalESDSpectralDifferentiatedUniversality20261213.md.
-- Iris Marion Young, Justice and the Politics of Difference (1990);
-- Inclusion and Democracy, DOI 10.1093/0198297556.001.0001;
-- Structural injustice and the politics of difference (2008), inherited
-- from SpectralPoliticsOfDifferenceExact. Crenshaw DOI 10.2307/1229039,
-- McCall DOI 10.1086/426800. Getenet, Burke, Fanshawe, Brown (2026),
-- DOI 10.1080/01587919.2026.2669288, Results Table 2: reported marginals,
-- not independently reviewed source-part evidence or joint frequencies.
-- Existing institutional, disability, social provisioning and Indigenous
-- source registries remain owners; Fourier algebra is classical.
------------------------------------------------------------------------

open import DASHI.Core.Prelude using
  (Bool; true; false; Nat; ⊥; _×_; _,_; proj₁; proj₂;
   _≡_; refl; sym; trans; cong)
open import Agda.Builtin.List using ([]; _∷_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_)
open import Data.Rational.Tactic.RingSolver using (solve)

import DASHI.Core.IntersectionalNonFactorability as NF
import DASHI.Core.AttributedSourceCore as Source
import DASHI.Education.DigitalESDReciprocalBraidExact as Braid
import DASHI.Education.DigitalESDSocialProvisioningContinuityExact as Provision
import DASHI.Education.DigitalESDDisabilityIntersectionalityAuditExact as Access
import DASHI.Education.DigitalESDInstitutionalDurabilityMaintenanceExact as Durable
import DASHI.Education.DigitalESDRelationalExternalityReturnBridgeExact as Return
import DASHI.Education.DigitalESDOpenAxisStudyPartWorldExact as World
import DASHI.Education.DigitalESDGetenetSourcePartCandidateExact as Getenet
import DASHI.Philosophy.SpectralPoliticsOfDifferenceExact as Young
import DASHI.Reasoning.ZetaRetainedPacketExact as Z
import DASHI.Moonshine.C3CyclotomicAmplitudeAlgebraExact as C

-- The actual distinct source registries are reused, not collapsed.
youngSources : Source.AttributedSourceAtlas
youngSources = Young.sources

reportedStudySource : Source.AttributedSource
reportedStudySource = Getenet.getenetSource

institutionalSources : Source.AttributedSourceAtlas
institutionalSources = Durable.canonicalInstitutionalDurabilitySourceAtlas

provisioningSources : Source.AttributedSourceAtlas
provisioningSources = Provision.canonicalSocialProvisioningSourceAtlas

disabilitySources : Source.AttributedSourceAtlas
disabilitySources = Access.canonicalDisabilityDigitalESDSourceAtlas

------------------------------------------------------------------------
-- Joint synthetic control on actual prior carriers. This product is
-- deliberately a counterexample inventory, not a claimed empirical
-- same-object weld or independence of real-world conditions.
------------------------------------------------------------------------
record AuditState : Set where
  constructor auditState
  field
    access : Access.DisabilityWorld
    provision : Provision.DeliveryWorld
    durability : Durable.DurabilityWorld
    influence : Young.Arrangement
    reciprocity : Braid.BraidState

open AuditState public

Headline : Set
Headline =
  Bool × (Provision.InstructionSurface ×
  (Durable.LaunchSurface ×
  ((Z.PhaseMass × Nat) × Braid.CoarseAgendaObservation)))

headline : AuditState → Headline
headline x =
  Access.broadEquityProjection (access x) ,
  (Provision.instructionProjection (provision x) ,
  (Durable.launchProjection (durability x) ,
  (Young.summary (influence x) , Braid.coarseAgendaObservation (reciprocity x))))

accessible : AuditState → Bool
accessible x = Access.disabilityConsumerAdequate (access x)

provisioned : AuditState → Bool
provisioned x = Provision.socialProvisioningAdequate (provision x)

persistent : AuditState → Bool
persistent x = Durable.institutionallyDurable (durability x)

effectiveVoice : AuditState → Bool
effectiveVoice x = Young.consumer (influence x)

reciprocal : AuditState → Bool
reciprocal x = Braid.braidAdequacy (reciprocity x)

-- A prior witness transports into a composite observer only with a
-- supplied equality of the *whole* composite surface on the pair.
liftCollision : ∀ {A B H Q : Set} {flat : A → B} {query : A → Q}
  (w : NF.NonFactorabilityWitness flat query)
  (embed : A → AuditState) (observe : AuditState → H)
  (q : AuditState → Q) →
  observe (embed (NF.left w)) ≡ observe (embed (NF.right w)) →
  ((x : A) → q (embed x) ≡ query x) →
  NF.NonFactorabilityWitness observe q
liftCollision w embed observe q same agrees =
  NF.nonFactorabilityWitness (embed (NF.left w)) (embed (NF.right w)) same
    (λ equal → NF.situatedOutcomesDiffer w
      (trans (sym (agrees (NF.left w)))
        (trans equal (agrees (NF.right w)))))

baseline : AuditState
baseline = auditState Access.broadEquityAccessible
  Provision.sameInstructionProvisionRetained Durable.launchedWithDurability
  Young.uptakeZeta Braid.reciprocalDigitalESDTransition

varyAccess : Access.DisabilityWorld → AuditState
varyAccess x = record baseline { access = x }

varyProvision : Provision.DeliveryWorld → AuditState
varyProvision x = record baseline { provision = x }

varyDurability : Durable.DurabilityWorld → AuditState
varyDurability x = record baseline { durability = x }

varyInfluence : Young.Arrangement → AuditState
varyInfluence x = record baseline { influence = x }

varyReciprocity : Braid.BraidState → AuditState
varyReciprocity x = record baseline { reciprocity = x }

accessCollision : NF.NonFactorabilityWitness headline accessible
accessCollision = liftCollision Access.broadEquityDisabilityCollision
  varyAccess headline accessible refl (λ _ → refl)

provisionCollision : NF.NonFactorabilityWitness headline provisioned
provisionCollision = liftCollision Provision.instructionalDeliveryProvisioningWitness
  varyProvision headline provisioned refl (λ _ → refl)

durabilityCollision : NF.NonFactorabilityWitness headline persistent
durabilityCollision = liftCollision Durable.launchDurabilityWitness
  varyDurability headline persistent refl (λ _ → refl)

voiceCollision : NF.NonFactorabilityWitness headline effectiveVoice
voiceCollision = liftCollision Young.sameSummaryDifferentInfluence
  varyInfluence headline effectiveVoice refl (λ _ → refl)

reciprocityCollision : NF.NonFactorabilityWitness headline reciprocal
reciprocityCollision = liftCollision Braid.coarseAgendaCollision
  varyReciprocity headline reciprocal refl (λ _ → refl)

data Question : Set where
  effectiveAccess materialProvision continuity consequentialVoice reciprocalESD : Question

answer : Question → AuditState → Bool
answer effectiveAccess = accessible
answer materialProvision = provisioned
answer continuity = persistent
answer consequentialVoice = effectiveVoice
answer reciprocalESD = reciprocal

headlineInsufficient : (q : Question) → NF.FactorsThrough headline (answer q) → ⊥
headlineInsufficient effectiveAccess = NF.witnessRulesOutEveryFlatFactorisation accessCollision
headlineInsufficient materialProvision = NF.witnessRulesOutEveryFlatFactorisation provisionCollision
headlineInsufficient continuity = NF.witnessRulesOutEveryFlatFactorisation durabilityCollision
headlineInsufficient consequentialVoice = NF.witnessRulesOutEveryFlatFactorisation voiceCollision
headlineInsufficient reciprocalESD = NF.witnessRulesOutEveryFlatFactorisation reciprocityCollision

bit : Bool → ℚ
bit true = 1ℚ
bit false = 0ℚ

-- Phase addresses select audit coordinates, not social groups. This
-- is a three-coordinate subobserver, never a complete ESD score.
materialMass : AuditState → Z.PhaseMass
materialMass x = Z.phaseMass
  (bit (accessible x)) (bit (provisioned x)) (bit (persistent x)) 0ℚ

materialSignature : AuditState → ℚ × C.Cyclotomic3
materialSignature x = Z.dc (materialMass x) , Z.moment (materialMass x)

-- Exact inverse identities from the existing phase-mass owner. The
-- signature recovers all three material coordinates (over Q), not just
-- their aggregate count. We state denominator-free equality of recovered
-- coordinates; division by three is valid over Q.
materialSignatureRecoversAccess : (x y : AuditState) →
  materialSignature x ≡ materialSignature y →
  (bit (accessible x) + bit (accessible x)) + bit (accessible x) ≡
  (bit (accessible y) + bit (accessible y)) + bit (accessible y)
materialSignatureRecoversAccess x y same =
  trans (sym (Z.recoverOne (materialMass x)))
    (trans
      (cong (λ p → proj₁ p + C.rationalCoeff (proj₂ p) +
        C.rationalCoeff (proj₂ p) - C.zetaCoeff (proj₂ p)) same)
      (Z.recoverOne (materialMass y)))

materialSignatureRecoversProvision : (x y : AuditState) →
  materialSignature x ≡ materialSignature y →
  (bit (provisioned x) + bit (provisioned x)) + bit (provisioned x) ≡
  (bit (provisioned y) + bit (provisioned y)) + bit (provisioned y)
materialSignatureRecoversProvision x y same =
  trans (sym (Z.recoverZeta (materialMass x)))
    (trans
      (cong (λ p → proj₁ p - C.rationalCoeff (proj₂ p) +
        C.zetaCoeff (proj₂ p) + C.zetaCoeff (proj₂ p)) same)
      (Z.recoverZeta (materialMass y)))

materialSignatureRecoversContinuity : (x y : AuditState) →
  materialSignature x ≡ materialSignature y →
  (bit (persistent x) + bit (persistent x)) + bit (persistent x) ≡
  (bit (persistent y) + bit (persistent y)) + bit (persistent y)
materialSignatureRecoversContinuity x y same =
  trans (sym (Z.recoverSquared (materialMass x)))
    (trans
      (cong (λ p → proj₁ p - C.rationalCoeff (proj₂ p) -
        C.zetaCoeff (proj₂ p)) same)
      (Z.recoverSquared (materialMass y)))

accessOnly provisionOnly : AuditState
accessOnly = record baseline
  { provision = Provision.sameInstructionProvisionShifted
  ; durability = Durable.launchedWithoutSuccessionFunding }
provisionOnly = record baseline
  { access = Access.broadEquityBarrierRetained
  ; durability = Durable.launchedWithoutSuccessionFunding }

equalMaterialCount : Z.dc (materialMass accessOnly) ≡ Z.dc (materialMass provisionOnly)
equalMaterialCount = refl

accessOnlyMoment : Z.moment (materialMass accessOnly) ≡ C.one
accessOnlyMoment = refl

provisionOnlyMoment : Z.moment (materialMass provisionOnly) ≡ C.zeta
provisionOnlyMoment = refl

-- Reuse the actual non-promotion guards on economic performance.
returnBridge : Return.DigitalESDRelationalReturnBoundary
returnBridge = Return.canonicalDigitalESDRelationalReturnBoundary

------------------------------------------------------------------------
-- Mixed spectral readout for two binary coding indicators, embedded as
-- exponents 0,1 in F3. n = total, b,c = marginals, k = overlap.
-- This is a conditional rational identity; nonnegative integral counts
-- and source compatibility require independent admission.
------------------------------------------------------------------------

jointMass : ℚ → ℚ → ℚ → ℚ → Z.PhaseMass
jointMass n b c k = Z.phaseMass
  (n - b - c + k) (b - k + (c - k)) k 0ℚ

jointMoment : ℚ → ℚ → ℚ → ℚ → C.Cyclotomic3
jointMoment n b c k = Z.moment (jointMass n b c k)

jointDC : (n b c k : ℚ) → Z.dc (jointMass n b c k) ≡ n
jointDC n b c k = solve (n ∷ b ∷ c ∷ k ∷ [])

mixedConstantCoeff : (n b c k : ℚ) →
  C.rationalCoeff (jointMoment n b c k) ≡ n - b - c
mixedConstantCoeff n b c k = solve (n ∷ b ∷ c ∷ k ∷ [])

mixedRecoversTripleOverlap : (n b c k : ℚ) →
  b + c - C.zetaCoeff (jointMoment n b c k) ≡ (k + k) + k
mixedRecoversTripleOverlap n b c k = solve (n ∷ b ∷ c ∷ k ∷ [])

-- At fixed marginals, equality of the mixed mode forces equality of
-- triple overlap. Over Q this determines overlap itself.
sameMixedSameTripleOverlap : (n b c k l : ℚ) →
  jointMoment n b c k ≡ jointMoment n b c l →
  (k + k) + k ≡ (l + l) + l
sameMixedSameTripleOverlap n b c k l same =
  trans (sym (mixedRecoversTripleOverlap n b c k))
    (trans (cong (λ a → b + c - C.zetaCoeff a) same)
      (mixedRecoversTripleOverlap n b c l))

-- Actual source accounting is retained; reported counts do not become
-- reviewed response rows or observed co-occurrence from this identity.
reportedCountReconciliation :
  Getenet.reportedCategoryAssignmentCount ≡ Getenet.reportedResponseAssignmentCount
reportedCountReconciliation = Getenet.reportedThemeAccountingReconciles

------------------------------------------------------------------------
-- Attach any numerical consumer to the existing open-axis accounting.
-- The witness requires exact reviewed admission at this part and axis,
-- not only an author-reported theme, a matching DOI or a spectral zero.
------------------------------------------------------------------------
record ReviewedCoordinate (scope : World.StudyWorldScope)
    (world : World.AccountedStudyWorld scope)
    (s : World.Study scope) (p : World.Part scope s)
    (a : World.Axis scope) : Set₁ where
  field
    evidence : World.ReviewedPartAxisEvidence scope s p a
    accountedAsReviewed :
      World.accounting world s p a ≡ World.directReviewed evidence

-- This record is an admission precondition, not a producer of a numeric
-- outcome. A measurement extraction law and relevance to the consumer
-- must still be supplied by the domain.
unscoredNotSpectralZero :
  (World.unscoredCandidate {Scalar = C.Cyclotomic3}) ≡
  World.scalarValue C.zero → ⊥
unscoredNotSpectralZero ()
