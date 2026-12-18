module DASHI.Philosophy.CoherentExistentialCompletionExact where

------------------------------------------------------------------------
-- DASHI extension, 2026-12-13. See
-- Docs/PhilosophyCompletionGluingCrossPollination20261204.md and
-- Docs/roadmaps/CoherentUniversalInhabitation20261213.md.
-- Historical calibration (not theorem attribution): Hegel, Science of
-- Logic, Doctrine of Essence, Contradiction §§955–959; Žižek, The Parallax
-- View (MIT Press 2006); Alain Badiou, Being and Event, trans. Oliver
-- Feltham (Continuum 2005); Akalaṅka as analysed by Shree Nahata,
-- DOI 10.1007/s10781-024-09575-7. Existing source owners retain their
-- own provenance, including JMD/meta-introspector supplied constructions.
-- Standard natural maps, retracts and disjoint unions are not novelty claims.
------------------------------------------------------------------------

open import DASHI.Core.Prelude
import DASHI.Reasoning.CoherentUniversalInhabitationExact as U
import DASHI.Philosophy.ProcessOntology as Process
import DASHI.Philosophy.ClosureKinds as Closure
import DASHI.Philosophy.PolyphonicRelation as Poly
import DASHI.Core.BadiouVoidCountAsOneBoundaryExact as Badiou
import DASHI.Reasoning.TrialecticProductiveJoinDescentExact as Trial
import DASHI.Philosophy.ConditionalPredicationTrialecticAcquisitionExact as Pred
import DASHI.Core.QueryFactorisationSufficiency as Query

module Comparison {Context : Set} {Arrow : Context → Context → Set}
    {Old New : Context → Set}
    (D : U.ContextDiagram Context Arrow Old)
    (E : U.ContextDiagram Context Arrow New) where

  record NaturalMap : Set where
    field
      forward : (c : Context) → Old c → New c
      commutes : ∀ {c d} (a : Arrow c d) (x : Old c) →
        U.transport E a (forward c x) ≡ forward d (U.transport D a x)

  open NaturalMap public

  record FaithfulExtension : Set where
    field
      map : NaturalMap
      reflects : (c : Context) (x y : Old c) →
        forward map c x ≡ forward map c y → x ≡ y

  open FaithfulExtension public

  -- Backward transport compatible with ALL original constraints would
  -- produce an old global inhabitant from a new one. This is stronger
  -- than a pointwise decoder; a decoder can exist but fail naturality.
  record Reopening : Set where
    field
      reopen : (c : Context) → New c → Old c
      reopenCommutes : ∀ {c d} (a : Arrow c d) (y : New c) →
        U.transport D a (reopen c y) ≡ reopen d (U.transport E a y)

  open Reopening public

  reopenSection : Reopening → U.UniversalExists E → U.UniversalExists D
  reopenSection R s = record
    { choose = λ c → reopen R c (U.choose s c)
    ; coherent = λ {c} {d} a →
        trans (reopenCommutes R a (U.choose s c))
          (cong (reopen R d) (U.coherent s a))
    }

  noNaturalReopening :
    (U.UniversalExists D → ⊥) → U.UniversalExists E → Reopening → ⊥
  noNaturalReopening absent present R = absent (reopenSection R present)

  naturalPath : (M : NaturalMap) → ∀ {c d}
    (p : U.TransportPath Arrow c d) (x : Old c) →
    U.pathMap E p (forward M c x) ≡ forward M d (U.pathMap D p x)
  naturalPath M U.stay x = refl
  naturalPath M (U.step a p) x =
    trans (cong (U.pathMap E p) (commutes M a x))
      (naturalPath M p (U.transport D a x))

  -- If a new section has an old root value and every context can be
  -- reached from that root, it is actually an old section.
  -- This rules out an allegedly new synthesis that is merely old data
  -- presented in a different chart.
  recoverOldFromRoot : (I : FaithfulExtension)
    (s : U.UniversalExists E) (root : Context)
    (paths : (c : Context) → U.TransportPath Arrow root c)
    (x : Old root) → forward (map I) root x ≡ U.choose s root →
    U.UniversalExists D
  recoverOldFromRoot I s root paths x atRoot =
    record
      { choose = λ c → U.pathMap D (paths c) x
      ; coherent = λ {c} {d} a →
          reflects I d
            (U.transport D a (U.pathMap D (paths c) x))
            (U.pathMap D (paths d) x)
            (trans (sym (commutes (map I) a (U.pathMap D (paths c) x)))
              (trans (cong (U.transport E a) (imageAt c))
                (trans (U.coherent s a) (sym (imageAt d)))))
      }
    where
      imageAt : (c : Context) →
        forward (map I) c (U.pathMap D (paths c) x) ≡ U.choose s c
      imageAt c =
        trans (sym (naturalPath (map I) (paths c) x))
          (trans (cong (U.pathMap E (paths c)) atRoot)
            (U.pathCoherence s (paths c)))

  rootNovelty : (I : FaithfulExtension)
    (absent : U.UniversalExists D → ⊥)
    (s : U.UniversalExists E) (root : Context)
    (paths : (c : Context) → U.TransportPath Arrow root c)
    (x : Old root) → forward (map I) root x ≡ U.choose s root → ⊥
  rootNovelty I absent s root paths x equality =
    absent (recoverOldFromRoot I s root paths x equality)

  -- A domain must actually supply the admissibility evidence and
  -- residual receipt. A newly inhabited formal diagram alone is not
  -- proof of physical, social or philosophical adequacy.
  record CertifiedCompletion (Admissibility Residual : Set) : Set where
    field
      extension : FaithfulExtension
      oldObstruction : U.UniversalExists D → ⊥
      newInhabitant : U.UniversalExists E
      admissibilityEvidence : Admissibility
      retainedResidual : Residual

  open CertifiedCompletion public

  -- A completion is not equisatisfiable with an uninhabited source.
  completionRefutesReopening : ∀ {A R : Set} →
    CertifiedCompletion A R → Reopening → ⊥
  completionRefutesReopening C =
    noNaturalReopening (oldObstruction C) (newInhabitant C)

------------------------------------------------------------------------
-- Trivial adjoin-one construction. This is deliberately a warning:
-- every diagram acquires a section if one is permitted to freely add
-- an everywhere fixed state. This is not a domain admissibility proof.
------------------------------------------------------------------------

module AdjoinOne {Context : Set} {Arrow : Context → Context → Set}
    {Old : Context → Set} (D : U.ContextDiagram Context Arrow Old) where

  liftedMap : ∀ {c d} → Arrow c d → (Old c ⊎ ⊤) → (Old d ⊎ ⊤)
  liftedMap a (inj₁ x) = inj₁ (U.transport D a x)
  liftedMap a (inj₂ tt) = inj₂ tt

  liftedDiagram : U.ContextDiagram Context Arrow (λ c → Old c ⊎ ⊤)
  liftedDiagram = record { transport = liftedMap }

  module M = Comparison D liftedDiagram

  leftReflects : ∀ {X : Set} {x y : X} →
    (inj₁ {B = ⊤} x ≡ inj₁ y) → x ≡ y
  leftReflects refl = refl

  oldEmbedding : M.FaithfulExtension
  oldEmbedding = record
    { map = record { forward = λ c → inj₁ ; commutes = λ a x → refl }
    ; reflects = λ c x y → leftReflects
    }

  freelyAdjoinedSection : U.UniversalExists liftedDiagram
  freelyAdjoinedSection = record
    { choose = λ c → inj₂ tt
    ; coherent = λ a → refl
    }

  noReopeningIfOriginallyEmpty :
    (U.UniversalExists D → ⊥) → M.Reopening → ⊥
  noReopeningIfOriginallyEmpty absent =
    M.noNaturalReopening absent freelyAdjoinedSection

------------------------------------------------------------------------
-- Native binary → ternary completion, retaining both old signs and
-- all original edge transports. No claim that neutral is an epistemic
-- zero, Badiou's void, or a universally productive synthesis.
------------------------------------------------------------------------

module BT = Comparison U.binaryCycle U.ternaryCycle

embedSign : Bool → U.Sign
embedSign false = U.negative
embedSign true = U.positive

embedReflects : (x y : Bool) → embedSign x ≡ embedSign y → x ≡ y
embedReflects false false p = refl
embedReflects false true ()
embedReflects true false ()
embedReflects true true p = refl

signCommutes : ∀ {c d} (a : U.CycleArrow c d) (x : Bool) →
  U.ternaryMap a (embedSign x) ≡ embedSign (U.cycleMap a x)
signCommutes U.ab x = refl
signCommutes U.bc x = refl
signCommutes U.ca false = refl
signCommutes U.ca true = refl

binaryTernaryEmbedding : BT.FaithfulExtension
binaryTernaryEmbedding = record
  { map = record { forward = λ c → embedSign ; commutes = signCommutes }
  ; reflects = λ c → embedReflects
  }

cyclePaths : (r c : U.Corner) → U.TransportPath U.CycleArrow r c
cyclePaths U.A U.A = U.stay
cyclePaths U.A U.B = U.step U.ab U.stay
cyclePaths U.A U.C = U.step U.ab (U.step U.bc U.stay)
cyclePaths U.B U.A = U.step U.bc (U.step U.ca U.stay)
cyclePaths U.B U.B = U.stay
cyclePaths U.B U.C = U.step U.bc U.stay
cyclePaths U.C U.A = U.step U.ca U.stay
cyclePaths U.C U.B = U.step U.ca (U.step U.ab U.stay)
cyclePaths U.C U.C = U.stay

-- Cardinal lower bound in witness form: for ANY faithful extension of
-- the binary cycle, every corner must contain a value outside the image
-- of both original inhabitants. No finite enumeration is needed.
module AnyCycleCompletion {New : U.Corner → Set}
    (E : U.ContextDiagram U.Corner U.CycleArrow New) where

  module M = Comparison U.binaryCycle E

  everyCornerRequiresNewValue : (I : M.FaithfulExtension)
    (s : U.UniversalExists E) (c : U.Corner) →
    (x : Bool) → M.forward (M.map I) c x ≡ U.choose s c → ⊥
  everyCornerRequiresNewValue I s c =
    M.rootNovelty I U.noBinaryUniversalExistence s c (cyclePaths c)

everyCompletedCornerNovel : (s : U.UniversalExists U.ternaryCycle)
  (c : U.Corner) (x : Bool) → embedSign x ≡ U.choose s c → ⊥
everyCompletedCornerNovel s c =
  AnyCycleCompletion.everyCornerRequiresNewValue U.ternaryCycle
    binaryTernaryEmbedding s c

noBinaryNaturalReopening : BT.Reopening → ⊥
noBinaryNaturalReopening =
  BT.noNaturalReopening U.noBinaryUniversalExistence U.neutralUniversal

-- Actual non-conservative change in the realizability question, not
-- a change of mathematical truth about the original binary source.
binaryTernaryFormalCompletion : BT.CertifiedCompletion ⊤ Process.AbsenceKind
binaryTernaryFormalCompletion = record
  { extension = binaryTernaryEmbedding
  ; oldObstruction = U.noBinaryUniversalExistence
  ; newInhabitant = U.neutralUniversal
  ; admissibilityEvidence = tt
  ; retainedResidual = Process.formalObstruction
  }

-- The unit evidence above admits only the synthetic formal example.

------------------------------------------------------------------------
-- Existing philosophical carriers: consume actual source witnesses.
------------------------------------------------------------------------

countedSurfaceDoesNotRecoverMultiplicity :
  (recover : Badiou.CountedPresentation → Badiou.PresentedMultiplicity) →
  ((x : Badiou.PresentedMultiplicity) → recover (Badiou.countAsOne x) ≡ x) → ⊥
countedSurfaceDoesNotRecoverMultiplicity recover law =
  Badiou.voidIsNotPluralPresentation
    (trans (sym (law Badiou.voidPresentation))
      (trans (cong recover Badiou.voidAndPluralShareCountedSurface)
        (law Badiou.pluralPresentation)))

-- A distinct face is a real residual, not reconstructed by naming the
-- three edges as a complete synthesis. Reuse the existing actual pair.
noEdgeOnlyFace :
  Query.FactorsThrough Pred.faceQuestions Pred.edges Pred.faceQuestion → ⊥
noEdgeOnlyFace = Pred.edgesDoNotDetermineFace

retainedFaceAnswersQuestion :
  Query.FactorsThrough Pred.faceQuestions Pred.completedSurface Pred.faceQuestion
retainedFaceAnswersQuestion = Pred.faceFactorsThroughCompletion

closureRemainsIndexed : Closure.stageNineIsFinalTruth
  Closure.canonicalClosureBoundary ≡ false
closureRemainsIndexed = Closure.canonicalStageNineNotFinal

polyphonyDoesNotForceUnity : Poly.oneFinalSynthesisRequired
  Poly.canonicalPolyphonyBoundary ≡ false
polyphonyDoesNotForceUnity = Poly.canonicalNoForcedFinalSynthesis
