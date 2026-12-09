module DASHI.Philosophy.ConditionalPredicationTrialecticAcquisitionExact where

------------------------------------------------------------------------
-- DASHI comparative extension, 2026-12-04 (source-written).
-- Historical calibration: Akalaṅka, Laghīyastraya 62 and Nyāyaviniścaya,
-- as studied by Shree Nahata, Journal of Indian Philosophy 54 (2026),
-- 423–452, online 2024, DOI 10.1007/s10781-024-09575-7.
-- See DialecticPluralismRepresentationSourceAtlasExact and
-- Docs/PhilosophyCompletionGluingCrossPollination20261204.md.
-- These are register-incidence encodings, NOT a historical truth table.
-- Retain original JMD source owners, DASHI genealogy and all distinct
-- philosophical traditions. No universal acquisition theorem.
------------------------------------------------------------------------

open import DASHI.Core.Prelude
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Data.Product using (_×_; _,_)
import DASHI.Culture.DialecticPluralismRepresentationSourceAtlasExact as Sources
import DASHI.Philosophy.PolyphonicRelation as Polyphony
import DASHI.Core.QueryFactorisationSufficiency as Query
import DASHI.Ontology.EpistemicTrit as Epistemic
import DASHI.Algebra.TetralemmaBridge as Four
import DASHI.Algebra.SixfoldLogic as Six
import DASHI.Core.Base369DialecticRoleBoundaryExact as Roles
import DASHI.Reasoning.TrialecticProductiveJoinDescentExact as Trial
import DASHI.Governance.SexedHistoricalProductiveDialecticalFibreJoinExact as Join
import DASHI.Reasoning.TrialecticSetEffectiveDescentExact as Descent

-- The seven named modes are calibrated against the conditional
-- predications, not equated to SSP trits, Buddhist catuṣkoṭi,
-- epistemic uncertainty, or Hegelian negation.
data SevenMode : Set where
  affirmation denial sequentialBoth inexpressible : SevenMode
  affirmationInexpressible denialInexpressible allThree : SevenMode

record RegisterMask : Set where
  constructor mask
  field
    affirmationRegister denialRegister inexpressibilityRegister : Bool

encode : SevenMode → RegisterMask
encode affirmation = mask true false false
encode denial = mask false true false
encode sequentialBoth = mask true true false
encode inexpressible = mask false false true
encode affirmationInexpressible = mask true false true
encode denialInexpressible = mask false true true
encode allThree = mask true true true

decode : RegisterMask → Maybe SevenMode
decode (mask false false false) = nothing
decode (mask true false false) = just affirmation
decode (mask false true false) = just denial
decode (mask true true false) = just sequentialBoth
decode (mask false false true) = just inexpressible
decode (mask true false true) = just affirmationInexpressible
decode (mask false true true) = just denialInexpressible
decode (mask true true true) = just allThree

decodeEncode : (m : SevenMode) → decode (encode m) ≡ just m
decodeEncode affirmation = refl
decodeEncode denial = refl
decodeEncode sequentialBoth = refl
decodeEncode inexpressible = refl
decodeEncode affirmationInexpressible = refl
decodeEncode denialInexpressible = refl
decodeEncode allThree = refl

-- The empty mask represents absence of selected registers in this
-- codec; it is not an eighth Jain predication or a metaphysical void.
emptyNotPredication : decode (mask false false false) ≡ nothing
emptyNotPredication = refl

forgetInexpressibility : RegisterMask → Bool × Bool
forgetInexpressibility (mask a d i) = a , d

forgetCollision :
  forgetInexpressibility (encode affirmation) ≡
  forgetInexpressibility (encode affirmationInexpressible)
forgetCollision = refl

distinctModes : affirmation ≡ affirmationInexpressible → ⊥
distinctModes ()

-- Exact non-descent on the actual mask projection, not a historical
-- claim that a particular four-valued logic cannot encode Jain texts.
noRecoveryAfterForgetting :
  (recover : Bool × Bool → SevenMode) →
  ((m : SevenMode) → recover (forgetInexpressibility (encode m)) ≡ m) →
  ⊥
noRecoveryAfterForgetting recover round =
  distinctModes (trans (sym (round affirmation))
    (trans (cong recover forgetCollision) (round affirmationInexpressible)))

-- The comparison is context-indexed. Witnessed positive and negative
-- Boolean evaluations at one and the same argument cannot both hold.
-- Two different contexts can carry opposite values without inconsistency.
sameContextNoOpposite : {Context : Set} (p : Context → Bool) (c : Context) →
  p c ≡ true → p c ≡ false → ⊥
sameContextNoOpposite p c positive negative = impossible (trans (sym positive) negative)
  where
    impossible : true ≡ false → ⊥
    impossible ()

contextualOpposition : Bool → Bool
contextualOpposition c = c

differentContextPositive : contextualOpposition true ≡ true
differentContextPositive = refl

differentContextNegative : contextualOpposition false ≡ false
differentContextNegative = refl

-- Actual existing trialectic states, not a newly invented face.
EdgeSurface : Set
EdgeSurface = Join.ProductiveDialecticalJoin ×
              (Join.ProductiveDialecticalJoin × Join.ProductiveDialecticalJoin)

edges : Trial.TrialecticDescentState Trial.DemoView → EdgeSurface
edges s = Trial.edgeAB s , (Trial.edgeBC s , Trial.edgeCA s)

data FaceQuestion : Set where
  faceQuestion : FaceQuestion

faceQuestions : Query.InquiryQuestionFamily
  (Trial.TrialecticDescentState Trial.DemoView) FaceQuestion
faceQuestions = Query.inquiryQuestionFamily
  (λ _ → Trial.TriadicFaceKind) (λ _ → Trial.faceABC)

-- Hegel/Žižek/Jain comparisons motivate asking about a remainder.
-- This proof uses the repo's actual equal-edge/different-face pair;
-- it does not turn the comparison into an external-author theorem.
edgesDoNotDetermineFace :
  Query.FactorsThrough faceQuestions edges faceQuestion → ⊥
edgesDoNotDetermineFace factor = impossible
  (trans (Query.factorisation factor Trial.sameEdgesDifferentFaceLeft)
    (sym (Query.factorisation factor Trial.sameEdgesDifferentFaceRight)))
  where
    impossible : Trial.reciprocalMediation ≡ Trial.unresolvedTriadicResidual → ⊥
    impossible ()

-- Retaining the attached face is an exact sufficient refinement for
-- this one question, NOT a proof that the face can be cheaply acquired.
completedSurface : Trial.TrialecticDescentState Trial.DemoView →
  EdgeSurface × Trial.TriadicFaceKind
completedSurface s = edges s , Trial.faceABC s

faceFactorsThroughCompletion :
  Query.FactorsThrough faceQuestions completedSurface faceQuestion
faceFactorsThroughCompletion =
  Query.factorsThrough (λ { (_ , f) → f }) (λ _ → refl)

-- Keep the existing structured-cover gluing receipt distinct from
-- arbitrary pairwise edge agreement. See Descent.realizeCompatibleLocals.
-- The registered source and mathematical owners above are the actual
-- carriers; no interpretation promotes historical truth or Clay claims.
