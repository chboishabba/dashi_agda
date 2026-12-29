module DASHI.Governance.AgnotologyFaceSuccessorMatchingExact where

open import DASHI.Core.Prelude
import DASHI.Core.TypedDependencyCore as T
import DASHI.Core.AdmissibleReachability as Reach
import DASHI.Core.ConsumerDescentMinimalObserverExact as D
import DASHI.Core.FutureObservationLanguageQuotientExact as Future
import DASHI.Core.FutureLanguageProjectionDefectExact as Defect
import DASHI.Governance.AgnotologyAdmissibleFaceSuccessorExact as S
import DASHI.Governance.AgnotologyAdmissibleFaceTraceExact as Tr
import DASHI.Reasoning.TrialecticGrothendieckAttachedTwoCellDescentExact as A
import DASHI.Reasoning.TrialecticBoundaryFaceNonfactorabilityExact as Face

-- Original DASHI integration, 2026-12-08, ChatGPT assistance.
-- Reuse the canonical future-language owner, not the stronger common-trace
-- congruence notion (which does not guarantee that a trace is available).
-- The following is the standard observation-preserving bisimulation
-- sufficient condition, specialized to proof-bearing admitted actions.
-- This is sufficient, not necessary for trace-language equivalence.

module Matching {W Action Q Code : Set}
  (system : T.DependentActionSystem W Action)
  (query : W → Q) (code : W → Code) where

  StepMatching : Set
  StepMatching =
    ∀ {l r : W} {a : Action} →
    code l ≡ code r →
    (move : T.AdmissibleAction system l a) →
    Σ (T.AdmissibleAction system r a)
      (λ other → code (T.after move) ≡ code (T.after other))

  -- A single universal matching law gives both directions by symmetry.
  matchExecution :
    StepMatching →
    ∀ {actions l r target} →
    code l ≡ code r →
    Reach.Executes system actions l target →
    Σ W (λ other → Reach.Executes system actions r other ×
                   (code target ≡ code other))
  matchExecution matching {r = r} same Reach.executesNil =
    r , (Reach.executesNil , same)
  matchExecution matching same (Reach.executesCons move rest)
    with matching same move
  ... | other , nextSame with matchExecution matching nextSame rest
  ... | target , (execution , finalSame) =
    target , (Reach.executesCons other execution , finalSame)

  matchObservation :
    D.ConsumerSufficient code query → StepMatching →
    ∀ {actions l r value} → code l ≡ code r →
    Future.FutureObservation system query l actions value →
    Future.FutureObservation system query r actions value
  matchObservation sufficient matching same
    (Future.futureObservation target execution observed)
    with matchExecution matching same execution
  ... | other , (run , finalSame) =
    Future.futureObservation other run
      (trans (sym (sufficient target other finalSame)) observed)

  matchingImpliesSafe :
    D.ConsumerSufficient code query → StepMatching →
    Future.FutureLanguageSafeProjection system query code
  matchingImpliesSafe sufficient matching =
    Future.futureLanguageSafeProjection λ same →
      Future.futureObservationEquivalent λ actions value →
        Future.logicalIff
          (matchObservation sufficient matching same)
          (matchObservation sufficient matching (sym same))

module FaceCoverage {Action Q Code : Set}
  (systems : S.LocalSystems Action)
  (Allowed : S.State → Action → Set)
  (Joint : S.State → Action → S.State → Set)
  (label : Action → String)
  (query : S.State → Q) (code : S.State → Code) where

  module C = Tr.TraceContract systems Allowed Joint label
  module M = Matching C.system query code

  matchingPaysSynchronizedCoverage :
    D.ConsumerSufficient code query → M.StepMatching →
    C.SummaryCoverage query code
  matchingPaysSynchronizedCoverage sufficient matching =
    C.safetyImpliesCoverage (M.matchingImpliesSafe sufficient matching)

-- Non-vacuous application to the EXISTING attached face and global
-- successor constructor. Local edge states remain fixed, but a permitted
-- reconsideration has TWO alternative joint face outcomes.
-- These are invented audit semantics, not actual legitimacy or permissions.
data Action : Set where hold reconsider : Action

label : Action → String
label hold = "hold"
label reconsider = "reconsider"

localSystem : T.DependentActionSystem S.Edge Action
localSystem = record
  { Precondition = λ _ _ → ⊤
  ; Postcondition = λ before _ after → after ≡ before
  ; actionLabel = label
  }

systems : S.LocalSystems Action
systems = record { abSystem = localSystem ; bcSystem = localSystem ; caSystem = localSystem }

localHold : (e : S.Edge) (a : Action) → T.AdmissibleAction localSystem e a
localHold e a = record
  { precondition = tt ; after = e ; postcondition = refl
  ; dependencyReceipt = "synthetic edge retention" }

moves : (s : S.State) (a : Action) → S.LocalMoves systems s a
moves s a = S.localMoves (localHold (S.ab s) a)
  (localHold (S.bc s) a) (localHold (S.ca s) a)

compatible : (s : S.State) (a : Action) → S.SuccessorCompatible (moves s a)
compatible s a = A.compatibility (A.descended s)

FaceCode : Set
FaceCode = Face.TriadicFaceRelation

allowedFace : FaceCode → Action → Set
allowedFace f hold = ⊤
allowedFace f reconsider = f ≡ Face.underdeterminedFace

jointFace : FaceCode → Action → FaceCode → Set
jointFace f hold g = g ≡ f
jointFace f reconsider g =
  (g ≡ Face.reciprocalFace) ⊎ (g ≡ Face.coerciveFace)

Allowed : S.State → Action → Set
Allowed s a = allowedFace (A.face s) a

Joint : S.State → Action → S.State → Set
Joint s a t = jointFace (A.face s) a (A.face t)

system : T.DependentActionSystem S.State Action
system = S.globalSystem systems Allowed Joint label

canonicalMove : (s : S.State) (a : Action) (f : FaceCode) →
  Allowed s a → jointFace (A.face s) a f →
  T.AdmissibleAction system s a
canonicalMove s a f allowed joint =
  S.admitGluedSuccessor {Allowed = Allowed} {Joint = Joint} {label = label}
    (moves s a) (compatible s a) f allowed joint

-- Matching an arbitrary admitted move does not assume it was produced by
-- canonicalMove. Its actual after-face and joint receipt are projected.
module FaceMatch = Matching system A.face A.face

faceMatching : FaceMatch.StepMatching
faceMatching {l} {r} {a} same move =
  canonicalMove r a (A.face (T.after move))
    (subst (λ f → allowedFace f a) same (T.precondition move))
    (subst (λ f → jointFace f a (A.face (T.after move))) same
      (S.jointReceipt (T.postcondition move))) , refl

faceCodeFutureSafe :
  Future.FutureLanguageSafeProjection system A.face A.face
faceCodeFutureSafe = FaceMatch.matchingImpliesSafe (λ l r same → same) faceMatching

module C = Tr.TraceContract systems Allowed Joint label

faceCoverage : C.SummaryCoverage A.face A.face
faceCoverage = C.safetyImpliesCoverage faceCodeFutureSafe

-- In particular, availability differs even for a constant present query.
-- The empty trace cannot distinguish these states; reconsider can.
constantQuery : S.State → ⊤
constantQuery _ = tt

reciprocalMoveImpossible :
  T.AdmissibleAction system A.reciprocalAttachedTwoCell reconsider → ⊥
reciprocalMoveImpossible move with T.precondition move
... | ()

reconsiderReciprocal : T.AdmissibleAction system A.underdeterminedAttachedTwoCell reconsider
reconsiderReciprocal = canonicalMove A.underdeterminedAttachedTwoCell reconsider
  Face.reciprocalFace refl (inj₁ refl)

reconsiderCoercive : T.AdmissibleAction system A.underdeterminedAttachedTwoCell reconsider
reconsiderCoercive = canonicalMove A.underdeterminedAttachedTwoCell reconsider
  Face.coerciveFace refl (inj₂ refl)

reconsiderBranchesDiffer :
  A.face (T.after reconsiderReciprocal) ≡ A.face (T.after reconsiderCoercive) → ⊥
reconsiderBranchesDiffer ()

noReciprocalFuture :
  Future.FutureObservation system constantQuery A.reciprocalAttachedTwoCell
    (reconsider ∷ []) tt → ⊥
noReciprocalFuture
  (Future.futureObservation target (Reach.executesCons move rest) observed) =
  reciprocalMoveImpossible move

availabilityDefect :
  Defect.FutureLanguageProjectionDefect system constantQuery A.ordinaryDescentObserver
availabilityDefect = Defect.futureLanguageProjectionDefect
  A.reciprocalAttachedTwoCell A.underdeterminedAttachedTwoCell A.sameOrdinaryDescent
  (reconsider ∷ []) tt
  (Future.futureObservation (T.after reconsiderReciprocal)
    (Reach.executesCons reconsiderReciprocal Reach.executesNil) refl)
  noReciprocalFuture

boundaryNotFutureAvailable :
  Future.FutureLanguageSafeProjection system constantQuery A.ordinaryDescentObserver → ⊥
boundaryNotFutureAvailable safe = Defect.futureLanguageDefectContradictsSafety safe availabilityDefect
