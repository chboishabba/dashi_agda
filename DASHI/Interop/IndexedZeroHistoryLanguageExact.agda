module DASHI.Interop.IndexedZeroHistoryLanguageExact where

-- Original indexed phase transition + original dependent action and
-- future-language machinery. The summary is exact for every tick word.
open import Agda.Builtin.Bool using (Bool)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Unit using (⊤; tt)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (cong; sym; trans)
import DASHI.Analysis.RHGRHIndexedZeroZetaPhaseResidualWeldExact as Z
import DASHI.Analysis.RHGRHIndexedZeroZetaTransitionSquareExact as S
import DASHI.Core.TypedDependencyCore as D
import DASHI.Core.AdmissibleReachability as R
import DASHI.Core.FutureObservationLanguageQuotientExact as F
import DASHI.Core.FutureEquivalenceCurrentObservationExact as C
import DASHI.Interop.IndexedZeroPuncturedQuarterTurnConsumerExact as W

Frame : Set
Frame = Z.IndexedZeroPhaseFrame Nat Bool Nat

data Tick : Set where
  tick : Tick

system : D.DependentActionSystem Frame Tick
system = record
  { Precondition = λ _ _ → ⊤
  ; Postcondition = λ f _ g → S.advanceOne f ≡ g
  ; actionLabel = λ _ → "original indexed advanceOne"
  }

admit : (f : Frame) → D.AdmissibleAction system f tick
admit f = record
  { precondition = tt
  ; after = S.advanceOne f
  ; postcondition = refl
  ; dependencyReceipt = "original source advanceOne"
  }

run : List Tick → Frame → Frame
run [] f = f
run (tick ∷ xs) f = run xs (S.advanceOne f)

runProof : (xs : List Tick) (f : Frame) → R.Executes system xs f (run xs f)
runProof [] f = R.executesNil
runProof (tick ∷ xs) f = R.executesCons (admit f) (runProof xs (S.advanceOne f))

runUnique : ∀ {xs f g} → R.Executes system xs f g → run xs f ≡ g
runUnique R.executesNil = refl
runUnique (R.executesCons {action = tick} {actions = xs} a rest) =
  trans (cong (run xs) (D.postcondition a)) (runUnique rest)

runStable : ∀ {A : Set} (o : Frame → A) →
  ((f : Frame) → o (S.advanceOne f) ≡ o f) →
  (xs : List Tick) (f : Frame) → o (run xs f) ≡ o f
runStable o stable [] f = refl
runStable o stable (tick ∷ xs) f =
  trans (runStable o stable xs (S.advanceOne f)) (stable f)

stableSummary : ∀ {A : Set} (o : Frame → A) →
  ((f : Frame) → o (S.advanceOne f) ≡ o f) →
  F.ExactFutureLanguageSummary system o o
stableSummary o stable = F.exactFutureLanguageSummary
  (λ code xs answer → code ≡ answer)
  (λ f xs answer → F.logicalIff
    (λ { (F.futureObservation g execution proof) →
      trans (sym (runStable o stable xs f))
        (trans (cong o (runUnique execution)) proof) })
    (λ proof → F.futureObservation (run xs f) (runProof xs f)
      (trans (runStable o stable xs f) proof)))

phaseStable : (f : Frame) → Z.mode (S.advanceOne f) ≡ Z.mode f
phaseStable (Z.indexedZeroPhaseFrame k m s r z) = refl

zeroStable : (f : Frame) → Z.observedZero (S.advanceOne f) ≡ Z.observedZero f
zeroStable (Z.indexedZeroPhaseFrame k m s r z) = refl

phaseFutureSafe : F.FutureLanguageSafeProjection system Z.mode Z.mode
phaseFutureSafe = F.exactSummaryCertifiesFutureLanguageSafety (stableSummary Z.mode phaseStable)

zeroFutureSafe : F.FutureLanguageSafeProjection system Z.observedZero Z.observedZero
zeroFutureSafe = F.exactSummaryCertifiesFutureLanguageSafety (stableSummary Z.observedZero zeroStable)

-- At every history length the original two frames preserve the same
-- zero observation but their phase-sensitive readouts remain distinct.
sameZeroAllHistories : (xs : List Tick) →
  Z.observedZero (run xs Z.balancedObservedZeroWithZeta) ≡
  Z.observedZero (run xs Z.balancedObservedZeroWithZetaSquared)
sameZeroAllHistories xs =
  trans (runStable Z.observedZero zeroStable xs Z.balancedObservedZeroWithZeta)
    (sym (runStable Z.observedZero zeroStable xs Z.balancedObservedZeroWithZetaSquared))

differentPhaseAllHistories : (xs : List Tick) →
  Z.mode (run xs Z.balancedObservedZeroWithZeta) ≡
  Z.mode (run xs Z.balancedObservedZeroWithZetaSquared) → ⊥
differentPhaseAllHistories xs h = distinct
  (trans (sym (runStable Z.mode phaseStable xs Z.balancedObservedZeroWithZeta))
    (trans h (runStable Z.mode phaseStable xs Z.balancedObservedZeroWithZetaSquared)))
  where
  distinct : Z.zetaMode ≡ Z.zetaSquaredMode → ⊥
  distinct ()

zeroNotPhaseFutureSafe : F.FutureLanguageSafeProjection system Z.mode Z.observedZero → ⊥
zeroNotPhaseFutureSafe safe =
  differentPhaseAllHistories []
    (C.futureEquivalentImpliesCurrentObservationEqual
      (F.kernelContainedInFutureEquivalence safe
        {left = Z.balancedObservedZeroWithZeta}
        {right = Z.balancedObservedZeroWithZetaSquared} refl))
