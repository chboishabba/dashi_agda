module DASHI.Arithmetic.SignedSSPOrderedTransportObserverExact where

-- Observer of the original signed weave, with independently supplied
-- Heisenberg labels. No inferred SSP-to-group action and no guard admission.
-- Classical Heisenberg cocycle; original DASHI source and residual owners.
-- Source-written, kernel acceptance pending.

open import DASHI.Core.Prelude
open import DASHI.Algebra.Trit using (Trit; pos; zer)
import DASHI.Biology.SignedSSPFRACTRANWeaveExact as S
import DASHI.Biology.SignedSSPWeaveSemanticCoreReplayExact as C
import DASHI.Moonshine.Monster3BFiniteHeisenbergCentralExtensionExact as H
import DASHI.Moonshine.Monster3BFiniteHeisenbergGeneratorsExact as G
import DASHI.Core.ConsumerIndexedResidualRefinementExact as R

record LabelledEvent : Set where
  constructor labelled
  field
    instruction : S.WeaveInstruction
    transport : H.Heisenberg6
open LabelledEvent public

sourceWord : List LabelledEvent → List S.WeaveInstruction
sourceWord [] = []
sourceWord (x ∷ xs) = instruction x ∷ sourceWord xs

arithmetic : List LabelledEvent → C.SignedSemanticCore
arithmetic xs = C.executeSemanticCore (sourceWord xs) C.zeroSemanticCore

orderedTransport : List LabelledEvent → H.Heisenberg6
orderedTransport [] = H.identityH
orderedTransport (x ∷ xs) = H.compose (transport x) (orderedTransport xs)

centralReadout : List LabelledEvent → Trit
centralReadout xs = H.centralPhase (orderedTransport xs)

-- Same original source word, different supplied ordered labels.
-- This is a collision on the explicitly labelled domain, not a theorem
-- assigning those two transport labels to the actual FRACTRAN instruction.
leftWord rightWord : List LabelledEvent
leftWord =
  labelled (S.introducePrime S.ssp2) (H.translationGenerator G.axis0) ∷
  labelled (S.introducePrime S.ssp3) (H.modulationGenerator G.axis0) ∷ []
rightWord =
  labelled (S.introducePrime S.ssp2) (H.modulationGenerator G.axis0) ∷
  labelled (S.introducePrime S.ssp3) (H.translationGenerator G.axis0) ∷ []

sameSource : sourceWord leftWord ≡ sourceWord rightWord
sameSource = refl

sameArithmetic : arithmetic leftWord ≡ arithmetic rightWord
sameArithmetic = refl

leftCentral : centralReadout leftWord ≡ zer
leftCentral = refl

rightCentral : centralReadout rightWord ≡ pos
rightCentral = refl

centralCollision : R.ConsumerRelevantCollision arithmetic centralReadout
centralCollision =
  R.consumer-relevant-collision leftWord rightWord sameArithmetic (λ ())

arithmeticNotTransportSufficient :
  R.ConsumerSufficient arithmetic centralReadout → ⊥
arithmeticNotTransportSufficient =
  R.coarseCollisionBlocksSufficiency centralCollision
