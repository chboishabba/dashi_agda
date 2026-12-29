module DASHI.ComputerScience.ShorPrefixResourceTraceExact where

-- Actual same-register prefix, with explicit resource granularity.
-- This is not an elementary-gate compiler or hardware estimate.
open import DASHI.Core.Prelude
open import Data.List.Base using (_++_; length)
open import Data.List.Properties using (length-++)
import DASHI.Foundations.Base369Nat as B369
import DASHI.Algebra.Quantum.FiniteQuantumRegister as F
import DASHI.Algebra.Quantum.QuantumFourierTransformFinite as Q
import DASHI.Algebra.Quantum.ShorCyclicQFTCarrierTransportExact as Fourier
import DASHI.Algebra.Quantum.ShorAmplitudeExecutionPrefixExact as P
import DASHI.ComputerScience.FibreProgramComplexityExact as C
import DASHI.Core.ConsumerIndexedResidualRefinementExact as O

module Replay {B : F.FiniteBasis} {R : F.FiniteQuantumRegister B}
  {Label : Set} (action : Label → F.ReversibleCircuit R) where

  execute : List Label → F.State R → F.State R
  execute [] x = x
  execute (a ∷ as) x = execute as (F.run (action a) x)

  states : List Label → F.State R → List (F.State R)
  states [] x = x ∷ []
  states (a ∷ as) x = x ∷ states as (F.run (action a) x)

  path : List Label → F.State R → C.ExecutionFibrePath (F.State R)
  path as x = C.executionFibrePath (states as x)

  steps : ∀ as x → C.pathTransitionCount (path as x) ≡ length as
  steps [] x = refl
  steps (a ∷ []) x = refl
  steps (a ∷ b ∷ bs) x =
    cong suc (steps (b ∷ bs) (F.run (action a) x))

  executeAppend : ∀ as bs x →
    execute (as ++ bs) x ≡ execute bs (execute as x)
  executeAppend [] bs x = refl
  executeAppend (a ∷ as) bs x =
    executeAppend as bs (F.run (action a) x)

  -- A trace realizes the declared circuit only if it agrees on every
  -- input state, not just on one successful observation.
  Realizes : List Label → F.ReversibleCircuit R → Set
  Realizes as c = ∀ x → execute as x ≡ F.run c x

data PrefixLabel : Set where
  oracleStage fourierStage : PrefixLabel

module ActualPrefix
    {B : F.FiniteBasis} {base modulus : Nat}
    {nz : B369.NonZero modulus}
    {R : F.FiniteQuantumRegister B} {SourceState : Set}
    {sourceDFT : Fourier.CyclicDFTAction SourceState}
    (p : P.ShorAmplitudeExecutionPrefix B base modulus nz R sourceDFT) where

  action : PrefixLabel → F.ReversibleCircuit R
  action oracleStage = P.amplitudeOracleCircuit p
  action fourierStage = Q.fourierCircuit (P.amplitudeFourierTransform p)

  module Coarse = Replay action

  labels : List PrefixLabel
  labels = oracleStage ∷ fourierStage ∷ []

  sameState : ∀ x →
    Coarse.execute labels x ≡
    Q.fourier (P.amplitudeFourierTransform p)
      (F.run (P.amplitudeOracleCircuit p) x)
  sameState x = refl

  pathCount : ∀ x → C.pathTransitionCount (Coarse.path labels x) ≡ 2
  pathCount x = Coarse.steps labels x

  -- A named, fixed primitive library is a further authority. Its lists
  -- must realize the two actual source maps on ALL states.
  module Refined {Primitive : Set}
    (primitive : Primitive → F.ReversibleCircuit R)
    (oracleTrace fourierTrace : List Primitive)
    (oracleExact : Replay.Realizes primitive oracleTrace (action oracleStage))
    (fourierExact : Replay.Realizes primitive fourierTrace (action fourierStage)) where

    module Fine = Replay primitive

    combined : List Primitive
    combined = oracleTrace ++ fourierTrace

    sameEndpoint : ∀ x →
      Fine.execute combined x ≡ Coarse.execute labels x
    sameEndpoint x =
      trans (Fine.executeAppend oracleTrace fourierTrace x)
        (trans (cong (Fine.execute fourierTrace) (oracleExact x))
          (fourierExact (F.run (action oracleStage) x)))

    derivedTransitions : ∀ x →
      C.pathTransitionCount (Fine.path combined x) ≡ length combined
    derivedTransitions = Fine.steps combined

-- Concrete endpoint collision on a public abstract reversible register.
-- An identity instruction is a trace occurrence, not a claim of a
-- physical gate. Empty and padded traces have identical endpoints.
module EndpointBoundary {B : F.FiniteBasis} (R : F.FiniteQuantumRegister B)
    (x : F.State R) where
  action : Bool → F.ReversibleCircuit R
  action _ = F.identityCircuit R

  observe : Bool → F.State R
  observe b = x

  count : Bool → Nat
  count false = zero
  count true = length (true ∷ [])

  actual : Bool → List Bool
  actual false = []
  actual true = true ∷ []

  endpoint : ∀ b → Replay.execute action (actual b) x ≡ observe b
  endpoint false = refl
  endpoint true = refl

  countExact : ∀ b → C.pathTransitionCount (Replay.path action (actual b) x) ≡ count b
  countExact false = refl
  countExact true = refl

  different : count false ≡ count true → ⊥
  different ()

  collision : O.ConsumerRelevantCollision observe count
  collision = O.consumer-relevant-collision false true refl different

  notSufficient : O.ConsumerSufficient observe count → ⊥
  notSufficient = O.coarseCollisionBlocksSufficiency collision

-- Translation is paid against the concrete source and target circuit
-- semantics. The embedding need not identify state carriers.
module Translation
  {B B' : F.FiniteBasis}
  {R : F.FiniteQuantumRegister B} {R' : F.FiniteQuantumRegister B'}
  {L M : Set}
  (source : L → F.ReversibleCircuit R)
  (target : M → F.ReversibleCircuit R')
  (embed : F.State R → F.State R')
  (expand : L → List M)
  (commutes : ∀ l x →
    Replay.execute target (expand l) (embed x) ≡
    embed (F.run (source l) x)) where

  module Src = Replay source
  module Dst = Replay target

  translate : List L → List M
  translate [] = []
  translate (l ∷ ls) = expand l ++ translate ls

  translateExact : ∀ ls x →
    Dst.execute (translate ls) (embed x) ≡ embed (Src.execute ls x)
  translateExact [] x = refl
  translateExact (l ∷ ls) x =
    trans (Dst.executeAppend (expand l) (translate ls) (embed x))
      (trans (cong (Dst.execute (translate ls)) (commutes l x))
        (translateExact ls (F.run (source l) x)))

  expansionCost : List L → Nat
  expansionCost [] = zero
  expansionCost (l ∷ ls) = length (expand l) + expansionCost ls

  lengthExact : ∀ ls → length (translate ls) ≡ expansionCost ls
  lengthExact [] = refl
  lengthExact (l ∷ ls)
    rewrite length-++ (expand l) {ys = translate ls} | lengthExact ls = refl

  -- The bound has a declared per-label premise. It cannot be inferred
  -- from a shared endpoint or from the source's abstract step count.
  budget : Nat → List L → Nat
  budget k [] = zero
  budget k (_ ∷ ls) = k + budget k ls

  costBound : ∀ k → (∀ l → length (expand l) ≤ k) →
    ∀ ls → length (translate ls) ≤ budget k ls
  costBound k h [] = z≤n
  costBound k h (l ∷ ls)
    rewrite length-++ (expand l) {ys = translate ls} =
      +-mono-≤ (h l) (costBound k h ls)

  derivedTargetCost : ∀ ls x →
    C.pathTransitionCount (Dst.path (translate ls) (embed x)) ≡
    expansionCost ls
  derivedTargetCost ls x = trans (Dst.steps (translate ls) (embed x)) (lengthExact ls)
