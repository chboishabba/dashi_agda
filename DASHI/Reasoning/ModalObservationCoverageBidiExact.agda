module DASHI.Reasoning.ModalObservationCoverageBidiExact where

-- Sound observed contexts and complete coverage are independent receipts.
-- A positive countermodel needs only soundness; a universal assertion needs
-- coverage. Finite witness closure does not grant action authority.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Data.Empty using (⊥)
import DASHI.Algebra.TetralemmaBridge as T
import DASHI.Reasoning.IndexedModalCatuskotiExact as Modal

infix 4 _∈_
data _∈_ {W : Set} (u : W) : List W → Set where
  here : ∀ {xs} → u ∈ (u ∷ xs)
  there : ∀ {z xs} → u ∈ xs → u ∈ (z ∷ xs)

module Observation (W : Set) (R : W → W → Set)
  (v : W → T.TetralemmaPosition) (w : W) where
  module F = Modal.Frame W R

  record Sample : Set where
    constructor sample
    field
      observed : List W
      sound : (u : W) → u ∈ observed → R w u
  open Sample public

  Complete : Sample → Set
  Complete s = (u : W) → R w u → u ∈ observed s

  UniformOnSample : Sample → T.TetralemmaPosition → Set
  UniformOnSample s x = (u : W) → u ∈ observed s → v u ≡ x

  pairClosesPositive : (s : Sample) (u z : W) →
    u ∈ observed s → z ∈ observed s → (v u ≡ v z → ⊥) → F.Diverse v w
  pairClosesPositive s u z mu mz unequal =
    u , z , sound s u mu , sound s z mz , unequal

  sampleCounterexampleRefutesBox :
    (s : Sample) (u : W) → u ∈ observed s →
    (x : T.TetralemmaPosition) → (v u ≡ x → ⊥) →
    F.Box (λ z → v z ≡ x) w → ⊥
  sampleCounterexampleRefutesBox s u member x mismatch universal =
    mismatch (universal u (sound s u member))

  uniformWithCoverageClosesBox : (s : Sample) → Complete s →
    (x : T.TetralemmaPosition) → UniformOnSample s x →
    F.Box (λ u → v u ≡ x) w
  uniformWithCoverageClosesBox s cover x uniform u reach =
    uniform u (cover u reach)

  boxRestrictsToSoundSample : (s : Sample) (x : T.TetralemmaPosition) →
    F.Box (λ u → v u ≡ x) w → UniformOnSample s x
  boxRestrictsToSoundSample s x universal u member =
    universal u (sound s u member)

-- Explicit incomplete-sample countermodel: root sees both worlds, but the
-- observation records only itself. No syntactic absence becomes invariance.
data World : Set where
  root remote : World

data Reach : World → World → Set where
  rootRoot : Reach root root
  rootRemote : Reach root remote
  remoteRemote : Reach remote remote

value : World → T.TetralemmaPosition
value root = T.affirmation
value remote = T.negation

module O = Observation World Reach value root
module F = Modal.Frame World Reach

singleton : O.Sample
singleton = O.sample (root ∷ []) soundOne
  where
    soundOne : (u : World) → u ∈ (root ∷ []) → Reach root u
    soundOne .root here = rootRoot
    soundOne u (there ())

singletonUniform : O.UniformOnSample singleton T.affirmation
singletonUniform .root here = refl
singletonUniform u (there ())

singletonNotComplete : O.Complete singleton → ⊥
singletonNotComplete complete with complete remote rootRemote
... | there ()

singletonCannotEstablishBox : F.Box (λ u → value u ≡ T.affirmation) root → ⊥
singletonCannotEstablishBox universal with universal remote rootRemote
... | ()

completeSample : O.Sample
completeSample = O.sample (root ∷ remote ∷ []) soundTwo
  where
    soundTwo : (u : World) → u ∈ (root ∷ remote ∷ []) → Reach root u
    soundTwo .root here = rootRoot
    soundTwo .remote (there here) = rootRemote
    soundTwo u (there (there ()))

completeSampleCovers : O.Complete completeSample
completeSampleCovers .root rootRoot = here
completeSampleCovers .remote rootRemote = there here

pairCloses : F.Diverse value root
pairCloses = O.pairClosesPositive completeSample root remote here (there here) (λ ())
