module DASHI.Cognition.PNF.X369RetainedChartFutureSeparationExact where

-- Same-object retained-chart weld. Reuses the existing input-indexed
-- future-consumer proof; observed finite paths are negative witnesses,
-- not an assertion that a partial native graph is closed.
-- Original Leech-LILA: Anatolii Kornienko. DASHI extension.
-- Source-written, kernel acceptance deferred.

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
import DASHI.Algebra.Trit as T
open import Data.Empty using (⊥)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
import DASHI.Cognition.PNF.X369InputIndexedFutureConsumerExact as Future

module RetainedChart
  (H U O Q R : Set)
  (step : U → H → H)
  (observe : U → H → O)
  (coarse : H → Q)
  (residual : H → R) where

  repaired : H → Q × R
  repaired h = coarse h , residual h

  advance : List U → H → H
  advance [] h = h
  advance (u ∷ us) h = advance us (step u h)

  module Stable
    (outputStable : (u : U) (x y : H) →
      repaired x ≡ repaired y → observe u x ≡ observe u y)
    (transitionStable : (u : U) (x y : H) →
      repaired x ≡ repaired y →
      repaired (step u x) ≡ repaired (step u y)) where

    futureOutputStable :
      (us : List U) (x y : H) → repaired x ≡ repaired y →
      Future.trace step observe us x ≡ Future.trace step observe us y
    futureOutputStable =
      Future.inputIndexedTraceDescent step observe repaired
        outputStable transitionStable

    futureRepairedStable :
      (us : List U) (x y : H) → repaired x ≡ repaired y →
      repaired (advance us x) ≡ repaired (advance us y)
    futureRepairedStable [] x y same = same
    futureRepairedStable (u ∷ us) x y same =
      futureRepairedStable us (step u x) (step u y)
        (transitionStable u x y same)

    futureCoarseStable :
      (us : List U) (x y : H) → repaired x ≡ repaired y →
      coarse (advance us x) ≡ coarse (advance us y)
    futureCoarseStable us x y same =
      Future.cong proj₁ (futureRepairedStable us x y same)

    -- Each common chronological word ending in a different retained
    -- chart is a necessary residual separation, independently of logits.
    retainedChartWitnessForcesResidual :
      (us : List U) (x y : H) →
      coarse x ≡ coarse y →
      (coarse (advance us x) ≡ coarse (advance us y) → ⊥) →
      residual x ≡ residual y → ⊥
    retainedChartWitnessForcesResidual us x y sameCoarse separated sameResidual =
      separated (futureCoarseStable us x y
        (Future.cong₂ _,_ sameCoarse sameResidual))

    -- Likewise an actual future consumer trace difference.
    consumerWitnessForcesResidual :
      (us : List U) (x y : H) →
      coarse x ≡ coarse y →
      (Future.trace step observe us x ≡
       Future.trace step observe us y → ⊥) →
      residual x ≡ residual y → ⊥
    consumerWitnessForcesResidual us x y sameCoarse separated sameResidual =
      separated (futureOutputStable us x y
        (Future.cong₂ _,_ sameCoarse sameResidual))

  -- The unconditional fallback is the full original state. This is a
  -- constructive upper bound, not a claim of compression.
  fullLift : H → Q × H
  fullLift h = coarse h , h

  fullReopen : Q × H → H
  fullReopen = proj₂

  fullBidi : (h : H) → fullReopen (fullLift h) ≡ h
  fullBidi h = refl

  fullOutputStable :
    (u : U) (x y : H) → fullLift x ≡ fullLift y →
    observe u x ≡ observe u y
  fullOutputStable u x y same =
    Future.cong (observe u) (Future.cong fullReopen same)

  fullTransitionStable :
    (u : U) (x y : H) → fullLift x ≡ fullLift y →
    fullLift (step u x) ≡ fullLift (step u y)
  fullTransitionStable u x y same =
    Future.cong (λ h → fullLift (step u h)) (Future.cong fullReopen same)

  fullFutureStable :
    (us : List U) (x y : H) → fullLift x ≡ fullLift y →
    Future.trace step observe us x ≡ Future.trace step observe us y
  fullFutureStable = Future.inputIndexedTraceDescent
    step observe fullLift fullOutputStable fullTransitionStable


-- Donor PR1560 HyperfabricNetworkDecidabilityExact and
-- HyperfabricFiniteNetworkCertificateExact: reach a target or certify
-- a closed region, otherwise retain the unresolved evidence.
-- Here the controlled network is the ORDERED pair of original states;
-- target = distinct consumer trace or distinct retained successor chart.
-- All input words are over the explicitly supplied type U, not all
-- possible neural activations unless that is the declared U.
module PairedDecision
  (H U O Q : Set)
  (step : U → H → H)
  (observe : U → H → O)
  (chart : H → Q) where

  Pair : Set
  Pair = H × H

  next : U → Pair → Pair
  next u (x , y) = step u x , step u y

  advance : List U → Pair → Pair
  advance [] p = p
  advance (u ∷ us) p = advance us (next u p)

  SameChart : Pair → Set
  SameChart (x , y) = chart x ≡ chart y

  SameOutput : U → Pair → Set
  SameOutput u (x , y) = observe u x ≡ observe u y

  SameTrace : List U → Pair → Set
  SameTrace us (x , y) =
    Future.trace step observe us x ≡ Future.trace step observe us y

  record SafeWord (us : List U) (p : Pair) : Set where
    field
      traceEqual : SameTrace us p
      endChartEqual : SameChart (advance us p)

  data Separates (p : Pair) : Set where
    output : (us : List U) → (SameTrace us p → ⊥) → Separates p
    successorChart : (us : List U) →
      (SameChart (advance us p) → ⊥) → Separates p

  -- Relation may be a finite list, a symbolic invariant, or a
  -- consumer-sufficient quotient relation. No finite-state premise.
  record ClosedPairRegion (seed : Pair) : Set₁ where
    field
      region : Pair → Set
      initial : region seed
      closed : (u : U) (p : Pair) → region p → region (next u p)
      charts : (p : Pair) → region p → SameChart p
      outputs : (u : U) (p : Pair) → region p → SameOutput u p

  module Region {seed : Pair} (c : ClosedPairRegion seed) where
    open ClosedPairRegion c

    safeFrom : (us : List U) (p : Pair) → region p → SafeWord us p
    safeFrom [] (x , y) inside = record
      { traceEqual = refl ; endChartEqual = charts (x , y) inside }
    safeFrom (u ∷ us) (x , y) inside =
      let later = safeFrom us (next u (x , y)) (closed u (x , y) inside)
      in record
        { traceEqual = Future.cong₂ _∷_ (outputs u (x , y) inside)
            (SafeWord.traceEqual later)
        ; endChartEqual = SafeWord.endChartEqual later }

    allWordsSafe : (us : List U) → SafeWord us seed
    allWordsSafe us = safeFrom us seed initial

    excludesSeparation : Separates seed → ⊥
    excludesSeparation (output us differs) =
      differs (SafeWord.traceEqual (allWordsSafe us))
    excludesSeparation (successorChart us differs) =
      differs (SafeWord.endChartEqual (allWordsSafe us))

  -- A finite list of actually checked words is NOT all words through a
  -- horizon. Retain the exact list and its proofs; do not infer closure.
  data Checked (p : Pair) : List (List U) → Set where
    none : Checked p []
    more : ∀ {us rest} → SafeWord us p → Checked p rest →
      Checked p (us ∷ rest)

  data Decision (p : Pair) : Set₁ where
    separated : Separates p → Decision p
    excluded : ClosedPairRegion p → Decision p
    unresolved : (words : List (List U)) → Checked p words → Decision p

  readTrit : ∀ {p} → Decision p → T.Trit
  readTrit (separated _) = T.pos
  readTrit (excluded _) = T.neg
  readTrit (unresolved _ _) = T.zer

  -- Exact equal chart at every member of a relation does not require
  -- equal histories; the original residual remains independent.
  -- An already-owned stable consumer code supplies the relation.
  fromStableCode : {K : Set} (code : H → K) →
    ((x y : H) → code x ≡ code y → chart x ≡ chart y) →
    ((u : U) (x y : H) → code x ≡ code y →
      observe u x ≡ observe u y) →
    ((u : U) (x y : H) → code x ≡ code y →
      code (step u x) ≡ code (step u y)) →
    (x y : H) → code x ≡ code y → ClosedPairRegion (x , y)
  fromStableCode code chartStable outputStable stepStable x y same = record
    { region = λ { (a , b) → code a ≡ code b }
    ; initial = same
    ; closed = λ { u (a , b) eq → stepStable u a b eq }
    ; charts = λ { (a , b) eq → chartStable a b eq }
    ; outputs = λ { u (a , b) eq → outputStable u a b eq } }

-- The certificate is scoped to the seed pair and input carrier.
-- A global quotient additionally needs coverage of EVERY code fibre.
-- A finite native replay is a source receipt, not a kernel inhabitant
-- of the arbitrary learned floating-point transition model.
