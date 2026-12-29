module DASHI.Biology.EmbodiedProofSideStreamExact where

open import DASHI.Core.Prelude using (Σ; _,_; _×_; proj₁; proj₂; _≡_; refl; sym; trans; cong; ⊥)
import DASHI.Core.ConsumerFamilyRefinementKernelExact as Family
import DASHI.Core.IntersectionalNonFactorability as NF
import DASHI.WorldModel.ActionRolloutPullbackCore as Rollout
import DASHI.WorldModel.PredicateNormalWorldModelCore as PNF
import DASHI.Biology.SpectralMemoryAttributionExact as Attr

-- Johl Brown: reciprocal embodied co-learning and proof sidestream proposal.
-- DASHI: composition with existing consumer refinement and rollback owners.
-- Standard universal quantification over compatible worlds, not a claim
-- that the real world is exhausted by a finite simulator.

record SituatedAction (W O A : Set) : Set₁ where
  field
    observe : W → O
    safe : W → A → Set
    permitted : O → A → Set

record CheckedAction {W O A : Set} (m : SituatedAction W O A)
    (o : O) (a : A) : Set where
  field
    witness : Σ W (λ w → SituatedAction.observe m w ≡ o)
    permission : SituatedAction.permitted m o a
    robust : (w : W) → SituatedAction.observe m w ≡ o →
      SituatedAction.safe m w a

executeSound : {W O A : Set} {m : SituatedAction W O A} {o : O} {a : A} →
  CheckedAction m o a → (w : W) → SituatedAction.observe m w ≡ o →
  SituatedAction.safe m w a
executeSound c = CheckedAction.robust c

counterexampleBlocks : {W O A : Set} {m : SituatedAction W O A} {o : O} {a : A} →
  (w : W) → SituatedAction.observe m w ≡ o →
  (SituatedAction.safe m w a → ⊥) → CheckedAction m o a → ⊥
counterexampleBlocks w eq bad c = bad (executeSound c w eq)

-- Refining observation by another sensor retains previous observations.
refineObservation : {W O R : Set} → (W → O) → (W → R) → W → O × R
refineObservation o r w = o w , r w

refinementRetainsCoarse : {W O R : Set} (o : W → O) (r : W → R) →
  NF.FactorsThrough (refineObservation o r) o
refinementRetainsCoarse o r = NF.factorsThrough proj₁ (λ _ → refl)

refinementRetainsResidual : {W O R : Set} (o : W → O) (r : W → R) →
  NF.FactorsThrough (refineObservation o r) r
refinementRetainsResidual o r = NF.factorsThrough proj₂ (λ _ → refl)

-- Robust safety survives observation refinement, with nonempty witness
-- and independently supplied permission on the new observation.
refinedSafety : {W O A R : Set} {m : SituatedAction W O A} {o : O} {a : A} →
  CheckedAction m o a → (r : W → R) → (v : R) → (w : W) →
  refineObservation (SituatedAction.observe m) r w ≡ (o , v) →
  SituatedAction.safe m w a
refinedSafety c r v w eq = executeSound c w (cong proj₁ eq)

-- No citation, inference or model confidence can construct the permission
-- or robust proof automatically; source and proof promotion remain distinct.
retainProvenance : {X Y : Set} (f : X → Y) (x : Attr.AttributedFibre X) →
  Attr.provenance (Attr.rechart f x) ≡ Attr.provenance x
retainProvenance = Attr.rechartKeepsProvenance
