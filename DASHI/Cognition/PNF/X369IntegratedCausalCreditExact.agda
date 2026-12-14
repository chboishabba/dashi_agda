module DASHI.Cognition.PNF.X369IntegratedCausalCreditExact where

-- Original Leech-LILA: Anatolii Kornienko, DOI 10.5281/zenodo.18784424.
-- DASHI extension: exact common carrier / signed backward accounting.
-- Reuse the existing input-indexed future consumer, not a new temporal
-- semantics. Concrete native serialization and device interpretation
-- must separately inhabit the codec/transition hypotheses.

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (Dec; yes; no)
open import Data.Integer using (ℤ; _+_; _-_; +_)
open import Data.Integer.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:-_; con; _:=_)
import Data.Nat as N
import Data.Nat.Properties as NP
import DASHI.Cognition.PNF.X369InputIndexedFutureConsumerExact as Future
import DASHI.Core.ConsumerIndexedResidualRefinementExact as Residual

-- The backward acquisition relation is an exact additive counting
-- measure, indexed by immutable source group, causal state and target.
-- Pointwise associativity does not authorize repeated source groups.
Counts : Set → Set
Counts K = K → N.ℕ

merge : ∀ {K} → Counts K → Counts K → Counts K
merge a b k = a k N.+ b k

mergeAssociative : ∀ {K} (a b c : Counts K) k →
  merge (merge a b) c k ≡ merge a (merge b c) k
mergeAssociative a b c k = NP.+-assoc (a k) (b k) (c k)

mergeCommutative : ∀ {K} (a b : Counts K) k →
  merge a b k ≡ merge b a k
mergeCommutative a b k = NP.+-comm (a k) (b k)

-- Count merge is exact; selecting a learned relation is NOT assumed
-- to commute with merge, or to be an incremental optimizer.

signedChain : (a b c : ℤ) → (c - a) ≡ (b - a) + (c - b)
signedChain a b c =
  solve 3 (λ a b c → (c :- a) := ((b :- a) :+ (c :- b))) refl a b c

module Weld (O : Set) (same : (e s : O) → Dec (e ≡ s)) where
  weld : O → O → O → O
  weld s e f with same e s
  ... | yes _ = f
  ... | no _ = e

  eventPriority : (s e f : O) → (e ≡ s → ⊥) → weld s e f ≡ e
  eventPriority s e f diff with same e s
  ... | yes eq = ⊥-elim (diff eq)
  ... | no _ = refl

  idleFusion : (s f : O) → weld s s f ≡ f
  idleFusion s f with same s s
  ... | yes _ = refl
  ... | no diff = ⊥-elim (diff refl)

  -- Backward signed payment relative to the common suffix. Hit is
  -- an arbitrary integer-valued consumer; instantiate by 0/1 exact
  -- correctness. No probability or generalisation claim is needed.
  remaining : (O → ℤ) → O → O → O → ℤ
  remaining hit s e f with same e s
  ... | yes _ = hit f - hit s
  ... | no _ = + 0

  disjointPayment : (hit : O → ℤ) (s e f : O) →
    hit (weld s e f) - hit s ≡
      (hit e - hit s) + remaining hit s e f
  disjointPayment hit s e f with same e s
  ... | yes refl =
    solve 2 (λ a b → (b :- a) := ((a :- a) :+ (b :- a))) refl (hit s) (hit f)
  ... | no _ =
    solve 2 (λ a b → (b :- a) := ((b :- a) :+ con (+ 0))) refl (hit s) (hit e)

  -- A further confirmed child consumes an explicitly separate signed
  -- residual, not the parent gain a second time.
  recursivePayment : (hit : O → ℤ) (s e f child : O) →
    hit child - hit s ≡
      (hit (weld s e f) - hit s) + (hit child - hit (weld s e f))
  recursivePayment hit s e f child =
    signedChain (hit s) (hit (weld s e f)) (hit child)

-- A repeated consumer state implies equal future traces only when
-- the declared quotient pays both forward squares. Reuse the exact
-- existing theorem. Additional unread physical bits are not credit.
module CausalQuotient
  (Input State Output Code : Set)
  (step : Input → State → State)
  (observe : Input → State → Output)
  (encode : State → Code)
  (outputStable : (u : Input) (x y : State) →
    encode x ≡ encode y → observe u x ≡ observe u y)
  (transitionStable : (u : Input) (x y : State) →
    encode x ≡ encode y → encode (step u x) ≡ encode (step u y)) where

  everyFuture : (us : List Input) (x y : State) →
    encode x ≡ encode y →
    Future.trace step observe us x ≡ Future.trace step observe us y
  everyFuture = Future.inputIndexedTraceDescent step observe encode
    outputStable transitionStable

-- Open concrete bridge: admitted native root/child tables and event T
-- must inhabit the above output/transition hypotheses. Host and device
-- finite comparisons are tests, not proofs of unrestricted equivalence.
