module DASHI.Cognition.PNF.X369IntegratedCausalCreditExact where

-- Original Leech-LILA: Anatolii Kornienko, DOI 10.5281/zenodo.18784424.
-- DASHI extension: exact common carrier / signed backward accounting.
-- Reuse the existing input-indexed future consumer, not a new temporal
-- semantics. Concrete native serialization and device interpretation
-- must separately inhabit the codec/transition hypotheses.

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Data.Product using (_×_; _,_)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (Dec; yes; no)
open import Data.Integer using (ℤ; _+_; _-_; +_)
open import Data.Integer.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:-_; con; _:=_)
import Data.Nat as N
import Data.Nat.Properties as NP
import DASHI.Cognition.PNF.X369InputIndexedFutureConsumerExact as Future
import DASHI.Core.ConsumerIndexedResidualRefinementExact as Residual
import DASHI.Core.ObserverRefinementLatticeExact as Observer
import DASHI.Core.ObserverFactorizedRefinementExact as Factorized
import DASHI.Core.SectionedProjectionProvenanceBridgeExact as Sectioned
import DASHI.Core.PredicatePullbackLatticeExact as Pred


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

-- Weighted source observations: exact equality to explicit
-- multiplicity expansion for every natural-valued consumer.
-- Instantiate separately with each of gain/loss/disagreement and
-- each source/group/feature/target indicator. This is not an
-- assertion that fitting or selection itself is additive.
module WeightedObservation (K : Set) (read : K → N.ℕ) where
  total : List K → N.ℕ
  total [] = N.zero
  total (k ∷ ks) = read k N.+ total ks

  prependCopies : K → N.ℕ → List K → List K
  prependCopies k N.zero tail = tail
  prependCopies k (N.suc n) tail = k ∷ prependCopies k n tail

  prependCopiesTotal : (k : K) (n : N.ℕ) (tail : List K) →
    total (prependCopies k n tail) ≡
      (n N.* read k) N.+ total tail
  prependCopiesTotal k N.zero tail = refl
  prependCopiesTotal k (N.suc n) tail
    rewrite prependCopiesTotal k n tail |
      NP.+-assoc (read k) (n N.* read k) (total tail) = refl

  expand : List (K × N.ℕ) → List K
  expand [] = []
  expand ((k , n) ∷ rest) = prependCopies k n (expand rest)

  weighted : List (K × N.ℕ) → N.ℕ
  weighted [] = N.zero
  weighted ((k , n) ∷ rest) = (n N.* read k) N.+ weighted rest

  weightedEqualsExpansion : (xs : List (K × N.ℕ)) →
    total (expand xs) ≡ weighted xs
  weightedEqualsExpansion [] = refl
  weightedEqualsExpansion ((k , n) ∷ rest)
    rewrite prependCopiesTotal k n (expand rest) |
      weightedEqualsExpansion rest = refl

-- The physical GPU reduction must separately supply exact finite
-- integer extents and readbacks. The above equality pays only the
-- mathematical multiplicity substitution, including arbitrary
-- per-group indicator functions. No floating gate equality follows.


-- Exact local update of the original additive evidence carrier.
-- Zero new mass at an untouched cell leaves its count unchanged.
-- No assumption that nonlinear feature selection commutes with merge.
untouchedCount : ∀ {K} (old delta : Counts K) (k : K) →
  delta k ≡ N.zero → merge old delta k ≡ old k
untouchedCount old delta k eq rewrite eq = NP.+-identityʳ (old k)

replacementAudit : (unchanged old new : ℤ) →
  (((unchanged + old) - old) + new) ≡ (unchanged + new)
replacementAudit unchanged old new =
  solve 3 (λ u o n → (((u :+ o) :- o) :+ n) := (u :+ n))
    refl unchanged old new

-- Exact original recurrent consumer weld. Instantiate teacherStep
-- with the actual biased GELU/HistoryOrbitMoE transition and encode
-- with the actual proposed categorical quotient. Both squares must be
-- proved on the admitted source carrier, including orientation,
-- inactive history and original output. A finite numerical agreement
-- or the scalar parity identity alone cannot supply these premises.
module OriginalConsumerWeld
  (Input Teacher Code Output : Set)
  (teacherStep : Input → Teacher → Teacher)
  (studentStep : Input → Code → Code)
  (teacherObserve : Input → Teacher → Output)
  (studentObserve : Input → Code → Output)
  (encode : Teacher → Code)
  (outputWeld : (u : Input) (x : Teacher) →
    teacherObserve u x ≡ studentObserve u (encode x))
  (stepWeld : (u : Input) (x : Teacher) →
    encode (teacherStep u x) ≡ studentStep u (encode x)) where

  transEq : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
  transEq refl q = q

  traceWeld : (us : List Input) (x : Teacher) →
    Future.trace teacherStep teacherObserve us x ≡
    Future.trace studentStep studentObserve us (encode x)
  traceWeld [] x = refl
  traceWeld (u ∷ us) x =
    Future.cong₂ _∷_ (outputWeld u x)
      (transEq (traceWeld us (teacherStep u x))
        (Future.cong (Future.trace studentStep studentObserve us)
          (stepWeld u x)))


-- Physical paging changes the representation of a request, not its
-- original ordered score consumer. The Rust span-remapping proof
-- obligation is precisely that each local request has the same read
-- as its original request. This lemma then composes every page.
module OrderedDiscoveryPages (Request Score : Set)
  (read : Request → Score) where

  append : ∀ {A : Set} → List A → List A → List A
  append [] ys = ys
  append (x ∷ xs) ys = x ∷ append xs ys

  readAll : List Request → List Score
  readAll [] = []
  readAll (x ∷ xs) = read x ∷ readAll xs

  flatten : ∀ {A : Set} → List (List A) → List A
  flatten [] = []
  flatten (xs ∷ xss) = append xs (flatten xss)

  readPages : List (List Request) → List Score
  readPages [] = []
  readPages (xs ∷ xss) = append (readAll xs) (readPages xss)

  readAppend : (xs ys : List Request) →
    readAll (append xs ys) ≡ append (readAll xs) (readAll ys)
  readAppend [] ys = refl
  readAppend (x ∷ xs) ys rewrite readAppend xs ys = refl

  orderedReplay : (pages : List (List Request)) →
    readAll (flatten pages) ≡ readPages pages
  orderedReplay [] = refl
  orderedReplay (xs ∷ xss)
    rewrite readAppend xs (flatten xss) | orderedReplay xss = refl

-- BIDI negative certificate for the original recurrent GELU carrier.
-- A pair of original reachable states with one categorical address
-- but distinct original observations OR encoded successors rules out
-- the corresponding exact weld. This must use actual original model
-- states and an explicitly declared encoder/consumer, not a synthetic
-- result from a different chart or an approximate scalar GELU parity.
module OriginalWeldRefusal
  (Input Teacher Code Output : Set)
  (encode : Teacher → Code)
  (teacherStep : Input → Teacher → Teacher)
  (teacherObserve : Input → Teacher → Output) where

  eqTrans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
  eqTrans refl q = q

  eqSym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
  eqSym refl = refl

  outputCollisionRefuses :
    (studentObserve : Input → Code → Output) →
    (u : Input) (x y : Teacher) →
    encode x ≡ encode y →
    (teacherObserve u x ≡ teacherObserve u y → ⊥) →
    ((v : Input) (z : Teacher) →
      teacherObserve v z ≡ studentObserve v (encode z)) → ⊥
  outputCollisionRefuses studentObserve u x y same distinct weld =
    distinct (eqTrans (weld u x)
      (eqTrans (Future.cong (studentObserve u) same) (eqSym (weld u y))))

  transitionCollisionRefuses :
    (studentStep : Input → Code → Code) →
    (u : Input) (x y : Teacher) →
    encode x ≡ encode y →
    (encode (teacherStep u x) ≡ encode (teacherStep u y) → ⊥) →
    ((v : Input) (z : Teacher) →
      encode (teacherStep v z) ≡ studentStep v (encode z)) → ⊥
  transitionCollisionRefuses studentStep u x y same distinct weld =
    distinct (eqTrans (weld u x)
      (eqTrans (Future.cong (studentStep u) same) (eqSym (weld u y))))


-- Future targets are labels on an already computed causal state, not
-- inputs to that state. The native future credit owner uses a signed
-- history readout and a later source-frame coordinate. This abstraction
-- proves the prefix obstruction independently of the particular readout.
module FutureTargetBoundary
  (Input State Target : Set)
  (step : Input → State → State)
  (read : State → Target) where

  runPrefix : List Input → State → State
  runPrefix [] s = s
  runPrefix (u ∷ us) s = runPrefix us (step u s)

  predictPrefix : List Input → State → Target
  predictPrefix us s = read (runPrefix us s)

  prefixPrediction : (us vs : List Input) (s t : State) →
    us ≡ vs → s ≡ t → predictPrefix us s ≡ predictPrefix vs t
  prefixPrediction us .us s .s refl refl = refl

  eqSym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
  eqSym refl = refl

  eqTrans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
  eqTrans refl q = q

  -- No deterministic coefficient member can pay both different hard
  -- labels of one causal prefix, even with a larger hidden carrier.
  differentHardTargetsRefuse :
    (us vs : List Input) (s t : State) (a b : Target) →
    us ≡ vs → s ≡ t → (a ≡ b → ⊥) →
    predictPrefix us s ≡ a → predictPrefix vs t ≡ b → ⊥
  differentHardTargetsRefuse us vs s t a b samePrefix sameState distinct ha hb =
    distinct (eqTrans (eqSym ha)
      (eqTrans (prefixPrediction us vs s t samePrefix sameState) hb))

-- The original two-window weighted fixture reverses the first
-- window's minimum. Retaining only winners is not persistent credit.
futureWeightedWinnerReversal :
  (N.suc (N.suc N.zero) N.+ N.zero) N.≤
  (N.zero N.+ N.suc (N.suc (N.suc (N.suc (N.suc N.zero)))))
futureWeightedWinnerReversal = N.s≤s (N.s≤s N.z≤n)


-- Actual joint token/history quotient interface for native reset-two credit.
-- Use the original geometric pair and predicate owners, not a new
-- derivative, section or factorization definition. The concrete F3
-- chart and its original coefficient preimage are mirrored in Lean.
module FutureCreditFibre
  (Coefficient TokenChart HistoryChart : Set)
  (token : Coefficient → TokenChart)
  (history : Coefficient → HistoryChart) where

  joint : Coefficient → TokenChart × HistoryChart
  joint = Observer.pairObserver token history

  tokenSquare : Factorized.FactorizedRefinement token joint
  tokenSquare = Factorized.pairObserverFactorsToLeft token history

  historySquare : Factorized.FactorizedRefinement history joint
  historySquare = Factorized.pairObserverFactorsToRight token history

  -- Actual original coefficient loss is obtained by pulling back the
  -- complete joint consumer; a coarse representative alone cannot
  -- supply the lost history coefficient.
  originalLoss : (TokenChart × HistoryChart → N.ℕ) → Coefficient → N.ℕ
  originalLoss = Sectioned.pullbackObservable joint

  lossAdditive : (left right : TokenChart × HistoryChart → N.ℕ)
    (c : Coefficient) →
    originalLoss (λ q → left q N.+ right q) c ≡
      originalLoss left c N.+ originalLoss right c
  lossAdditive left right c = refl

  pullJointRequirements : (p q : Pred.Predicate (TokenChart × HistoryChart))
    (c : Coefficient) →
    Pred.pullbackPredicate joint (Pred._⊓p_ p q) c ≡
      Pred._⊓p_ (Pred.pullbackPredicate joint p)
        (Pred.pullbackPredicate joint q) c
  pullJointRequirements = Pred.pullbackPreservesMeet joint

  strictFromOriginalWitness : (x y : Coefficient) →
    token x ≡ token y → (history x ≡ history y → ⊥) →
    Observer.StrictRefinement token joint
  strictFromOriginalWitness = Observer.strictPairRefinement token history
