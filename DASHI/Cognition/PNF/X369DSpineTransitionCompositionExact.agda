module DASHI.Cognition.PNF.X369DSpineTransitionCompositionExact where

-- Zhang, Chen, Sun, Gu, Qiao, Sun, Jiang, arXiv:2609.36173v2.
-- Source: frozen last-write conditional score table, section 4.3.
-- The following finite-map composition is a DASHI extension, not the
-- source paper's scan algorithm. Prior art: ordered function composition
-- and parallel prefix scan (Blelloch). Paper9 canonical ordered subtree
-- and fused-trace donor. Original Leech-LILA: Anatolii Kornienko.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Relation.Binary.PropositionalEquality using (cong)
import DASHI.Cognition.PNF.X369AdjacentDraftCommitExact as Verify

-- Candidate indices are represented in a common finite index carrier
-- with the same K at every site. The token decoding chart is site-local.
-- The map is obtained AFTER scoring and deterministic tie selection.
_▷_ : ∀ {A : Set} → (A → A) → (A → A) → A → A
(f ▷ g) x = g (f x)

assoc : ∀ {A : Set} (f g h : A → A) (x : A) →
  ((f ▷ g) ▷ h) x ≡ (f ▷ (g ▷ h)) x
assoc f g h x = refl

run : ∀ {A : Set} → List (A → A) → A → A
run [] x = x
run (f ∷ fs) x = run fs (f x)

collapsePair : ∀ {A : Set} (f g : A → A) (fs : List (A → A)) (x : A) →
  run (f ∷ g ∷ fs) x ≡ run ((f ▷ g) ∷ fs) x
collapsePair f g fs x = refl

_++_ : ∀ {A : Set} → List A → List A → List A
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

splitRun : ∀ {A : Set} (fs gs : List (A → A)) (x : A) →
  run (fs ++ gs) x ≡ run gs (run fs x)
splitRun [] gs x = refl
splitRun (f ∷ fs) gs x = splitRun fs gs (f x)

-- Endpoint-only tree contraction; every leaf is the original cache row
-- choice. No reordering, nonlinear target compression or score bound.
data Tree (A : Set) : Set where
  leaf : (A → A) → Tree A
  join : Tree A → Tree A → Tree A

flatten : ∀ {A : Set} → Tree A → List (A → A)
flatten (leaf f) = f ∷ []
flatten (join l r) = flatten l ++ flatten r

eval : ∀ {A : Set} → Tree A → A → A
eval (leaf f) x = f x
eval (join l r) x = eval r (eval l x)

open import Relation.Binary.PropositionalEquality using (sym; trans)

treeCorrect : ∀ {A : Set} (t : Tree A) (x : A) →
  eval t x ≡ run (flatten t) x
treeCorrect (leaf f) x = refl
treeCorrect (join l r) x =
  trans (treeCorrect r (eval l x))
    (trans (cong (run (flatten r)) (treeCorrect l x))
      (sym (splitRun (flatten l) (flatten r) x)))

-- A selected draft remains provisional; Verify.Commit.sound is the
-- existing independent target-prefix acceptance gate.


-- Live source streaming is a different use of ordered composition from
-- the finite frozen DSpine candidate table above. Retain the full
-- recurrent state, including any independent source/version indices.
-- The input may carry a weight revision; no frozen history premise.
import DASHI.Cognition.PNF.X369InputIndexedFutureConsumerExact as Future

module LiveStream {Input State Output : Set}
  (step : Input → State → State)
  (observe : Input → State → Output) where

  advance : List Input → State → State
  advance [] s = s
  advance (u ∷ us) s = advance us (step u s)

  advanceAppend : (xs ys : List Input) (s : State) →
    advance (xs ++ ys) s ≡ advance ys (advance xs s)
  advanceAppend [] ys s = refl
  advanceAppend (u ∷ us) ys s = advanceAppend us ys (step u s)

  traceAppend : (xs ys : List Input) (s : State) →
    Future.trace step observe (xs ++ ys) s ≡
    (Future.trace step observe xs s ++
     Future.trace step observe ys (advance xs s))
  traceAppend [] ys s = refl
  traceAppend (u ∷ us) ys s =
    cong (λ tail → observe u s ∷ tail) (traceAppend us ys (step u s))

  flattenChunks : List (List Input) → List Input
  flattenChunks [] = []
  flattenChunks (xs ∷ xss) = xs ++ flattenChunks xss

  runChunks : List (List Input) → State → State
  runChunks [] s = s
  runChunks (xs ∷ xss) s = runChunks xss (advance xs s)

  readChunks : List (List Input) → State → List Output
  readChunks [] s = []
  readChunks (xs ∷ xss) s =
    Future.trace step observe xs s ++ readChunks xss (advance xs s)

  chunkEndpoint : (xss : List (List Input)) (s : State) →
    runChunks xss s ≡ advance (flattenChunks xss) s
  chunkEndpoint [] s = refl
  chunkEndpoint (xs ∷ xss) s =
    trans (chunkEndpoint xss (advance xs s))
      (sym (advanceAppend xs (flattenChunks xss) s))

  chunkReadouts : (xss : List (List Input)) (s : State) →
    readChunks xss s ≡ Future.trace step observe (flattenChunks xss) s
  chunkReadouts [] s = refl
  chunkReadouts (xs ∷ xss) s =
    trans (cong (λ tail → Future.trace step observe xs s ++ tail)
      (chunkReadouts xss (advance xs s)))
      (sym (traceAppend xs (flattenChunks xss) s))

-- Guarded original route reweight: the expert successor is a function
-- of activation, complete history, and ordered selected route, NOT the
-- mixture weights. Only the route head changes. This is a source-specific
-- hypothesis, not an arbitrary nonlinear state compression claim.
module GuardedRoute {Input History Route : Set}
  (route₀ route₁ : Input → History → Route)
  (transport : Input → History → Route → History) where

  step₀ step₁ : Input → History → History
  step₀ u h = transport u h (route₀ u h)
  step₁ u h = transport u h (route₁ u h)

  module S₀ = LiveStream step₀ route₀
  module S₁ = LiveStream step₁ route₁

  stepSame : (u : Input) (h : History) →
    route₀ u h ≡ route₁ u h → step₀ u h ≡ step₁ u h
  stepSame u h e = cong (transport u h) e

  data SameTrace : List Input → History → Set where
    done : ∀ {h} → SameTrace [] h
    keep : ∀ {u us h} → route₀ u h ≡ route₁ u h →
      SameTrace us (step₀ u h) → SameTrace (u ∷ us) h

  guardedEndpoint : ∀ {us h} → SameTrace us h →
    S₁.advance us h ≡ S₀.advance us h
  guardedEndpoint done = refl
  guardedEndpoint (keep {u} {us} {h} e rest) =
    trans (cong (S₁.advance us) (sym (stepSame u h e)))
      (guardedEndpoint rest)

  guardedTrace : ∀ {us h} → SameTrace us h →
    Future.trace step₁ route₁ us h ≡ Future.trace step₀ route₀ us h
  guardedTrace done = refl
  guardedTrace (keep {u} {us} {h} e rest) =
    trans (cong (λ tail → route₁ u h ∷ tail)
      (cong (Future.trace step₁ route₁ us) (sym (stepSame u h e))))
      (Future.cong₂ _∷_ (sym e) (guardedTrace rest))

  -- The observation may use the revised mixture weights. Evaluate it
  -- against the retained original incoming histories, not the original
  -- output; route equality alone does not imply output equality.
  reweightedTrace : ∀ {Output : Set}
    (observe₁ : Input → History → Output) {us h} →
    SameTrace us h →
    Future.trace step₁ observe₁ us h ≡ Future.trace step₀ observe₁ us h
  reweightedTrace observe₁ done = refl
  reweightedTrace observe₁ (keep {u} {us} {h} e rest) =
    cong (λ tail → observe₁ u h ∷ tail)
      (trans (cong (Future.trace step₁ observe₁ us) (sym (stepSame u h e)))
        (reweightedTrace observe₁ rest))

-- These are source-written ideal-state proofs. Native graph capture,
-- changed GEMM layouts, exact floating guards and output ownership remain
-- separate executed acceptance. Composition does not imply a compact
-- representation of arbitrary live nonlinear transition functions.


-- Resident layer revision: retain a complete actual boundary, not a
-- hash, projection or a frozen history approximation. An independently
-- admitted boundary equality discharges the whole affected suffix.
module RevisionCut {A : Set} where
  reopen : (prefix suffix : List (A → A)) (x h : A) →
    run prefix x ≡ h →
    run (prefix ++ suffix) x ≡ run suffix h
  reopen prefix suffix x h e =
    trans (splitRun prefix suffix x) (cong (run suffix) e)

  reopenChanged : (prefix oldSuffix newSuffix : List (A → A)) (x h : A) →
    run prefix x ≡ h →
    run (prefix ++ oldSuffix) x ≡ run oldSuffix h →
    run (prefix ++ newSuffix) x ≡ run newSuffix h
  reopenChanged prefix oldSuffix newSuffix x h e _ =
    reopen prefix newSuffix x h e

  commonBoundary : (prefix₀ prefix₁ suffix : List (A → A)) (x₀ x₁ : A) →
    run prefix₀ x₀ ≡ run prefix₁ x₁ →
    run (prefix₀ ++ suffix) x₀ ≡ run (prefix₁ ++ suffix) x₁
  commonBoundary prefix₀ prefix₁ suffix x₀ x₁ e =
    trans (splitRun prefix₀ suffix x₀)
      (trans (cong (run suffix) e) (sym (splitRun prefix₁ suffix x₁)))

-- This theorem is the literal reusable layer-boundary consumer of
-- splitRun. Native alias/parameter revision identity, input identity,
-- surviving storage and source operation order are the actual producers
-- of its premise; observed floating arithmetic is admitted separately.


-- Consumer cut from #1559 ConsumerExecutionPlanExact and
-- ModularHyperfabricCertifiedConsumerCutExact: the terminal is an
-- independently witnessed improvement, not reconstruction of a Hessian
-- or a global best candidate. A refused/unvisited candidate is unknown.
module VerifiedProposalCut {A : Set} (Accept : A → Set) where
  open import Agda.Builtin.Maybe using (Maybe; just; nothing)
  open import Agda.Builtin.Nat using (Nat; zero; suc)
  open import Data.Nat.Base using (_≤_; z≤n; s≤s)

  data Outcome : Set where
    unresolved : Outcome
    found : (a : A) → Accept a → Outcome

  module Search (check : (a : A) → Maybe (Accept a)) where
    seek : List A → Outcome
    seek [] = unresolved
    seek (a ∷ as) with check a
    ... | just witness = found a witness
    ... | nothing = seek as

    visited : List A → Nat
    visited [] = zero
    visited (a ∷ as) with check a
    ... | just witness = suc zero
    ... | nothing = suc (visited as)

    size : List A → Nat
    size [] = zero
    size (_ ∷ as) = suc (size as)

    bounded : (as : List A) → visited as ≤ size as
    bounded [] = z≤n
    bounded (a ∷ as) with check a
    ... | just witness = s≤s z≤n
    ... | nothing = s≤s (bounded as)

    -- Exact stopping law: extending the candidate list after a witnessed
    -- success cannot alter this first-success consumer. Not a theorem
    -- that the omitted candidates are worse, or about physical costs.
    firstSuccessStable : (as bs : List A) (a : A) (w : Accept a) →
      seek as ≡ found a w → seek (as ++ bs) ≡ found a w
    firstSuccessStable [] bs a w ()
    firstSuccessStable (x ∷ xs) bs a w eq with check x
    ... | just witness = eq
    ... | nothing = firstSuccessStable xs bs a w eq

-- Native implementation separately pays source objective/route/sign
-- witnesses, deterministic two-candidate cap, source byte ownership and
-- rollback. This proof neither produces those witnesses nor solves the
-- global nonlinear optimization problem.
