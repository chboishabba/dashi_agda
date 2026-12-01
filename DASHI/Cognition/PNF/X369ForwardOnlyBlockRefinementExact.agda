module DASHI.Cognition.PNF.X369ForwardOnlyBlockRefinementExact where

-- Original Leech-LILA: Anatolii Kornienko.
-- Dust: Dahal, Mandal, Gülbahar, Vegesna. DASHI geometric extension.
-- Source-written algebra and consumer contracts, not kernel receipt.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Data.Integer using (ℤ; _+_; _-_; _*_; +_)
open import Data.Integer.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:-_; _:*_; con; _:=_)
open import Relation.Binary.PropositionalEquality using (cong)
import DASHI.Core.ConsumerDescentMinimalObserverExact as D
-- Related independent owners (not proof dependencies of these bodies):
-- DASHI.Core.ConsumerFibreRepairExact
-- DASHI.Reasoning.DustFinitePopulationCovarianceExact
-- DASHI.Reasoning.FederatedStreamingBlockRefinementFiniteExact

-- For a fixed suffix (including its parameter revision, complete input
-- field, attention mask and fresh history contract), the prefix is a
-- sufficient observer. Arbitrary changed prefix/omitted state is NOT.
prefixSufficient : ∀ {Input Boundary Output : Set}
  (prefix : Input → Boundary) (suffix : Boundary → Output) →
  D.ConsumerSufficient prefix (λ x → suffix (prefix x))
prefixSufficient prefix suffix x y same = cong suffix same

-- All three real C3 coordinates must survive, including DC.
-- Unnormalised axes (1,1,1), (2,-1,-1), (0,1,-1).
dc : ℤ → ℤ → ℤ → ℤ
dc a b c = a + b + c
real : ℤ → ℤ → ℤ → ℤ
real a b c = (+ 2) * a - b - c
imag : ℤ → ℤ → ℤ → ℤ
imag a b c = b - c

reopenA : ∀ a b c →
  (+ 2) * dc a b c + (+ 2) * real a b c ≡ (+ 6) * a
reopenA a b c = solve 3 (λ a b c →
  (con (+ 2) :* ((a :+ b) :+ c) :+ con (+ 2) :* (((con (+ 2) :* a) :- b) :- c))
  := (con (+ 6) :* a)) refl a b c

reopenB : ∀ a b c →
  (+ 2) * dc a b c - real a b c + (+ 3) * imag a b c ≡ (+ 6) * b
reopenB a b c = solve 3 (λ a b c →
  (((con (+ 2) :* ((a :+ b) :+ c)) :- (((con (+ 2) :* a) :- b) :- c))
    :+ (con (+ 3) :* (b :- c))) := (con (+ 6) :* b)) refl a b c

reopenC : ∀ a b c →
  (+ 2) * dc a b c - real a b c - (+ 3) * imag a b c ≡ (+ 6) * c
reopenC a b c = solve 3 (λ a b c →
  (((con (+ 2) :* ((a :+ b) :+ c)) :- (((con (+ 2) :* a) :- b) :- c))
    :- (con (+ 3) :* (b :- c))) := (con (+ 6) :* c)) refl a b c

-- Forward readout credit is bilinear in observed probability residual
-- and hidden coordinates. This is the contraction law, not a proof of
-- analytic softmax differentiation or of a full hidden gradient.
outerAdd : ∀ r s x →
  (r + s) * x ≡ r * x + s * x
outerAdd r s x = solve 3 (λ r s x →
  ((r :+ s) :* x) := ((r :* x) :+ (s :* x))) refl r s x

-- A finite absorbing-mask refinement can always consume a remaining
-- site. Prove the count for this constructive first-site schedule.
-- Confidence ranking/parallel ownership and actual token quality are
-- separate; no claim of convergence of arbitrary re-masking dynamics.
count : List Bool → Nat
count [] = zero
count (true ∷ xs) = suc (count xs)
count (false ∷ xs) = count xs

clearOne : List Bool → List Bool
clearOne [] = []
clearOne (true ∷ xs) = false ∷ xs
clearOne (false ∷ xs) = false ∷ clearOne xs

oneLess : ∀ xs n → count xs ≡ suc n → count (clearOne xs) ≡ n
oneLess [] n ()
oneLess (true ∷ xs) .(count xs) refl = refl
oneLess (false ∷ xs) n eq = oneLess xs n eq

clearN : Nat → List Bool → List Bool
clearN zero xs = xs
clearN (suc n) xs = clearN n (clearOne xs)

terminates : ∀ n xs → count xs ≡ n → count (clearN n xs) ≡ zero
terminates zero xs eq = eq
terminates (suc n) xs eq = terminates n (clearOne xs) (oneLess xs n eq)

-- Stream admission and Dust covariance remain independent obligations;
-- finite mask termination is NOT a WAN/revision/learned-quality proof.


-- A revision-indexed candidate consumer can reuse the same committed
-- prefix observer for arbitrary refinement rounds. The source weld
-- must show that the prefix cannot see the candidate suffix and its
-- history is immutable. This theorem does not manufacture that weld.
candidatePrefixTransport : ∀ {Input Boundary Candidate Output : Set}
  (prefix : Input → Boundary) (run : Boundary → Candidate → Output) →
  ∀ x y → prefix x ≡ prefix y → ∀ c →
  run (prefix x) c ≡ run (prefix y) c
candidatePrefixTransport prefix run x y same c =
  cong (λ boundary → run boundary c) same

-- Rank-one affine coordinate change: the two axes are sufficient for
-- the difference in a single contraction; all untouched residual terms
-- are retained. This is distributivity, not a general nonlinear JVP.
affinePerturbation : ∀ w u alpha x →
  (w + alpha * u) * x - w * x ≡ alpha * (u * x)
affinePerturbation w u alpha x =
  solve 4 (λ w u alpha x →
    ((((w :+ (alpha :* u)) :* x) :- (w :* x))
      := (alpha :* (u :* x)))) refl w u alpha x

-- Exact operation-count identities on integer counts (nonnegative
-- interpretation separately guarded by prefix/suffix lengths).
fourProbeSaving : ∀ p s →
  (+ 4) * (p + s) - (p + (+ 4) * s) ≡ (+ 3) * p
fourProbeSaving p s =
  solve 2 (λ p s →
    (((con (+ 4) :* (p :+ s)) :- (p :+ (con (+ 4) :* s)))
      := (con (+ 3) :* p))) refl p s

roundPrefixSaving : ∀ r p b →
  r * (p + b) - (p + r * b) ≡ (r - (+ 1)) * p
roundPrefixSaving r p b =
  solve 3 (λ r p b →
    (((r :* (p :+ b)) :- (p :+ (r :* b)))
      := ((r :- con (+ 1)) :* p))) refl r p b

-- Final affine CE credit has local LayerNorm differential, then
-- outerAdd on each observed coordinate. Analytic differentiation,
-- epsilon/positive scale, rounding and source replay remain explicit
-- external conditions; no hidden gradient or native speed claim.


-- For the native top-2 route cell, the scalar contracted softmax
-- credit has one relative feature direction. Here a,b are selected
-- output credits; x,y are selected feature coordinates; w and 1-w
-- are the selected weights. This is exact integer polynomial algebra,
-- hence a denominator-free identity, not an analytic softmax theorem.
topTwoRelativeCredit : ∀ w a b x y →
  w * (a - (w * a + ((+ 1) - w) * b)) * x +
  ((+ 1) - w) * (b - (w * a + ((+ 1) - w) * b)) * y
  ≡ w * ((+ 1) - w) * (a - b) * (x - y)
topTwoRelativeCredit w a b x y =
  solve 5 (λ w a b x y →
    (((w :* (a :- ((w :* a) :+ ((con (+ 1) :- w) :* b)))) :* x) :+ (((con (+ 1) :- w) :* (b :- ((w :* a) :+ ((con (+ 1) :- w) :* b)))) :* y))
    := (((w :* (con (+ 1) :- w)) :* (a :- b)) :* (x :- y)))
    refl w a b x y

-- When route IDs agree, the actual selected executor's history
-- transition has no mixture-weight argument. The theorem records
-- the necessary local contract, not a certificate that top-k stays
-- fixed under arbitrary parameter changes.
historyCellTransport : ∀ {H I : Set}
  (next : H → I → H) (h h′ : H) (i i′ : I) →
  h ≡ h′ → i ≡ i′ → next h i ≡ next h′ i′
historyCellTransport next h .h i .i refl refl = refl


-- Exact symmetric finite-probe algebra on the actual scalar objective
-- values, without any differentiability or fixed route-cell hypothesis.
-- These are scaled secants; no division or floating-point equality.
secantOdd : ℤ → ℤ → ℤ
secantOdd lo hi = hi - lo

secantEven : ℤ → ℤ → ℤ → ℤ
secantEven base lo hi = hi + lo - (+ 2) * base

reopenProbeHi : ∀ base lo hi →
  (+ 2) * base + secantEven base lo hi + secantOdd lo hi ≡ (+ 2) * hi
reopenProbeHi b l h = solve 3 (λ b l h →
  ((((con (+ 2) :* b) :+ ((h :+ l) :- (con (+ 2) :* b))) :+ (h :- l))
    := (con (+ 2) :* h))) refl b l h

reopenProbeLo : ∀ base lo hi →
  (+ 2) * base + secantEven base lo hi - secantOdd lo hi ≡ (+ 2) * lo
reopenProbeLo b l h = solve 3 (λ b l h →
  ((((con (+ 2) :* b) :+ ((h :+ l) :- (con (+ 2) :* b))) :- (h :- l))
    := (con (+ 2) :* l))) refl b l h

-- Arbitrary finite candidate budget: retained prefix cost is separate
-- from replay, including the original full-source acceptance forward.
-- Exact operation-count algebra, not a wall-clock speed prediction.
candidatePrefixCost : ∀ r p s →
  (r + (+ 2)) * (p + s) - ((+ 2) * (p + s) + p + r * s)
    ≡ (r - (+ 1)) * p
candidatePrefixCost r p s = solve 3 (λ r p s →
  ((((r :+ con (+ 2)) :* (p :+ s)) :-
      (((con (+ 2) :* (p :+ s)) :+ p) :+ (r :* s)))
    := ((r :- con (+ 1)) :* p))) refl r p s
