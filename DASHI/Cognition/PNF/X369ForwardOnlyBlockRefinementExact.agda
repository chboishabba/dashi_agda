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
import DASHI.Core.ConsumerFibreRepairExact as Repair
import DASHI.Reasoning.DustFinitePopulationCovarianceExact as Dust
import DASHI.Reasoning.FederatedStreamingBlockRefinementFiniteExact as Stream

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

-- Existing Stream admission and Dust covariance are imported owners;
-- finite mask termination is NOT a WAN/revision/learned-quality proof.
