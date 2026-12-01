module DASHI.Cognition.PNF.X369ArchitectureDonorBoundsExact where

-- Source attributions:
-- Zheng/Sharma, Model Carving (arXiv:2611.27962), eqs 1,5,8.
-- Ponkshe/Je/Taga/Raffel/Jaggi, Search From the Start (2611.26809).
-- Nie/Fu/Liu/Hu/Shan, MemOnce (2611.27973), eqs 5–10.
-- Heddes/Javanmard/Axiotis/Fu/Bateni/Mirrokni, DeepCrossAttention
-- (ICML 2025, arXiv:2502.06785v2), sec 3, theorem 4.2.
-- Original Leech-LILA: Anatolii Kornienko, 10.5281/zenodo.18784424.
-- DASHI exact algebraic and deterministic consumer welds, NOT a proof
-- of all source statistical/spectral theorems or performance claims.

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Data.Nat.Base using (ℕ; _≤_; _+_)
import Data.Nat.Properties as N
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _*_; _-_) renaming (_+_ to _+ℚ_)
open import Data.Rational.Tactic.RingSolver using (solve)
open import Relation.Binary.PropositionalEquality using (cong; sym; trans)
import DASHI.Core.ConsumerDescentMinimalObserverExact as D
import DASHI.Cognition.PNF.X369InputIndexedFutureConsumerExact as F

-- Carving eq. 1: at exact zero, the normalized write is the identity.
-- This is scalar algebra after the RMS ratio has been admitted. A real
-- sublayer may have side effects (KV, experts, history); those must also
-- descend for physical removal, not just this residual identity.
zeroWrite : (z normalized : ℚ) → z +ℚ (0ℚ * normalized) ≡ z
zeroWrite z normalized = solve (z ∷ normalized ∷ [])

-- Duplicate neuron theorem, after the nonlinear response is identical.
-- Equality of incoming weight+bias and activation implies this premise.
mergeDuplicate : (a b h : ℚ) →
  (a * h) +ℚ (b * h) ≡ (a +ℚ b) * h
mergeDuplicate a b h = solve (a ∷ b ∷ h ∷ [])

-- Carving fixed remaining compute: c is retained cost fraction,
-- d is spent tokens, t remaining tokens. If c times additional
-- tokens equals the saved fraction times remaining tokens, total
-- retained-cost future compute is unchanged. No learning-law claim.
remainingCompute : (c t extra : ℚ) →
  c * extra ≡ (1ℚ - c) * t →
  c * (t +ℚ extra) ≡ t
remainingCompute c t extra eq =
  trans (solve (c ∷ t ∷ extra ∷ []))
    (trans (cong (λ x → c * t +ℚ x) eq) (solve (c ∷ t ∷ [])))

-- Search-native masked target terms: responses are context, NOT
-- supervised labels. Equal masks and equal supervised losses suffice
-- for equality of the aggregated objective; no independence claim
-- about the gradients of later predictions conditioned on responses.
masked : Bool → ℚ → ℚ
masked true x = x
masked false x = 0ℚ

maskedSum : List (Bool) → List ℚ → ℚ
maskedSum [] ys = 0ℚ
maskedSum (b ∷ bs) [] = 0ℚ
maskedSum (b ∷ bs) (y ∷ ys) = masked b y +ℚ maskedSum bs ys

responseTargetIgnored : (a b : ℚ) (mask : List Bool) (ys : List ℚ) →
  maskedSum (false ∷ mask) (a ∷ ys) ≡ maskedSum (false ∷ mask) (b ∷ ys)
responseTargetIgnored a b mask ys = refl

-- MemOnce writes G then routes M then decodes; if a query-indexed
-- routed state is equal, its decoded consumer is equal. The converse
-- sufficiency must be supplied for the actual source consumer.
routeDecode : ∀ {H Q G M O : Set} (write : H → G)
  (route : Q → G → M) (decode : Q → M → O) (q : Q) →
  D.FibreConstantFor (λ h → route q (write h))
    (λ h → decode q (route q (write h)))
routeDecode write route decode q a b eq = cong (decode q) eq

-- DCA / linear MemOnce contraction: one coordinate of the distributive
-- interchange used by depth mixtures and value readout. Finite sums
-- follow by repeated use, no softmax commutation is assumed.
valueInterchange : (a b v w : ℚ) →
  (a * (v * w)) +ℚ (b * (v * w)) ≡ ((a +ℚ b) * v) * w
valueInterchange a b v w = solve (a ∷ b ∷ v ∷ w ∷ [])

-- Byte budgets: every constituent is charged. Monotonicity means
-- that replacing a resident component by a smaller one retains fit
-- when all other charged bytes remain the same.
fitsAfterReduction : (small large rest cap : ℕ) →
  small ≤ large → large + rest ≤ cap → small + rest ≤ cap
fitsAfterReduction small large rest cap le fit =
  N.≤-trans (N.+-mono-≤ le N.≤-refl) fit

-- Original all-word theorem is the final gate for any topology,
-- memory or depth-read compression. Explicitly no current-read-only
-- promotion; a removed write may be read at a later input.
futureSafe : ∀ {I H O Z : Set} (step : I → H → H)
  (observe : I → H → O) (chart : H → Z) →
  ((u : I) (a b : H) → chart a ≡ chart b → observe u a ≡ observe u b) →
  ((u : I) (a b : H) → chart a ≡ chart b →
    chart (step u a) ≡ chart (step u b)) →
  (inputs : List I) (a b : H) → chart a ≡ chart b →
  F.trace step observe inputs a ≡ F.trace step observe inputs b
futureSafe = F.inputIndexedTraceDescent
