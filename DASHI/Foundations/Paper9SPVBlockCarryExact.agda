module DASHI.Foundations.Paper9SPVBlockCarryExact where

-- dashiCORE shared-memory block scan donor; the actual ordered carry
-- map and weighted radix normalization remain Paper9SPVCarryPrefixExact.
-- The block summary is a function, not a commutative additive total.
open import DASHI.Core.Prelude
import DASHI.Foundations.Paper9SPVCarryPrefixExact as C

flatten : ∀ {A : Set} → List (List A) → List A
flatten [] = []
flatten (xs ∷ xss) = C.append xs (flatten xss)

runBlocks : ∀ {d} → List (List (C.Column d)) → C.Carry → C.Carry
runBlocks [] k = k
runBlocks (xs ∷ xss) k = runBlocks xss (C.run xs k)

-- Exact evaluation of arbitrary ordered block boundaries, including
-- empty blocks and the partial final block. No fixed-size assumption.
blockSummaryExact : ∀ {d} (blocks : List (List (C.Column d))) k →
  C.run (flatten blocks) k ≡ runBlocks blocks k
blockSummaryExact [] k = refl
blockSummaryExact (xs ∷ xss) k =
  trans (C.runAppend xs (flatten xss) k)
        (blockSummaryExact xss (C.run xs k))

-- Offset propagation uses preceding blocks on the right of the local
-- prefix transition. This is the actual order used by the SPIR-V stage.
blockOffsetExact : ∀ {d} (blocks : List (List (C.Column d)))
  (local : List (C.Column d)) k →
  C.run (C.append (flatten blocks) local) k ≡ C.run local (runBlocks blocks k)
blockOffsetExact blocks local k =
  trans (C.runAppend (flatten blocks) local k)
        (cong (C.run local) (blockSummaryExact blocks k))
