module DASHI.Foundations.Paper9SPVFusedCarryEmitExact where

open import DASHI.Core.Prelude
open import Data.Nat.DivMod using (_%_; %-distribˡ-+; m<n⇒m%n≡m; m%n<n)
import DASHI.Foundations.BishopPiDecimalSourceCarryExact as E
import DASHI.Foundations.Paper9SPVCarryPrefixExact as C
import DASHI.Foundations.Paper9SPVBlockCarryExact as B

-- No new carry recurrence: use the exact original block summary,
-- preceding local prefix, and the same incoming zero state.
fusedIncoming : ∀ {d} (blocks : List (List (C.Column d)))
  (preceding : List (C.Column d)) (k : C.Carry) →
  C.run preceding (B.runBlocks blocks k) ≡
  C.run (C.append (B.flatten blocks) preceding) k
fusedIncoming blocks preceding k = sym (B.blockOffsetExact blocks preceding k)

boundaryIncoming : ∀ {d} (blocks : List (List (C.Column d))) (k : C.Carry) →
  C.run [] (B.runBlocks blocks k) ≡ C.run (B.flatten blocks) k
boundaryIncoming blocks k = sym (B.blockSummaryExact blocks k)

-- The last block prefix already contains the final carry for the whole
-- source. The fused emitter need not write the full composed prefix.
fusedFinal : ∀ {d} (blocks : List (List (C.Column d))) (k : C.Carry) →
  C.count (B.runBlocks blocks k) ≡ C.count (C.run (B.flatten blocks) k)
fusedFinal blocks k = cong C.count (sym (B.blockSummaryExact blocks k))

emit : Nat → Nat → C.Carry → Nat
emit d low k = E.rem (low + C.count k) d

-- Wrapping the addition of the saved low word with the actual incoming
-- carry produces the original exact digit; no extra high-word transfer.
emitLow : ∀ d n (k : C.Carry) → emit d (E.rem n d) k ≡ E.rem (n + C.count k) d
emitLow d n k =
  trans (%-distribˡ-+ (n % suc d) (C.count k) (suc d))
    (trans (cong (λ a → (a + C.count k % suc d) % suc d)
      (m<n⇒m%n≡m (m%n<n n (suc d))))
      (sym (%-distribˡ-+ n (C.count k) (suc d))))

emitSame : ∀ {d} (blocks : List (List (C.Column d)))
  (preceding : List (C.Column d)) (k : C.Carry) (v : C.Column d) →
  emit d (E.rem (C.column (C.a v) (C.b v) (C.c v)) d)
    (C.run preceding (B.runBlocks blocks k)) ≡
  C.digit v (C.run (C.append (B.flatten blocks) preceding) k)
emitSame {d} blocks preceding k v =
  trans (cong (emit d (E.rem (C.column (C.a v) (C.b v) (C.c v)) d))
    (fusedIncoming blocks preceding k))
    (emitLow d (C.column (C.a v) (C.b v) (C.c v))
      (C.run (C.append (B.flatten blocks) preceding) k))
