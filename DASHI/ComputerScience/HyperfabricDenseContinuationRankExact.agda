module DASHI.ComputerScience.HyperfabricDenseContinuationRankExact where

-- Exact alphabet cardinality and bidirectional mixed-radix chart.
-- Classical finite ranking / enumerative coding; reuse stdlib Fin product
-- and DASHI finite carrier enumeration (not a new Shannon coding theorem).
-- The native stack still transports balanced ternary valuations.
open import DASHI.Core.Prelude
open import Data.Fin.Base using (Fin; combine; remQuot; toℕ)
import Data.Fin.Base as F
import Data.Fin.Properties as FP
open import Data.Vec.Base using (Vec; []; _∷_)
import DASHI.Mathematics.NumberTheory.FiniteProductCardinalityExact as Card
import DASHI.Mathematics.NumberTheory.FiniteProductEnumerationExact as Product
import DASHI.Mathematics.NumberTheory.FiniteWeightedReindexExact as Reindex
import DASHI.Moonshine.ClassicalHeckeWeightKSmallWordExact as H
import DASHI.Algebra.BalancedTernaryFiniteCarrierExact as Ternary

Regs : Nat → Set
Regs m = Vec (Fin 256) m

wordCount : Nat → Nat
wordCount zero = 1
wordCount (suc m) = 256 * wordCount m

rankRegs : ∀ {m} → Regs m → Fin (wordCount m)
rankRegs [] = F.zero
rankRegs (x ∷ xs) = combine x (rankRegs xs)

unrankRegs : (m : Nat) → Fin (wordCount m) → Regs m
unrankRegs zero F.zero = []
unrankRegs zero (F.suc ())
unrankRegs (suc m) i with remQuot {256} (wordCount m) i
... | x , rest = x ∷ unrankRegs m rest

unrankRankRegs : ∀ {m} (xs : Regs m) → unrankRegs m (rankRegs xs) ≡ xs
unrankRankRegs [] = refl
unrankRankRegs {suc m} (x ∷ xs)
  rewrite FP.remQuot-combine x (rankRegs xs) | unrankRankRegs xs = refl

rankUnrankRegs : (m : Nat) (i : Fin (wordCount m)) →
  rankRegs (unrankRegs m i) ≡ i
rankUnrankRegs zero F.zero = refl
rankUnrankRegs zero (F.suc ())
rankUnrankRegs (suc m) i with remQuot {256} (wordCount m) i in eq
... | x , rest rewrite rankUnrankRegs m rest =
  trans (cong (λ p → combine (proj₁ p) (proj₂ p)) (sym eq))
        (FP.combine-remQuot (wordCount m) i)

Frame : Nat → Nat → Set
Frame m sites = Regs m × Fin sites

frameCount : Nat → Nat → Nat
frameCount m sites = wordCount m * sites

rankFrame : ∀ {m sites} → Frame m sites → Fin (frameCount m sites)
rankFrame (xs , q) = combine (rankRegs xs) q

unrankFrame : (m sites : Nat) → Fin (frameCount m sites) → Frame m sites
unrankFrame m sites i with remQuot {wordCount m} sites i
... | r , q = unrankRegs m r , q

unrankRankFrame : ∀ {m sites} (f : Frame m sites) →
  unrankFrame m sites (rankFrame f) ≡ f
unrankRankFrame (xs , q)
  rewrite FP.remQuot-combine (rankRegs xs) q | unrankRankRegs xs = refl

rankUnrankFrame : (m sites : Nat) (i : Fin (frameCount m sites)) →
  rankFrame (unrankFrame m sites i) ≡ i
rankUnrankFrame m sites i with remQuot {wordCount m} sites i in eq
... | r , q rewrite rankUnrankRegs m r =
  trans (cong (λ p → combine (proj₁ p) (proj₂ p)) (sym eq))
        (FP.combine-remQuot sites i)

-- Exact pigeonhole lower bound on any lossless finite carrier, including
-- a fixed-length ternary word after transport to its finite rank.
-- This is a cardinality theorem, not a probabilistic lower bound.
minimumCarrier : (m sites cap : Nat)
  (enc : Frame m sites → Fin cap) (dec : Fin cap → Frame m sites) →
  ((f : Frame m sites) → dec (enc f) ≡ f) →
  frameCount m sites ≤ cap
minimumCarrier m sites cap enc dec round =
  FP.injective⇒≤ {f = λ i → enc (unrankFrame m sites i)} inject
  where
  inject : ∀ {i j : Fin (frameCount m sites)} →
    enc (unrankFrame m sites i) ≡ enc (unrankFrame m sites j) → i ≡ j
  inject {i} {j} eq =
    trans (sym (rankUnrankFrame m sites i))
      (trans (cong rankFrame
        (trans (sym (round (unrankFrame m sites i)))
          (trans (cong dec eq) (round (unrankFrame m sites j)))))
        (rankUnrankFrame m sites j))

-- Imported independent enumeration count, and concrete native frame.
enumeratedRegs : (m : Nat) →
  Reindex.listLength (Product.uniqueFinVectorPower 256 m) ≡ H.powNat 256 m
enumeratedRegs = Card.uniqueFinVectorPowerLength 256

threeRegsTwoSites : frameCount 3 2 ≡ 33554432
threeRegsTwoSites = refl

-- The original ternary carrier is unchanged, including all signed states.
tritCarrierCount : (n : Nat) →
  Reindex.listLength (Ternary.canonicalFin3VectorEnumeration n) ≡ H.powNat 3 n
tritCarrierCount = Ternary.canonicalFin3VectorEnumerationLength
