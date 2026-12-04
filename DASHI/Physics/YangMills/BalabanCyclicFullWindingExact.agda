{-# OPTIONS --safe #-}
module DASHI.Physics.YangMills.BalabanCyclicFullWindingExact where

-- Actual cyclic successor/predecessor, not a fresh modular carrier.
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Relation.Binary.PropositionalEquality using (cong; sym; trans)
open import DASHI.Physics.YangMills.BalabanPeriodicTorus4Carrier using (CyclicIndex; zeroᵢ; sucᵢ)
import DASHI.Physics.YangMills.BalabanClayT2PeriodicAdjacencyBFSExact as A
import DASHI.Physics.YangMills.BalabanClayGate4PeriodicCoordinateClosureExact as C

rank : ∀ {n} → CyclicIndex n → Nat
rank zeroᵢ = zero
rank (sucᵢ i) = suc (rank i)

lastRank : (n : Nat) → rank (A.lastCyclic {n}) ≡ n
lastRank zero = refl
lastRank (suc n) = cong suc (lastRank n)

weaken : ∀ {n} → CyclicIndex n → CyclicIndex (suc n)
weaken zeroᵢ = zeroᵢ
weaken (sucᵢ i) = sucᵢ (weaken i)

weakenRank : ∀ {n} (i : CyclicIndex n) → rank (weaken i) ≡ rank i
weakenRank zeroᵢ = refl
weakenRank (sucᵢ i) = cong suc (weakenRank i)

predecessorSuc : ∀ {n} (i : CyclicIndex n) →
  A.cyclicPredecessor (sucᵢ i) ≡ weaken i
predecessorSuc zeroᵢ = refl
predecessorSuc (sucᵢ i) = cong sucᵢ (predecessorSuc i)

walk : ∀ {n} → Nat → CyclicIndex (suc n) → CyclicIndex (suc n)
walk zero i = i
walk (suc m) i = walk m (A.cyclicSuccessor i)

walkStepCommutes : ∀ {n} (m : Nat) (i : CyclicIndex (suc n)) →
  walk m (A.cyclicSuccessor i) ≡ A.cyclicSuccessor (walk m i)
walkStepCommutes zero i = refl
walkStepCommutes (suc m) i = walkStepCommutes m (A.cyclicSuccessor i)

natSucInjective : ∀ {a b : Nat} → suc a ≡ suc b → a ≡ b
natSucInjective refl = refl

reachesRank : ∀ {n} (m : Nat) (i : CyclicIndex (suc n)) →
  rank i ≡ m → walk m (zeroᵢ {n}) ≡ i
reachesRank zero zeroᵢ refl = refl
reachesRank zero (sucᵢ i) ()
reachesRank (suc m) zeroᵢ ()
reachesRank (suc m) (sucᵢ i) eq =
  trans (walkStepCommutes m zeroᵢ)
    (trans (cong A.cyclicSuccessor
      (reachesRank m (A.cyclicPredecessor (sucᵢ i))
        (trans (cong rank (predecessorSuc i))
          (trans (weakenRank i) (natSucInjective eq)))))
      (C.successorAfterPredecessor (sucᵢ i)))

zeroPeriod : (n : Nat) → walk (suc n) (zeroᵢ {n}) ≡ zeroᵢ
zeroPeriod n = trans (walkStepCommutes n zeroᵢ)
  (trans (cong A.cyclicSuccessor (reachesRank n A.lastCyclic (lastRank n)))
    C.successorLastIsZero)

walkSwap : ∀ {n} (m j : Nat) (i : CyclicIndex (suc n)) →
  walk m (walk j i) ≡ walk j (walk m i)
walkSwap m zero i = refl
walkSwap m (suc j) i =
  trans (walkSwap m j (A.cyclicSuccessor i))
    (cong (walk j) (walkStepCommutes m i))

fullPeriod : ∀ {n} (i : CyclicIndex (suc n)) → walk (suc n) i ≡ i
fullPeriod {n} i =
  trans (cong (walk (suc n)) (sym (reachesRank (rank i) i refl)))
    (trans (walkSwap (suc n) (rank i) zeroᵢ)
      (trans (cong (walk (rank i)) (zeroPeriod n))
        (reachesRank (rank i) i refl)))
