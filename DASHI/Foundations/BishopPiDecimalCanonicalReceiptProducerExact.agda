module DASHI.Foundations.BishopPiDecimalCanonicalReceiptProducerExact where

-- Literal native adaptive source checker. No assumed successful
-- unbounded search, no new pi real; constructive termination remains
-- a separate apartness/cofinality proof.
open import Agda.Builtin.Nat using (Nat; zero; suc; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Nat.Base using (_<_)
open import Data.Product using (Σ; _,_; proj₁; proj₂)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Relation.Nullary using (Dec; yes; no)
import Data.Nat.Properties as NP
import DASHI.Mathematics.NumberTheory.FiniteNatFloorSquareRootExact as F
import DASHI.Foundations.BishopChudnovskyPairedTotalityExact as T
import DASHI.Foundations.BishopChudnovskyAdaptiveDyadicWindowExact as A
import DASHI.Foundations.BishopChudnovskyWindowNestingExact as W
import DASHI.Foundations.BishopPiDecimalSourceCarryExact as C
import DASHI.Foundations.BishopPiDecimalSourceCylinderExact as S

scaleWitness : ∀ b → Σ Nat (λ sp → A.scale b ≡ suc sp)
scaleWitness b = T.successorWitness (A.scale b) (NP.m^n≢0 2 b)

sp : Nat → Nat
sp b = proj₁ (scaleWitness b)

stageGood : Nat → Nat → Nat → Set
stageGood L n b =
  C.receiptUpperCross (sp b) (A.root b) (W.v n) (W.v (suc n)) L

stageDecision : ∀ L n b → Dec (stageGood L n b)
stageDecision L n b =
  C.scaleNumerator (C.lowerA (suc (A.root b)) (A.lowBackend (W.v n) (W.v (suc n)))) L
  NP.<? (suc (C.receiptPrefix (sp b) (A.root b) (W.v n) (W.v (suc n)) L)
    * suc (C.lowerDPred (sp b) (A.lowBackend (W.v n) (W.v (suc n)))))

receipt : ∀ L n b → stageGood L n b → S.DeepReceipt L
receipt L n b good = record
  { n = n
  ; b = b
  ; sp = sp b
  ; r = A.root b
  ; x = W.v n
  ; y = W.v (suc n)
  ; scaleEq = proj₂ (scaleWitness b)
  ; rootLo = F.floorSquareRootSquareBelow (A.target b)
  ; rootHi = F.floorSquareRootNextSquareStrict (A.target b)
  ; leftRatio = record { cross = refl }
  ; rightRatio = record { cross = refl }
  ; upper = good
  }

tryStage : ∀ L n b → Maybe (S.DeepReceipt L)
tryStage L n b with stageDecision L n b
... | yes h = just (receipt L n b h)
... | no _ = nothing

-- Original cofinal schedule can grow both n and b; stage choice is
-- separate from decimal observation time. Accept any successful stage.
CanonicalTermination : Set
CanonicalTermination = ∀ L → Σ Nat (λ n → Σ Nat (λ b → stageGood L n b))

totalFromTermination : CanonicalTermination → ∀ L → S.DeepReceipt L
totalFromTermination term L with term L
... | n , b , h = receipt L n b h

-- Fail-closed bounded diagonal reference search. The accelerated GMP
-- production schedule remains the original backend, not this reference.
search : ∀ L start fuel → Maybe (S.DeepReceipt L)
search L start zero = nothing
search L start (suc fuel) with tryStage L start start
... | just t = just t
... | nothing = search L (suc start) fuel
