module DASHI.Cognition.Teleodynamics.E8AmbientOriginalChartExact where

-- Johl Brown / DASHI, ChatGPT-assisted; original U,R,D and symplectic
-- pairing retained. This is the actual first ambient seam, not a
-- replacement for #1579's arbitrary-depth integer quotient proof.
-- Closed checks reduce on the original trit operations; kernel pending.

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Data.Vec using (Vec; []; _∷_)
open import DASHI.Algebra.Trit using (Trit; neg; zer; pos)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (cong; trans; sym)
import DASHI.Cognition.Teleodynamics.E8RamifiedWaveRefinementExact as W
import DASHI.Cognition.Teleodynamics.ExceptionalE8Order3SameObjectSymplecticExact as Q
import DASHI.Cognition.Teleodynamics.E8AmbientSpectralReopeningExact as F
import DASHI.Biology.Physical.C3CubeCyclotomicFourierExact as C
import DASHI.Physics.Closure.SSPPrimeLane369DepthWheelCantorBridge as P

-- Both matrices generated from actual [R | D R] over F3.
pack unpack : W.Word 8 → W.Word 8
pack (x0 ∷ x1 ∷ x2 ∷ x3 ∷ x4 ∷ x5 ∷ x6 ∷ x7 ∷ []) = (x1 Q.⊕ (Q.neg3 x2) Q.⊕ (Q.neg3 x3) Q.⊕ (Q.neg3 x4)) ∷ ((Q.neg3 x0) Q.⊕ x1 Q.⊕ (Q.neg3 x2) Q.⊕ (Q.neg3 x3) Q.⊕ x4 Q.⊕ (Q.neg3 x5) Q.⊕ x7) ∷ ((Q.neg3 x0) Q.⊕ (Q.neg3 x2) Q.⊕ x3 Q.⊕ (Q.neg3 x5) Q.⊕ x6) ∷ (x0 Q.⊕ (Q.neg3 x1) Q.⊕ x2 Q.⊕ (Q.neg3 x3) Q.⊕ x4 Q.⊕ (Q.neg3 x5)) ∷ (x4 Q.⊕ (Q.neg3 x5) Q.⊕ (Q.neg3 x7)) ∷ ((Q.neg3 x4) Q.⊕ (Q.neg3 x5) Q.⊕ x6 Q.⊕ x7) ∷ ((Q.neg3 x4) Q.⊕ x5 Q.⊕ (Q.neg3 x6) Q.⊕ (Q.neg3 x7)) ∷ ((Q.neg3 x6)) ∷ []
unpack (x0 ∷ x1 ∷ x2 ∷ x3 ∷ x4 ∷ x5 ∷ x6 ∷ x7 ∷ []) = (x0 Q.⊕ (Q.neg3 x1) Q.⊕ x5 Q.⊕ x7) ∷ ((Q.neg3 x2) Q.⊕ (Q.neg3 x3) Q.⊕ x4 Q.⊕ (Q.neg3 x5) Q.⊕ x6) ∷ ((Q.neg3 x0) Q.⊕ (Q.neg3 x1) Q.⊕ (Q.neg3 x2) Q.⊕ x3 Q.⊕ x5) ∷ (x1 Q.⊕ x3 Q.⊕ x4) ∷ (x5 Q.⊕ x6) ∷ (x4 Q.⊕ x5 Q.⊕ x7) ∷ ((Q.neg3 x7)) ∷ (x4 Q.⊕ x6 Q.⊕ (Q.neg3 x7)) ∷ []

take4 : W.Word 8 → W.Word 4
take4 (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ []) = a ∷ b ∷ c ∷ d ∷ []

drop4 : W.Word 8 → W.Word 4
drop4 (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ []) = e ∷ f ∷ g ∷ h ∷ []

join4 : W.Word 4 → W.Word 4 → W.Word 8
join4 (a ∷ b ∷ c ∷ d ∷ []) (e ∷ f ∷ g ∷ h ∷ []) =
  a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ []

joinSplit : (x : W.Word 8) → join4 (take4 x) (drop4 x) ≡ x
joinSplit (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ []) = refl

packCheck : W.allWords (λ x → W.eqWord (unpack (pack x)) x) ≡ true
packCheck = refl

unpackCheck : W.allWords (λ x → W.eqWord (pack (unpack x)) x) ≡ true
unpackCheck = refl

packLeft : (x : W.Word 8) → unpack (pack x) ≡ x
packLeft x = W.eqWordSound _ _
  (W.allWordsSound (λ z → W.eqWord (unpack (pack z)) z) packCheck x)

packRight : (x : W.Word 8) → pack (unpack x) ≡ x
packRight x = W.eqWordSound _ _
  (W.allWordsSound (λ z → W.eqWord (pack (unpack z)) z) unpackCheck x)

coarseCheck : W.allWords (λ x → W.eqWord (W.project (pack x)) (take4 x)) ≡ true
coarseCheck = refl

coarseExact : (x : W.Word 8) → W.project (pack x) ≡ take4 x
coarseExact x = W.eqWordSound _ _
  (W.allWordsSound (λ z → W.eqWord (W.project (pack z)) (take4 z)) coarseCheck x)

fibrePoint : W.Word 4 → W.Word 4 → W.Word 8
fibrePoint y z = pack (join4 y z)

fibreAddress : W.Word 8 → W.Word 4 × W.Word 4
fibreAddress x = take4 (unpack x) , drop4 (unpack x)

fibreReopen : (x : W.Word 8) →
  fibrePoint (proj₁ (fibreAddress x)) (proj₂ (fibreAddress x)) ≡ x
fibreReopen x = trans (cong pack (joinSplit (unpack x))) (packRight x)

fibreCoarse : (y z : W.Word 4) → W.project (fibrePoint y z) ≡ y
fibreCoarse (a ∷ b ∷ c ∷ d ∷ []) (e ∷ f ∷ g ∷ h ∷ []) =
  coarseExact (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ [])

fibreLeft : (y z : W.Word 4) → fibreAddress (fibrePoint y z) ≡ (y , z)
fibreLeft (a ∷ b ∷ c ∷ d ∷ []) (e ∷ f ∷ g ∷ h ∷ [])
  rewrite packLeft (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ []) = refl

-- A coordinate phase row uses p^T J z, since forward1 has the
-- negative character exponent. This map is the literal original J.
frequencyRow : W.Word 4 → W.Word 4
frequencyRow (a ∷ b ∷ c ∷ d ∷ []) = Q.neg3 b ∷ a ∷ Q.neg3 d ∷ c ∷ []

frequencyInverse : W.Word 4 → W.Word 4
frequencyInverse (a ∷ b ∷ c ∷ d ∷ []) = b ∷ Q.neg3 a ∷ d ∷ Q.neg3 c ∷ []

rowCheck : W.allWords (λ p → W.eqWord (frequencyInverse (frequencyRow p)) p) ≡ true
rowCheck = refl

rowBackCheck : W.allWords (λ p → W.eqWord (frequencyRow (frequencyInverse p)) p) ≡ true
rowBackCheck = refl

rowLeft : (p : W.Word 4) → frequencyInverse (frequencyRow p) ≡ p
rowLeft p = W.eqWordSound _ _
  (W.allWordsSound (λ z → W.eqWord (frequencyInverse (frequencyRow z)) z) rowCheck p)

rowRight : (p : W.Word 4) → frequencyRow (frequencyInverse p) ≡ p
rowRight p = W.eqWordSound _ _
  (W.allWordsSound (λ z → W.eqWord (frequencyRow (frequencyInverse z)) z) rowBackCheck p)

index : ∀ {n} → F.Tensor n → W.Word n → C.Cyclotomic3
index {zero} x [] = x
index {suc n} (C.triple a b c) (zer ∷ xs) = index {n} a xs
index {suc n} (C.triple a b c) (pos ∷ xs) = index {n} b xs
index {suc n} (C.triple a b c) (neg ∷ xs) = index {n} c xs

-- Actual original symplectic frequency labels routed to the tensor
-- receiver. The independent global character test lives in the receipt.
originalMarked : F.Ambient → W.Word 4 → C.Cyclotomic3
originalMarked f p = index {4} (F.transform 4 f) (frequencyRow p)
