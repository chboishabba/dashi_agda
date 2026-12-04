{-# OPTIONS --safe #-}
module DASHI.Reasoning.TrialecticKernel5ReflectionCodecExact where

-- DASHI: exact F3 reflection chart of the original AB complement.
-- Source owners: Trialectic369DyadicLocalComplementFactorizationExact
-- and Monster3BFiniteHeisenbergGeneratorsExact (actual mod-three arithmetic).
-- Not a real-valued Fejer or physical Hamiltonian theorem.

open import Agda.Builtin.Equality using (_≡_; refl)
open import DASHI.Algebra.Trit using (Trit; neg; zer; pos)
import DASHI.Codec.TriadicPAdicCodec as Codec
import DASHI.Reasoning.Trialectic369DyadicLocalComplementFactorizationExact as Local
import DASHI.Moonshine.Monster3BFiniteHeisenbergGeneratorsExact as Add

open Codec using ([]ᵥ; _∷ᵥ_)
open Add using (_+3_; negate3)

symPair : Trit → Trit → Trit
symPair a c = negate3 (a +3 c)

antiPair : Trit → Trit → Trit
antiPair a c = negate3 (a +3 negate3 c)

restoreLeft : Trit → Trit → Trit
restoreLeft u r = u +3 r

restoreRight : Trit → Trit → Trit
restoreRight u r = u +3 negate3 r

leftRound : (a c : Trit) → restoreLeft (symPair a c) (antiPair a c) ≡ a
leftRound neg neg = refl
leftRound neg zer = refl
leftRound neg pos = refl
leftRound zer neg = refl
leftRound zer zer = refl
leftRound zer pos = refl
leftRound pos neg = refl
leftRound pos zer = refl
leftRound pos pos = refl

rightRound : (a c : Trit) → restoreRight (symPair a c) (antiPair a c) ≡ c
rightRound neg neg = refl
rightRound neg zer = refl
rightRound neg pos = refl
rightRound zer neg = refl
rightRound zer zer = refl
rightRound zer pos = refl
rightRound pos neg = refl
rightRound pos zer = refl
rightRound pos pos = refl

symRound : (u r : Trit) → symPair (restoreLeft u r) (restoreRight u r) ≡ u
symRound neg neg = refl
symRound neg zer = refl
symRound neg pos = refl
symRound zer neg = refl
symRound zer zer = refl
symRound zer pos = refl
symRound pos neg = refl
symRound pos zer = refl
symRound pos pos = refl

antiRound : (u r : Trit) → antiPair (restoreLeft u r) (restoreRight u r) ≡ r
antiRound neg neg = refl
antiRound neg zer = refl
antiRound neg pos = refl
antiRound zer neg = refl
antiRound zer zer = refl
antiRound zer pos = refl
antiRound pos neg = refl
antiRound pos zer = refl
antiRound pos pos = refl

symSwap : (a c : Trit) → symPair c a ≡ symPair a c
symSwap neg neg = refl
symSwap neg zer = refl
symSwap neg pos = refl
symSwap zer neg = refl
symSwap zer zer = refl
symSwap zer pos = refl
symSwap pos neg = refl
symSwap pos zer = refl
symSwap pos pos = refl

antiSwap : (a c : Trit) → antiPair c a ≡ negate3 (antiPair a c)
antiSwap neg neg = refl
antiSwap neg zer = refl
antiSwap neg pos = refl
antiSwap zer neg = refl
antiSwap zer zer = refl
antiSwap zer pos = refl
antiSwap pos neg = refl
antiSwap pos zer = refl
antiSwap pos pos = refl

record ReflectionChart : Set where
  constructor chart
  field
    retained : Codec.Kernel 3
    residual : Codec.Kernel 2

encode : Local.Kernel5 → ReflectionChart
encode (a ∷ᵥ b ∷ᵥ c ∷ᵥ d ∷ᵥ e ∷ᵥ []ᵥ) =
  chart (symPair a c ∷ᵥ symPair b d ∷ᵥ e ∷ᵥ []ᵥ)
        (antiPair a c ∷ᵥ antiPair b d ∷ᵥ []ᵥ)

decode : ReflectionChart → Local.Kernel5
decode (chart (u ∷ᵥ v ∷ᵥ e ∷ᵥ []ᵥ) (r ∷ᵥ s ∷ᵥ []ᵥ)) =
  restoreLeft u r ∷ᵥ restoreLeft v s ∷ᵥ
  restoreRight u r ∷ᵥ restoreRight v s ∷ᵥ e ∷ᵥ []ᵥ

decodeEncode : (k : Local.Kernel5) → decode (encode k) ≡ k
decodeEncode (a ∷ᵥ b ∷ᵥ c ∷ᵥ d ∷ᵥ e ∷ᵥ []ᵥ)
  rewrite leftRound a c | leftRound b d | rightRound a c | rightRound b d = refl

encodeDecode : (k : ReflectionChart) → encode (decode k) ≡ k
encodeDecode (chart (u ∷ᵥ v ∷ᵥ e ∷ᵥ []ᵥ) (r ∷ᵥ s ∷ᵥ []ᵥ))
  rewrite symRound u r | symRound v s | antiRound u r | antiRound v s = refl

reverseRelations : Local.Kernel5 → Local.Kernel5
reverseRelations (a ∷ᵥ b ∷ᵥ c ∷ᵥ d ∷ᵥ e ∷ᵥ []ᵥ) =
  c ∷ᵥ d ∷ᵥ a ∷ᵥ b ∷ᵥ e ∷ᵥ []ᵥ

reverseResidual : ReflectionChart → ReflectionChart
reverseResidual (chart p (r ∷ᵥ s ∷ᵥ []ᵥ)) =
  chart p (negate3 r ∷ᵥ negate3 s ∷ᵥ []ᵥ)

reflectionCommutes : (k : Local.Kernel5) →
  encode (reverseRelations k) ≡ reverseResidual (encode k)
reflectionCommutes (a ∷ᵥ b ∷ᵥ c ∷ᵥ d ∷ᵥ e ∷ᵥ []ᵥ)
  rewrite symSwap a c | symSwap b d | antiSwap a c | antiSwap b d = refl
