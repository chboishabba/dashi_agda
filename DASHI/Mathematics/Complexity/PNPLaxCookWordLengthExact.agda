{-# OPTIONS --safe #-}
module DASHI.Mathematics.Complexity.PNPLaxCookWordLengthExact where

-- Source attribution: Édouard Bonnet, cook-levin
-- 905f2da2698d5b38002676f74632aa716e731389,
-- concepts/Lax429075/Encoding.lean and CNF.lean.
-- Specialization of the donor list grammar to the recipient's original
-- fixed-width occurrence inventory. No external theorem admitted.
-- Exact token expansion into the existing original Cook encoder.
-- Not a proof of the physical parser or an import of the Lax theorem.

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
import Data.Fin.Base as Fin
import Data.Nat.Properties as N
open import Relation.Binary.PropositionalEquality using (cong; trans; sym)
import DASHI.Mathematics.Complexity.FixedWidthTruthTableCNFExact as CNF
import DASHI.Mathematics.Complexity.FixedWidthCNFToCookFormulaExact as Bridge
import DASHI.Mathematics.Complexity.PNotEqualsNPCookFormulaPrefixCodecExact as P
import DASHI.Mathematics.Complexity.PNotEqualsNPCookFormulaBinaryCodecExact as B

-- Donor encodeNat n ++ [sign], preserving zero-based variable names.
natSign : Nat → Bool → List Bool
natSign zero b = false ∷ b ∷ []
natSign (suc n) b = true ∷ natSign n b

laxLiteral : ∀ {w} → CNF.Literal w → List Bool
laxLiteral (CNF.positive i) = natSign (Fin.toℕ i) true
laxLiteral (CNF.negative i) = natSign (Fin.toℕ i) false

laxClause : ∀ {w} → CNF.Clause w → List Bool
laxClause [] = false ∷ []
laxClause (l ∷ ls) = true ∷ B.append (laxLiteral l) (laxClause ls)

laxWord : ∀ {w} → CNF.CNF w → List Bool
laxWord [] = false ∷ []
laxWord (c ∷ cs) = true ∷ B.append (laxClause c) (laxWord cs)

negLiteral : ∀ {w} → CNF.Literal w → Nat
negLiteral (CNF.positive i) = zero
negLiteral (CNF.negative i) = suc zero

negClause : ∀ {w} → CNF.Clause w → Nat
negClause [] = zero
negClause (l ∷ ls) = negLiteral l + negClause ls

negWord : ∀ {w} → CNF.CNF w → Nat
negWord [] = zero
negWord (c ∷ cs) = negClause c + negWord cs

natSignLength : (n : Nat) (b : Bool) →
  B.listLength (natSign n b) ≡ suc (P.natTokenCount n)
natSignLength zero b = refl
natSignLength (suc n) b rewrite natSignLength n b = refl

suc-as-plus-one : (n : Nat) → suc n ≡ n + suc zero
suc-as-plus-one n =
  sym (trans (N.+-suc n zero) (cong suc (N.+-identityʳ n)))

-- The two occurrences of a list continuation and terminator correspond
-- to the native right-fold connective and constant. A negative literal
-- is the only additional token beyond the donor bit count.
literalTokens : ∀ {w} (l : CNF.Literal w) →
  P.cookFormulaTokenCount (Bridge.literalToCook l) ≡
  B.listLength (laxLiteral l) + negLiteral l
literalTokens (CNF.positive i)
  rewrite natSignLength (Fin.toℕ i) true =
  sym (N.+-identityʳ (suc (P.natTokenCount (Fin.toℕ i))))
literalTokens (CNF.negative i)
  rewrite natSignLength (Fin.toℕ i) false =
  suc-as-plus-one (suc (P.natTokenCount (Fin.toℕ i)))

shuffle : (a b c d : Nat) → (a + b) + (c + d) ≡ (a + c) + (b + d)
shuffle a b c d =
  trans (N.+-assoc a b (c + d))
    (trans
      (cong (λ x → a + x)
        (trans (sym (N.+-assoc b c d))
          (trans (cong (λ x → x + d) (N.+-comm b c))
            (N.+-assoc c b d))))
      (sym (N.+-assoc a c (b + d))))

clauseTokens : ∀ {w} (c : CNF.Clause w) →
  P.cookFormulaTokenCount (Bridge.clauseToCook c) ≡
  B.listLength (laxClause c) + negClause c
clauseTokens [] = refl
clauseTokens (l ∷ ls)
  rewrite literalTokens l | clauseTokens ls |
    B.appendLength (laxLiteral l) (laxClause ls) =
  cong suc (shuffle (B.listLength (laxLiteral l)) (negLiteral l)
    (B.listLength (laxClause ls)) (negClause ls))

wordTokens : ∀ {w} (f : CNF.CNF w) →
  P.cookFormulaTokenCount (Bridge.cnfToCook f) ≡
  B.listLength (laxWord f) + negWord f
wordTokens [] = refl
wordTokens (c ∷ cs)
  rewrite clauseTokens c | wordTokens cs |
    B.appendLength (laxClause c) (laxWord cs) =
  cong suc (shuffle (B.listLength (laxClause c)) (negClause c)
    (B.listLength (laxWord cs)) (negWord cs))

originalCookLength : ∀ {w} (f : CNF.CNF w) →
  B.formulaBitCodeLength (Bridge.cnfToCook f) ≡
  3 * (B.listLength (laxWord f) + negWord f)
originalCookLength f =
  trans (B.formulaBitCodeLengthExact (Bridge.cnfToCook f))
    (cong (λ n → 3 * n) (wordTokens f))
