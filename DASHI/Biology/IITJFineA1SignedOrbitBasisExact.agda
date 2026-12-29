module DASHI.Biology.IITJFineA1SignedOrbitBasisExact where

-- Native finite source enumerator, not an independent hard-coded
-- multiplicity table. Kernel acceptance and runtime budget pending.
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_; _==_; _<_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Data.List.Base using (map; _++_)
open import Data.Bool.Base using (not; _∧_; _∨_)
import Data.Fin.Base as Fin
import Data.Fin.Properties as FP
open import Relation.Binary.PropositionalEquality using (cong; trans; sym)
import Base369 as Base
import DASHI.Biology.JFinePhaseQuotientFieldExact as Fine
import DASHI.Biology.IITJFineFourOneFourS3ZetaGaugeExact as Gauge
import DASHI.Biology.IITJFineD4S3MixedCharacterExact as Character

-- Enumerate the original recursive trit carrier directly: no quadratic
-- construction of unary Fin 6561, and no repeated unary rank conversion.
allDigits : ∀ n → List (Fine.TritDigits n)
allDigits zero = Fine.[] ∷ []
allDigits (suc n) =
  map (Fine._∷_ Base.tri-low) (allDigits n) ++
  map (Fine._∷_ Base.tri-mid) (allDigits n) ++
  map (Fine._∷_ Base.tri-high) (allDigits n)

sheet : Fine.TritDigits 8 → Fine.PhaseFineTable9
sheet (a Fine.∷ b Fine.∷ c Fine.∷ d Fine.∷ e Fine.∷ f Fine.∷ g Fine.∷ h Fine.∷ Fine.[]) =
  Fine.phaseFineTable9 a b c d Base.tri-mid e f g h

relativeDigits : Fine.PhaseFineTable9 → Fine.TritDigits 8
relativeDigits (Fine.phaseFineTable9 a b c d v e f g h) =
  a Fine.∷ b Fine.∷ c Fine.∷ d Fine.∷ e Fine.∷ f Fine.∷ g Fine.∷ h Fine.∷ Fine.[]

digitsAfterSheet : ∀ d → relativeDigits (sheet d) ≡ d
digitsAfterSheet (a Fine.∷ b Fine.∷ c Fine.∷ d Fine.∷ e Fine.∷ f Fine.∷ g Fine.∷ h Fine.∷ Fine.[]) = refl

decode : Fin.Fin (Fine.pow3 8) → Fine.PhaseFineTable9
decode i = sheet (Fine.decodeTritDigits i)

encode : Fine.PhaseFineTable9 → Fin.Fin (Fine.pow3 8)
encode x = Fine.encodeTritDigits (relativeDigits x)

encodeDecode : ∀ i → encode (decode i) ≡ i
encodeDecode i rewrite digitsAfterSheet (Fine.decodeTritDigits {8} i) =
  Fine.encodeAfterDecodeTritDigits i

rank : ∀ {n} → Fine.TritDigits n → Nat
rank Fine.[] = zero
rank {suc n} (a Fine.∷ d) =
  Fine.pow3 n * Fin.toℕ (Fine.triToFin3 a) + rank d

rankMatchesOriginal : ∀ {n} (d : Fine.TritDigits n) →
  rank d ≡ Fin.toℕ (Fine.encodeTritDigits d)
rankMatchesOriginal Fine.[] = refl
rankMatchesOriginal {suc n} (a Fine.∷ d) =
  trans (cong (Fine.pow3 n * Fin.toℕ (Fine.triToFin3 a) +_)
    (rankMatchesOriginal d))
    (sym (FP.toℕ-combine (Fine.triToFin3 a) (Fine.encodeTritDigits d)))

code : Fine.PhaseFineTable9 → Nat
code x = rank (relativeDigits x)

codeMatchesOriginal : ∀ x → code x ≡ Fin.toℕ (encode x)
codeMatchesOriginal x = rankMatchesOriginal (relativeDigits x)

rotations : Fine.PhaseFineTable9 → List Fine.PhaseFineTable9
rotations x = x ∷ Gauge.quarterSheet x ∷
  Gauge.quarterSheet (Gauge.quarterSheet x) ∷
  Gauge.quarterSheet (Gauge.quarterSheet (Gauge.quarterSheet x)) ∷ []

reflections : Fine.PhaseFineTable9 → List Fine.PhaseFineTable9
reflections x = rotations (Gauge.mirrorSheet x)

minimum : Nat → List Fine.PhaseFineTable9 → Nat
minimum n [] = n
minimum n (x ∷ xs) with code x < n
... | true = minimum (code x) xs
... | false = minimum n xs

representative : Fine.PhaseFineTable9 → Nat
representative x = minimum (minimum (code x) (rotations x)) (reflections x)

anyCode : Nat → List Fine.PhaseFineTable9 → Bool
anyCode n [] = false
anyCode n (x ∷ xs) = (n == code x) ∨ anyCode n xs

canonical : Fine.PhaseFineTable9 → Bool
canonical x = code x == representative x

admitted : Fine.PhaseFineTable9 → Bool
admitted x = not (anyCode (code x) (reflections x))

basisRep : Fine.PhaseFineTable9 → Bool
basisRep x = canonical x ∧ admitted x

rejectedRep : Fine.PhaseFineTable9 → Bool
rejectedRep x = canonical x ∧ not (admitted x)

negRep : Fine.PhaseFineTable9 → Nat
negRep x = representative (Gauge.reflectValues x)

fixedRep : Fine.PhaseFineTable9 → Bool
fixedRep x = code x == negRep x

negativeFixed : Fine.PhaseFineTable9 → Bool
negativeFixed x = basisRep x ∧ fixedRep x ∧
  anyCode (code (Gauge.reflectValues x)) (reflections x)

positiveFixed : Fine.PhaseFineTable9 → Bool
positiveFixed x = basisRep x ∧ fixedRep x ∧
  not (anyCode (code (Gauge.reflectValues x)) (reflections x))

pairRep : Fine.PhaseFineTable9 → Bool
pairRep x = basisRep x ∧ (code x < negRep x)

countWhen : (Fine.PhaseFineTable9 → Bool) → List (Fine.TritDigits 8) → Nat
countWhen p [] = zero
countWhen p (x ∷ xs) with p (sheet x)
... | true = suc (countWhen p xs)
... | false = countWhen p xs

count : (Fine.PhaseFineTable9 → Bool) → Nat
count p = countWhen p (allDigits 8)

-- Proof terms are computational equalities over the literal original
-- 6561 relative sheets. No source census has been kernel-executed.
admittedCount : count basisRep ≡ 711
admittedCount = refl

rejectedCount : count rejectedRep ≡ 243
rejectedCount = refl

positiveFixedCount : count positiveFixed ≡ 7
positiveFixedCount = refl

negativeFixedCount : count negativeFixed ≡ 8
negativeFixedCount = refl

pairCount : count pairRep ≡ 348
pairCount = refl

positiveCharacterCount : count pairRep + count positiveFixed ≡
  Character.fineMultiplicity Character.A1 Character.trivial
positiveCharacterCount rewrite pairCount | positiveFixedCount = refl

negativeCharacterCount : count pairRep + count negativeFixed ≡
  Character.fineMultiplicity Character.A1 Character.sign
negativeCharacterCount rewrite pairCount | negativeFixedCount = refl
