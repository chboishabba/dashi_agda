module DASHI.Moonshine.MathieuDecimalPointed729BidiExact where

-- Source-written, kernel pending. Reuse the original pointed address
-- and mixed-character owners. This is a set codec, not an intertwiner.
open import Agda.Builtin.Nat using (Nat; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Fin.Base using (Fin; punchIn; punchOut)
import Data.Fin.Properties as FP
open import Data.Product using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≢_; cong; cong₂; sym; trans)
import DASHI.Foundations.Base369PointedAppraisalFibreExact as P
import DASHI.Moonshine.MathieuStabilizerTowerExact as M
import DASHI.Biology.IITJFineD4S3MixedCharacterExact as C
import DASHI.Moonshine.Base369Pointed729CornerCubeBidiExact as Corner

Digit : Set
Digit = P.Fine10

-- The first exclusion leaves the original secondary nine-sheet;
-- the second exclusion leaves the original noncentral eight index.
first : P.NoncentralFineAddress → Digit
first = P.fineSector

second : P.NoncentralFineAddress → Digit
second x = punchIn (first x) (P.secondaryPosition x)

third : P.NoncentralFineAddress → Digit
third x = punchIn (first x)
  (punchIn (P.secondaryPosition x) (P.noncentralPosition x))

firstSecond : ∀ x → first x ≢ second x
firstSecond x eq = FP.punchInᵢ≢i (first x) (P.secondaryPosition x) (sym eq)

firstThird : ∀ x → first x ≢ third x
firstThird x eq = FP.punchInᵢ≢i (first x)
  (punchIn (P.secondaryPosition x) (P.noncentralPosition x)) (sym eq)

secondThird : ∀ x → second x ≢ third x
secondThird x eq =
  FP.punchInᵢ≢i (P.secondaryPosition x) (P.noncentralPosition x)
    (sym (FP.punchIn-injective (first x) (P.secondaryPosition x)
      (punchIn (P.secondaryPosition x) (P.noncentralPosition x)) eq))

relativeDistinct : ∀ (a b c : Digit) (ab : a ≢ b) (ac : a ≢ c) →
  b ≢ c → punchOut ab ≢ punchOut ac
relativeDistinct a b c ab ac bc eq =
  bc (trans (sym (FP.punchIn-punchOut ab))
    (trans (cong (punchIn a) eq)
      (FP.punchIn-punchOut ac)))

encode : (a b c : Digit) → a ≢ b → a ≢ c → b ≢ c → P.NoncentralFineAddress
encode a b c ab ac bc =
  P.noncentralFineAddress
    (punchOut (relativeDistinct a b c ab ac bc)) a (punchOut ab)

decodeFirst : ∀ a b c ab ac bc → first (encode a b c ab ac bc) ≡ a
decodeFirst a b c ab ac bc = refl

decodeSecond : ∀ a b c ab ac bc → second (encode a b c ab ac bc) ≡ b
decodeSecond a b c ab ac bc = FP.punchIn-punchOut ab

decodeThird : ∀ a b c ab ac bc → third (encode a b c ab ac bc) ≡ c
decodeThird a b c ab ac bc =
  trans (cong (punchIn a)
    (FP.punchIn-punchOut (relativeDistinct a b c ab ac bc)))
    (FP.punchIn-punchOut ac)

encodeDecode : ∀ x →
  encode (first x) (second x) (third x)
    (firstSecond x) (firstThird x) (secondThird x) ≡ x
encodeDecode x@(P.noncentralFineAddress k a b) =
  let
    y = encode (first x) (second x) (third x)
      (firstSecond x) (firstThird x) (secondThird x)
    beq : P.secondaryPosition y ≡ b
    beq = FP.punchIn-injective a (P.secondaryPosition y) b
      (decodeSecond (first x) (second x) (third x)
        (firstSecond x) (firstThird x) (secondThird x))
    ceq : punchIn (P.secondaryPosition y) (P.noncentralPosition y) ≡ punchIn b k
    ceq = FP.punchIn-injective a _ _
      (decodeThird (first x) (second x) (third x)
        (firstSecond x) (firstThird x) (secondThird x))
    keq : P.noncentralPosition y ≡ k
    keq = FP.punchIn-injective b _ k
      (trans (cong (λ z → punchIn z (P.noncentralPosition y)) (sym beq)) ceq)
  in cong₂ (λ i j → P.noncentralFineAddress i a j) keq beq

-- The shared centre is NOT identified with the 280 repeated words.
-- Retain it as the original separate nine-sheet.
mathieuOuterOrder : M.levelOrder M.M10Level ≡ P.noncentralAddressCount
mathieuOuterOrder = refl

cornerCompletion : Corner.cornerFibreDimension ≡ 729
cornerCompletion = Corner.cornerFibreDimensionIs729

-- The original D4 x S3 A1 table, not a new pi approximation.
trivialA1 : Nat
trivialA1 = C.fineMultiplicity C.A1 C.trivial

signA1 : Nat
signA1 = C.fineMultiplicity C.A1 C.sign

standardA1 : Nat
standardA1 = C.fineMultiplicity C.A1 C.standard

orientationDifference : signA1 ≡ 1 + trivialA1
orientationDifference = refl

reflectionSplit : trivialA1 + signA1 ≡ standardA1
reflectionSplit = refl

nineDefect : standardA1 + 9 ≡ P.noncentralAddressCount
nineDefect = refl

pairedNineDefects : standardA1 + P.pointedAppraisalAddressCount ≡
  2 * P.noncentralAddressCount
pairedNineDefects = refl

numeratorArithmetic : trivialA1 ≡ 5 * 71
numeratorArithmetic = refl
