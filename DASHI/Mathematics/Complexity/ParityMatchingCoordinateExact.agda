module DASHI.Mathematics.Complexity.ParityMatchingCoordinateExact where

-- Classical Leibniz determinant and permanent (Valiant 1979).
-- Use the original finite coordinate matrix, and generate each column
-- removal with its position parity. The two channels retain signed
-- rational products, not just occurrence counts.
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_)
import Data.Rational.Tactic.RingSolver as Ring
import DASHI.Physics.YangMills.BalabanClayGate4PeriodicTreeGaugeCanonicalFreeBasisExact as F
import DASHI.Physics.YangMills.BalabanClayGate4FiniteCoordinateMatrixEquivalenceExact as M

Mass : Set
Mass = ℚ × ℚ

plus : Mass → Mass → Mass
plus (a , b) (c , d) = (a + c , b + d)

scale : ℚ → Bool → Mass → Mass
scale w false (a , b) = (w * a , w * b)
scale w true (a , b) = (w * b , w * a)

flip : Bool → Bool
flip false = true
flip true = false

record Choice (A : Set) : Set where
  constructor pick
  field
    chosen : A
    oddPosition : Bool
    rest : List A

open Choice

skip : ∀ {A} → A → Choice A → Choice A
skip x (pick y p ys) = pick y (flip p) (x ∷ ys)

mapChoices : ∀ {A} → A → List (Choice A) → List (Choice A)
mapChoices x [] = []
mapChoices x (c ∷ cs) = skip x c ∷ mapChoices x cs

choices : ∀ {A} → List A → List (Choice A)
choices [] = []
choices (x ∷ xs) = pick x false xs ∷ mapChoices x (choices xs)

foldChoices : ∀ {A} → (Choice A → Mass) → List (Choice A) → Mass
foldChoices f [] = (0ℚ , 0ℚ)
foldChoices f (c ∷ cs) = plus (f c) (foldChoices f cs)

-- Recurses on the original row vector. Each choice removes a column;
-- the parity increment is the number of preceding remaining columns.
-- On a square matrix starting from allFin, terminal paths are matchings.
matching : ∀ {n rows} → F.Vec (F.Vec ℚ n) rows → List (F.Fin n) → Mass
matching F.vnil [] = (1ℚ , 0ℚ)
matching F.vnil (_ ∷ _) = (0ℚ , 0ℚ)
matching (row F.v∷ rows) columns =
  foldChoices
    (λ c → scale (F.lookupVec row (chosen c)) (oddPosition c)
      (matching rows (rest c)))
    (choices columns)

channels : ∀ {n} → M.FiniteMatrix ℚ n → Mass
channels {n} a = matching a (F.allFin n)

unsigned signed : Mass → ℚ
unsigned (a , b) = a + b
signed (a , b) = a - b

permanent determinant : ∀ {n} → M.FiniteMatrix ℚ n → ℚ
permanent a = unsigned (channels a)
determinant a = signed (channels a)

unsignedPlus : ∀ a b c d →
  (a + c) + (b + d) ≡ (a + b) + (c + d)
unsignedPlus = Ring.solve-∀
signedPlus : ∀ a b c d →
  (a + c) - (b + d) ≡ (a - b) + (c - d)
signedPlus = Ring.solve-∀
unsignedScaleEven : ∀ w a b → w * a + w * b ≡ w * (a + b)
unsignedScaleEven = Ring.solve-∀
unsignedScaleOdd : ∀ w a b → w * b + w * a ≡ w * (a + b)
unsignedScaleOdd = Ring.solve-∀
signedScaleEven : ∀ w a b → w * a - w * b ≡ w * (a - b)
signedScaleEven = Ring.solve-∀
signedScaleOdd : ∀ w a b → w * b - w * a ≡ 0ℚ - w * (a - b)
signedScaleOdd = Ring.solve-∀

unsignedAdd : ∀ a b → unsigned (plus a b) ≡ unsigned a + unsigned b
unsignedAdd (a , b) (c , d) = unsignedPlus a b c d
signedAdd : ∀ a b → signed (plus a b) ≡ signed a + signed b
signedAdd (a , b) (c , d) = signedPlus a b c d
unsignedScale : ∀ w p m → unsigned (scale w p m) ≡ w * unsigned m
unsignedScale w false (a , b) = unsignedScaleEven w a b
unsignedScale w true (a , b) = unsignedScaleOdd w a b

orient : Bool → ℚ → ℚ
orient false x = x
orient true x = 0ℚ - x

signedScale : ∀ w p m → signed (scale w p m) ≡ orient p (w * signed m)
signedScale w false (a , b) = signedScaleEven w a b
signedScale w true (a , b) = signedScaleOdd w a b

-- Independent scalar recursions with the same column-removal enumeration.
sumChoices : ∀ {A} → (Choice A → ℚ) → List (Choice A) → ℚ
sumChoices f [] = 0ℚ
sumChoices f (c ∷ cs) = f c + sumChoices f cs

open import Relation.Binary.PropositionalEquality using (cong; cong₂; trans)

unsignedFold : ∀ {A} (f : Choice A → Mass) cs →
  unsigned (foldChoices f cs) ≡ sumChoices (λ c → unsigned (f c)) cs
unsignedFold f [] = refl
unsignedFold f (c ∷ cs) = trans (unsignedAdd (f c) (foldChoices f cs))
  (cong₂ _+_ refl (unsignedFold f cs))

signedFold : ∀ {A} (f : Choice A → Mass) cs →
  signed (foldChoices f cs) ≡ sumChoices (λ c → signed (f c)) cs
signedFold f [] = refl
signedFold f (c ∷ cs) = trans (signedAdd (f c) (foldChoices f cs))
  (cong₂ _+_ refl (signedFold f cs))

sumCong : ∀ {A} (f g : Choice A → ℚ) cs →
  (∀ c → f c ≡ g c) → sumChoices f cs ≡ sumChoices g cs
sumCong f g [] eq = refl
sumCong f g (c ∷ cs) eq = cong₂ _+_ (eq c) (sumCong f g cs eq)

applySign : Bool → Bool → ℚ → ℚ
applySign false p x = x
applySign true p x = orient p x

scalarMatching : ∀ {n rows} → Bool → F.Vec (F.Vec ℚ n) rows →
  List (F.Fin n) → ℚ
scalarMatching signedMode F.vnil [] = 1ℚ
scalarMatching signedMode F.vnil (_ ∷ _) = 0ℚ
scalarMatching signedMode (row F.v∷ rows) columns =
  sumChoices (λ c → applySign signedMode (oddPosition c)
    (F.lookupVec row (chosen c) * scalarMatching signedMode rows (rest c)))
    (choices columns)

-- The scalar/permutation enumeration bijection and cached subset
-- evaluator are separate acceptance gates. These exact homomorphism
-- lemmas are the consumer interface, not an arithmetic circuit lower bound.

unsignedCorrect : ∀ {n rows} (a : F.Vec (F.Vec ℚ n) rows) columns →
  unsigned (matching a columns) ≡ scalarMatching false a columns
unsignedCorrect F.vnil [] = refl
unsignedCorrect F.vnil (_ ∷ _) = refl
unsignedCorrect (row F.v∷ rows) columns =
  trans (unsignedFold _ (choices columns))
    (sumCong _ _ (choices columns) (λ c →
      trans (unsignedScale (F.lookupVec row (chosen c)) (oddPosition c)
        (matching rows (rest c)))
        (cong (F.lookupVec row (chosen c) *_) (unsignedCorrect rows (rest c)))))

signedCorrect : ∀ {n rows} (a : F.Vec (F.Vec ℚ n) rows) columns →
  signed (matching a columns) ≡ scalarMatching true a columns
signedCorrect F.vnil [] = refl
signedCorrect F.vnil (_ ∷ _) = refl
signedCorrect (row F.v∷ rows) columns =
  trans (signedFold _ (choices columns))
    (sumCong _ _ (choices columns) (λ c →
      trans (signedScale (F.lookupVec row (chosen c)) (oddPosition c)
        (matching rows (rest c)))
        (cong (λ x → orient (oddPosition c) (F.lookupVec row (chosen c) * x))
          (signedCorrect rows (rest c)))))

permanentScalar : ∀ {n} (a : M.FiniteMatrix ℚ n) →
  permanent a ≡ scalarMatching false a (F.allFin n)
permanentScalar a = unsignedCorrect a _

determinantScalar : ∀ {n} (a : M.FiniteMatrix ℚ n) →
  determinant a ≡ scalarMatching true a (F.allFin n)
determinantScalar a = signedCorrect a _
