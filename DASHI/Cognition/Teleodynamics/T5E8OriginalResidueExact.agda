module DASHI.Cognition.Teleodynamics.T5E8OriginalResidueExact where

-- Johl Brown / DASHI: original integer quotient U and actual first digit.
-- Reuse original Fourier Euclidean division, original E8 Trit quotient
-- and existing ramified history ideal theorem. Source-written only.

open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Integer using (ℤ; +_; _+_; _*_)
open import Data.Integer.DivMod using (_/ℕ_)
open import Data.Product using (Σ; _,_; proj₁; proj₂)
open import Data.Vec using ([]; _∷_)
import Data.Fin.Base as Fin
open import Relation.Binary.PropositionalEquality using (cong; cong₂; sym; trans)
open import Data.Integer.Solver using (module +-*-Solver)
open +-*-Solver using (solve; con; _:+_; _:*_; _:=_)
open import DASHI.Algebra.Trit using (Trit; zer; pos; neg)
import DASHI.Analysis.GeometricFourierRamifiedDigitInductionExact as R
import DASHI.Analysis.GeometricFourierTriangularQuotientExact as T
import DASHI.Cognition.Teleodynamics.T5E8DirectionalLatticeExact as E
import DASHI.Cognition.Teleodynamics.T5E8RamifiedHistoryExact as H
import DASHI.Cognition.Teleodynamics.ExceptionalE8Order3SameObjectSymplecticExact as U
import DASHI.Cognition.Teleodynamics.ExceptionalE6E8PluckerDualityExact as P

toTrit : R.Digit → Trit
toTrit Fin.zero = zer
toTrit (Fin.suc Fin.zero) = pos
toTrit (Fin.suc (Fin.suc Fin.zero)) = neg

toFin : Trit → R.Digit
toFin zer = Fin.zero
toFin pos = Fin.suc Fin.zero
toFin neg = Fin.suc (Fin.suc Fin.zero)

finLeft : (d : R.Digit) → toFin (toTrit d) ≡ d
finLeft Fin.zero = refl
finLeft (Fin.suc Fin.zero) = refl
finLeft (Fin.suc (Fin.suc Fin.zero)) = refl

res : ℤ → Trit
res x = toTrit (H.residue x)

residueAdd : ∀ x y →
  H.residue (x + y) ≡ H.residue (T.emb (H.residue x) + T.emb (H.residue y))
residueAdd x y =
  trans (cong H.residue (cong₂ _+_ (R.residueEquation x) (R.residueEquation y)))
    (trans (cong H.residue (solve 4 (λ a b q r →
       (a :+ q :* con (+ 3)) :+ (b :+ r :* con (+ 3))
       := (a :+ b) :+ con (+ 3) :* (q :+ r))
       refl (T.emb (H.residue x)) (T.emb (H.residue y)) (x /ℕ 3) (y /ℕ 3)))
      (H.residueCarry (T.emb (H.residue x) + T.emb (H.residue y)) ((x /ℕ 3) + (y /ℕ 3))))

finiteAdd : (a b : R.Digit) → res (T.emb a + T.emb b) ≡ toTrit a P.⊕ toTrit b
finiteAdd Fin.zero Fin.zero = refl
finiteAdd Fin.zero (Fin.suc Fin.zero) = refl
finiteAdd Fin.zero (Fin.suc (Fin.suc Fin.zero)) = refl
finiteAdd (Fin.suc Fin.zero) Fin.zero = refl
finiteAdd (Fin.suc Fin.zero) (Fin.suc Fin.zero) = refl
finiteAdd (Fin.suc Fin.zero) (Fin.suc (Fin.suc Fin.zero)) = refl
finiteAdd (Fin.suc (Fin.suc Fin.zero)) Fin.zero = refl
finiteAdd (Fin.suc (Fin.suc Fin.zero)) (Fin.suc Fin.zero) = refl
finiteAdd (Fin.suc (Fin.suc Fin.zero)) (Fin.suc (Fin.suc Fin.zero)) = refl

resAdd : ∀ x y → res (x + y) ≡ res x P.⊕ res y
resAdd x y = trans (cong toTrit (residueAdd x y)) (finiteAdd (H.residue x) (H.residue y))

doubleTrit : ∀ a → a P.⊕ a ≡ P.neg3 a
doubleTrit zer = refl
doubleTrit pos = refl
doubleTrit neg = refl

resDouble : ∀ x → res ((+ 2) * x) ≡ P.neg3 (res x)
resDouble x = trans (cong res (solve 1 (λ x → con (+ 2) :* x := x :+ x) refl x))
  (trans (resAdd x x) (doubleTrit (res x)))

res4 : H.V4 ℤ → P.Symplectic4
res4 (H.v4 a b c d) = P.s4 (res a) (res b) (res c) (res d)

convert : H.V4 R.Digit → P.Symplectic4
convert (H.v4 a b c d) = P.s4 (toTrit a) (toTrit b) (toTrit c) (toTrit d)

convertRes : ∀ x → convert (H.residue4 x) ≡ res4 x
convertRes (H.v4 a b c d) = refl

mod3 : H.Lattice → U.E8SimpleRootMod3
mod3 (E.v8 a b c d e f g h) = U.e8m3 (res a) (res b) (res c) (res d) (res e) (res f) (res g) (res h)

originalQuotient : H.Lattice → P.Symplectic4
originalQuotient x = U.e8Order3Quotient (mod3 x)

qMap : P.Symplectic4 → P.Symplectic4
qMap (P.s4 a b c d) = P.s4
  (a P.⊕ (P.neg3 b))
  ((P.neg3 c) P.⊕ (P.neg3 d))
  ((((P.neg3 a) P.⊕ (P.neg3 b)) P.⊕ (P.neg3 c)) P.⊕ d)
  (b P.⊕ d)

qInverse : P.Symplectic4 → P.Symplectic4
qInverse (P.s4 a b c d) = P.s4
  ((b P.⊕ (P.neg3 c)) P.⊕ (P.neg3 d))
  ((((P.neg3 a) P.⊕ b) P.⊕ (P.neg3 c)) P.⊕ (P.neg3 d))
  (((P.neg3 a) P.⊕ (P.neg3 c)) P.⊕ d)
  (((a P.⊕ (P.neg3 b)) P.⊕ c) P.⊕ (P.neg3 d))

qLeft : (x : P.Symplectic4) → qInverse (qMap x) ≡ x
qLeft (P.s4 zer zer zer zer) = refl
qLeft (P.s4 pos zer zer zer) = refl
qLeft (P.s4 neg zer zer zer) = refl
qLeft (P.s4 zer pos zer zer) = refl
qLeft (P.s4 pos pos zer zer) = refl
qLeft (P.s4 neg pos zer zer) = refl
qLeft (P.s4 zer neg zer zer) = refl
qLeft (P.s4 pos neg zer zer) = refl
qLeft (P.s4 neg neg zer zer) = refl
qLeft (P.s4 zer zer pos zer) = refl
qLeft (P.s4 pos zer pos zer) = refl
qLeft (P.s4 neg zer pos zer) = refl
qLeft (P.s4 zer pos pos zer) = refl
qLeft (P.s4 pos pos pos zer) = refl
qLeft (P.s4 neg pos pos zer) = refl
qLeft (P.s4 zer neg pos zer) = refl
qLeft (P.s4 pos neg pos zer) = refl
qLeft (P.s4 neg neg pos zer) = refl
qLeft (P.s4 zer zer neg zer) = refl
qLeft (P.s4 pos zer neg zer) = refl
qLeft (P.s4 neg zer neg zer) = refl
qLeft (P.s4 zer pos neg zer) = refl
qLeft (P.s4 pos pos neg zer) = refl
qLeft (P.s4 neg pos neg zer) = refl
qLeft (P.s4 zer neg neg zer) = refl
qLeft (P.s4 pos neg neg zer) = refl
qLeft (P.s4 neg neg neg zer) = refl
qLeft (P.s4 zer zer zer pos) = refl
qLeft (P.s4 pos zer zer pos) = refl
qLeft (P.s4 neg zer zer pos) = refl
qLeft (P.s4 zer pos zer pos) = refl
qLeft (P.s4 pos pos zer pos) = refl
qLeft (P.s4 neg pos zer pos) = refl
qLeft (P.s4 zer neg zer pos) = refl
qLeft (P.s4 pos neg zer pos) = refl
qLeft (P.s4 neg neg zer pos) = refl
qLeft (P.s4 zer zer pos pos) = refl
qLeft (P.s4 pos zer pos pos) = refl
qLeft (P.s4 neg zer pos pos) = refl
qLeft (P.s4 zer pos pos pos) = refl
qLeft (P.s4 pos pos pos pos) = refl
qLeft (P.s4 neg pos pos pos) = refl
qLeft (P.s4 zer neg pos pos) = refl
qLeft (P.s4 pos neg pos pos) = refl
qLeft (P.s4 neg neg pos pos) = refl
qLeft (P.s4 zer zer neg pos) = refl
qLeft (P.s4 pos zer neg pos) = refl
qLeft (P.s4 neg zer neg pos) = refl
qLeft (P.s4 zer pos neg pos) = refl
qLeft (P.s4 pos pos neg pos) = refl
qLeft (P.s4 neg pos neg pos) = refl
qLeft (P.s4 zer neg neg pos) = refl
qLeft (P.s4 pos neg neg pos) = refl
qLeft (P.s4 neg neg neg pos) = refl
qLeft (P.s4 zer zer zer neg) = refl
qLeft (P.s4 pos zer zer neg) = refl
qLeft (P.s4 neg zer zer neg) = refl
qLeft (P.s4 zer pos zer neg) = refl
qLeft (P.s4 pos pos zer neg) = refl
qLeft (P.s4 neg pos zer neg) = refl
qLeft (P.s4 zer neg zer neg) = refl
qLeft (P.s4 pos neg zer neg) = refl
qLeft (P.s4 neg neg zer neg) = refl
qLeft (P.s4 zer zer pos neg) = refl
qLeft (P.s4 pos zer pos neg) = refl
qLeft (P.s4 neg zer pos neg) = refl
qLeft (P.s4 zer pos pos neg) = refl
qLeft (P.s4 pos pos pos neg) = refl
qLeft (P.s4 neg pos pos neg) = refl
qLeft (P.s4 zer neg pos neg) = refl
qLeft (P.s4 pos neg pos neg) = refl
qLeft (P.s4 neg neg pos neg) = refl
qLeft (P.s4 zer zer neg neg) = refl
qLeft (P.s4 pos zer neg neg) = refl
qLeft (P.s4 neg zer neg neg) = refl
qLeft (P.s4 zer pos neg neg) = refl
qLeft (P.s4 pos pos neg neg) = refl
qLeft (P.s4 neg pos neg neg) = refl
qLeft (P.s4 zer neg neg neg) = refl
qLeft (P.s4 pos neg neg neg) = refl
qLeft (P.s4 neg neg neg neg) = refl

qRight : (x : P.Symplectic4) → qMap (qInverse x) ≡ x
qRight (P.s4 zer zer zer zer) = refl
qRight (P.s4 pos zer zer zer) = refl
qRight (P.s4 neg zer zer zer) = refl
qRight (P.s4 zer pos zer zer) = refl
qRight (P.s4 pos pos zer zer) = refl
qRight (P.s4 neg pos zer zer) = refl
qRight (P.s4 zer neg zer zer) = refl
qRight (P.s4 pos neg zer zer) = refl
qRight (P.s4 neg neg zer zer) = refl
qRight (P.s4 zer zer pos zer) = refl
qRight (P.s4 pos zer pos zer) = refl
qRight (P.s4 neg zer pos zer) = refl
qRight (P.s4 zer pos pos zer) = refl
qRight (P.s4 pos pos pos zer) = refl
qRight (P.s4 neg pos pos zer) = refl
qRight (P.s4 zer neg pos zer) = refl
qRight (P.s4 pos neg pos zer) = refl
qRight (P.s4 neg neg pos zer) = refl
qRight (P.s4 zer zer neg zer) = refl
qRight (P.s4 pos zer neg zer) = refl
qRight (P.s4 neg zer neg zer) = refl
qRight (P.s4 zer pos neg zer) = refl
qRight (P.s4 pos pos neg zer) = refl
qRight (P.s4 neg pos neg zer) = refl
qRight (P.s4 zer neg neg zer) = refl
qRight (P.s4 pos neg neg zer) = refl
qRight (P.s4 neg neg neg zer) = refl
qRight (P.s4 zer zer zer pos) = refl
qRight (P.s4 pos zer zer pos) = refl
qRight (P.s4 neg zer zer pos) = refl
qRight (P.s4 zer pos zer pos) = refl
qRight (P.s4 pos pos zer pos) = refl
qRight (P.s4 neg pos zer pos) = refl
qRight (P.s4 zer neg zer pos) = refl
qRight (P.s4 pos neg zer pos) = refl
qRight (P.s4 neg neg zer pos) = refl
qRight (P.s4 zer zer pos pos) = refl
qRight (P.s4 pos zer pos pos) = refl
qRight (P.s4 neg zer pos pos) = refl
qRight (P.s4 zer pos pos pos) = refl
qRight (P.s4 pos pos pos pos) = refl
qRight (P.s4 neg pos pos pos) = refl
qRight (P.s4 zer neg pos pos) = refl
qRight (P.s4 pos neg pos pos) = refl
qRight (P.s4 neg neg pos pos) = refl
qRight (P.s4 zer zer neg pos) = refl
qRight (P.s4 pos zer neg pos) = refl
qRight (P.s4 neg zer neg pos) = refl
qRight (P.s4 zer pos neg pos) = refl
qRight (P.s4 pos pos neg pos) = refl
qRight (P.s4 neg pos neg pos) = refl
qRight (P.s4 zer neg neg pos) = refl
qRight (P.s4 pos neg neg pos) = refl
qRight (P.s4 neg neg neg pos) = refl
qRight (P.s4 zer zer zer neg) = refl
qRight (P.s4 pos zer zer neg) = refl
qRight (P.s4 neg zer zer neg) = refl
qRight (P.s4 zer pos zer neg) = refl
qRight (P.s4 pos pos zer neg) = refl
qRight (P.s4 neg pos zer neg) = refl
qRight (P.s4 zer neg zer neg) = refl
qRight (P.s4 pos neg zer neg) = refl
qRight (P.s4 neg neg zer neg) = refl
qRight (P.s4 zer zer pos neg) = refl
qRight (P.s4 pos zer pos neg) = refl
qRight (P.s4 neg zer pos neg) = refl
qRight (P.s4 zer pos pos neg) = refl
qRight (P.s4 pos pos pos neg) = refl
qRight (P.s4 neg pos pos neg) = refl
qRight (P.s4 zer neg pos neg) = refl
qRight (P.s4 pos neg pos neg) = refl
qRight (P.s4 neg neg pos neg) = refl
qRight (P.s4 zer zer neg neg) = refl
qRight (P.s4 pos zer neg neg) = refl
qRight (P.s4 neg zer neg neg) = refl
qRight (P.s4 zer pos neg neg) = refl
qRight (P.s4 pos pos neg neg) = refl
qRight (P.s4 neg pos neg neg) = refl
qRight (P.s4 zer neg neg neg) = refl
qRight (P.s4 pos neg neg neg) = refl
qRight (P.s4 neg neg neg neg) = refl

qInjective : ∀ x y → qMap x ≡ qMap y → x ≡ y
qInjective x y p = trans (sym (qLeft x)) (trans (cong qInverse p) (qLeft y))

uRes0 : ∀ (a b c d e f g h : ℤ) → res (((a + ((+ 2) * b)) + f) + h) ≡ (((res a P.⊕ P.neg3 (res b)) P.⊕ res f) P.⊕ res h)
uRes0 a b c d e f g h rewrite resAdd ((a + ((+ 2) * b)) + f) h | resAdd (a + ((+ 2) * b)) f | resAdd a ((+ 2) * b) | resDouble b = refl

uRes1 : ∀ (a b c d e f g h : ℤ) → res ((((((+ 2) * c) + ((+ 2) * d)) + e) + ((+ 2) * f)) + g) ≡ ((((P.neg3 (res c) P.⊕ P.neg3 (res d)) P.⊕ res e) P.⊕ P.neg3 (res f)) P.⊕ res g)
uRes1 a b c d e f g h rewrite resAdd (((((+ 2) * c) + ((+ 2) * d)) + e) + ((+ 2) * f)) g | resAdd ((((+ 2) * c) + ((+ 2) * d)) + e) ((+ 2) * f) | resAdd (((+ 2) * c) + ((+ 2) * d)) e | resAdd ((+ 2) * c) ((+ 2) * d) | resDouble c | resDouble d | resDouble f = refl

uRes2 : ∀ (a b c d e f g h : ℤ) → res ((((((+ 2) * a) + ((+ 2) * b)) + ((+ 2) * c)) + d) + f) ≡ ((((P.neg3 (res a) P.⊕ P.neg3 (res b)) P.⊕ P.neg3 (res c)) P.⊕ res d) P.⊕ res f)
uRes2 a b c d e f g h rewrite resAdd (((((+ 2) * a) + ((+ 2) * b)) + ((+ 2) * c)) + d) f | resAdd ((((+ 2) * a) + ((+ 2) * b)) + ((+ 2) * c)) d | resAdd (((+ 2) * a) + ((+ 2) * b)) ((+ 2) * c) | resAdd ((+ 2) * a) ((+ 2) * b) | resDouble a | resDouble b | resDouble c = refl

uRes3 : ∀ (a b c d e f g h : ℤ) → res ((b + d) + e) ≡ ((res b P.⊕ res d) P.⊕ res e)
uRes3 a b c d e f g h rewrite resAdd (b + d) e | resAdd b d = refl

uRes : (x : H.Lattice) → res4 (H.originalU x) ≡ originalQuotient x
uRes (E.v8 a b c d e f g h) rewrite uRes0 a b c d e f g h | uRes1 a b c d e f g h | uRes2 a b c d e f g h | uRes3 a b c d e f g h = refl

qRes0 : ∀ (a b c d : ℤ) → res (a + ((+ 2) * b)) ≡ (res a P.⊕ P.neg3 (res b))
qRes0 a b c d rewrite resAdd a ((+ 2) * b) | resDouble b = refl

qRes1 : ∀ (a b c d : ℤ) → res (((+ 2) * c) + ((+ 2) * d)) ≡ (P.neg3 (res c) P.⊕ P.neg3 (res d))
qRes1 a b c d rewrite resAdd ((+ 2) * c) ((+ 2) * d) | resDouble c | resDouble d = refl

qRes2 : ∀ (a b c d : ℤ) → res (((((+ 2) * a) + ((+ 2) * b)) + ((+ 2) * c)) + d) ≡ (((P.neg3 (res a) P.⊕ P.neg3 (res b)) P.⊕ P.neg3 (res c)) P.⊕ res d)
qRes2 a b c d rewrite resAdd ((((+ 2) * a) + ((+ 2) * b)) + ((+ 2) * c)) d | resAdd (((+ 2) * a) + ((+ 2) * b)) ((+ 2) * c) | resAdd ((+ 2) * a) ((+ 2) * b) | resDouble a | resDouble b | resDouble c = refl

qRes3 : ∀ (a b c d : ℤ) → res (b + d) ≡ (res b P.⊕ res d)
qRes3 a b c d rewrite resAdd b d = refl

qRes : (x : H.V4 ℤ) → res4 (H.quotientQ x) ≡ qMap (res4 x)
qRes (H.v4 a b c d) rewrite qRes0 a b c d | qRes1 a b c d | qRes2 a b c d | qRes3 a b c d = refl


firstLayer : H.Lattice → P.Symplectic4
firstLayer x = res4 (H.secondCoordinates (H.smith x))

originalSquare : (x : H.Lattice) → originalQuotient x ≡ qMap (firstLayer x)
originalSquare x = trans (sym (uRes x))
  (trans (sym (convertRes (H.originalU x)))
    (trans (cong convert (H.originalResidueSquare x))
      (trans (convertRes (H.quotientQ (H.secondCoordinates (H.smith x))))
        (qRes (H.secondCoordinates (H.smith x))))))

firstRead : H.Digits 1 → P.Symplectic4
firstRead (H.four (a ∷ []) (b ∷ []) (c ∷ []) (d ∷ [])) =
  P.s4 (toTrit a) (toTrit b) (toTrit c) (toTrit d)

firstWrite : P.Symplectic4 → H.Digits 1
firstWrite (P.s4 a b c d) = H.four (toFin a ∷ []) (toFin b ∷ []) (toFin c ∷ []) (toFin d ∷ [])

firstLeft : (x : H.Digits 1) → firstWrite (firstRead x) ≡ x
firstLeft (H.four (a ∷ []) (b ∷ []) (c ∷ []) (d ∷ []))
  rewrite finLeft a | finLeft b | finLeft c | finLeft d = refl

firstMatchSmith : (x : H.Lattice) →
  firstRead (H.map4 (R.digits 1) (H.split4 x)) ≡ res4 (H.secondCoordinates x)
firstMatchSmith (E.v8 a b c d e f g h) = refl

firstMatch : (x : H.Lattice) → firstRead (H.digits4 1 x) ≡ firstLayer x
firstMatch x = firstMatchSmith (H.smith x)

firstEqual : ∀ x y → originalQuotient x ≡ originalQuotient y → H.digits4 1 x ≡ H.digits4 1 y
firstEqual x y p =
  trans (sym (firstLeft (H.digits4 1 x)))
    (trans (cong firstWrite
      (trans (firstMatch x)
        (trans (qInjective (firstLayer x) (firstLayer y)
          (trans (sym (originalSquare x)) (trans p (originalSquare y))))
          (sym (firstMatch y)))))
      (firstLeft (H.digits4 1 y)))

firstDescends : ∀ x y → H.digits4 1 x ≡ H.digits4 1 y → originalQuotient x ≡ originalQuotient y
firstDescends x y p = trans (originalSquare x)
  (trans (cong qMap (trans (sym (firstMatch x)) (trans (cong firstRead p) (firstMatch y))))
    (sym (originalSquare y)))

-- Both directions for actual original U, not just the digit model.
originalKernelWitness : ∀ x y → originalQuotient x ≡ originalQuotient y →
  Σ H.Lattice (λ z → H.addZ x (H.powerD 1 z) ≡ y)
originalKernelWitness x y p =
  H.fromPairs (H.tailWitness 1 x y) , H.originalIdealWitness 1 x y (firstEqual x y p)

originalKernelInvariant : ∀ x z →
  originalQuotient (H.addZ x (H.powerD 1 z)) ≡ originalQuotient x
originalKernelInvariant x z =
  firstDescends (H.addZ x (H.powerD 1 z)) x (H.originalIdealInvariant 1 x z)
