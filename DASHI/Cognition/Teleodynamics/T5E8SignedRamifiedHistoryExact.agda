module DASHI.Cognition.Teleodynamics.T5E8SignedRamifiedHistoryExact where

-- Johl Brown / DASHI: original Fourier arbitrary-depth split plus original
-- Weierstrass marked support probe. Signed rechart changes carry, not the
-- underlying lattice. No separate ordered arithmetic on the adic field.

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Data.Integer using (ℤ; +_; -[1+_]; _+_; _*_)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Vec using (Vec; []; _∷_)
import Data.Fin.Base as Fin
open import Relation.Binary.PropositionalEquality using (cong; cong₂; sym; trans)
open import Data.Integer.Solver using (module +-*-Solver)
open +-*-Solver using (solve; con; _:+_; _:*_; _:=_)
open import DASHI.Algebra.Trit using (Trit; neg; zer; pos)
import DASHI.Analysis.GeometricFourierPackedAlgebraExact as A
import DASHI.Analysis.GeometricFourierRamifiedDigitInductionExact as R
import DASHI.Mathematics.NumberTheory.EisensteinSignedFutureReductionExact as Future
import DASHI.Cognition.Teleodynamics.T5E8RamifiedHistoryExact as H

-- 2 = -1 + lambda(2,3) in Smith coordinates; lambda(2,3)=(3,3).
carryUp carryDown : R.Pair → R.Pair
carryUp (x , y) = (x + (+ 2)) , (y + (+ 3))
carryDown (x , y) = (x + (-[1+ 1 ])) , (y + (-[1+ 2 ]))

cancelUp : ∀ p → carryDown (carryUp p) ≡ p
cancelUp (x , y) = cong₂ _,_
  (solve 1 (λ x → x :+ con (+ 2) :+ con (-[1+ 1 ]) := x) refl x)
  (solve 1 (λ y → y :+ con (+ 3) :+ con (-[1+ 2 ]) := y) refl y)

cancelDown : ∀ p → carryUp (carryDown p) ≡ p
cancelDown (x , y) = cong₂ _,_
  (solve 1 (λ x → x :+ con (-[1+ 1 ]) :+ con (+ 2) := x) refl x)
  (solve 1 (λ y → y :+ con (-[1+ 2 ]) :+ con (+ 3) := y) refl y)

signed : R.Digit × R.Pair → Trit × R.Pair
signed (Fin.zero , p) = zer , p
signed (Fin.suc Fin.zero , p) = pos , p
signed (Fin.suc (Fin.suc Fin.zero) , p) = neg , carryUp p

unsigned : Trit × R.Pair → R.Digit × R.Pair
unsigned (zer , p) = Fin.zero , p
unsigned (pos , p) = Fin.suc Fin.zero , p
unsigned (neg , p) = Fin.suc (Fin.suc Fin.zero) , carryDown p

signedLeft : ∀ p → unsigned (signed p) ≡ p
signedLeft (Fin.zero , p) = refl
signedLeft (Fin.suc Fin.zero , p) = refl
signedLeft (Fin.suc (Fin.suc Fin.zero) , p) rewrite cancelUp p = refl

signedRight : ∀ p → signed (unsigned p) ≡ p
signedRight (zer , p) = refl
signedRight (pos , p) = refl
signedRight (neg , p) rewrite cancelDown p = refl

signedSplit : R.Pair → Trit × R.Pair
signedSplit p = signed (R.split p)

signedValue : Trit → ℤ
signedValue zer = + 0
signedValue pos = + 1
signedValue neg = -[1+ 0 ]

signedReopen : Trit → R.Pair → R.Pair
signedReopen t (x , y) =
  (signedValue t + y) , (signedValue t + (+ 3) * A.sub y x)

unsignedReopen : ∀ t p → R.reopen (proj₁ (unsigned (t , p))) (proj₂ (unsigned (t , p))) ≡ signedReopen t p
unsignedReopen zer (x , y) = refl
unsignedReopen pos (x , y) = refl
unsignedReopen neg (x , y) = cong₂ _,_
  (solve 1 (λ y → con (+ 2) :+ (y :+ con (-[1+ 2 ])) := con (-[1+ 0 ]) :+ y) refl y)
  (solve 2 (λ x y →
    con (+ 2) :+ con (+ 3) :* ((y :+ con (-[1+ 2 ])) :+ con A.minusOne :* (x :+ con (-[1+ 1 ])))
    := con (-[1+ 0 ]) :+ con (+ 3) :* (y :+ con A.minusOne :* x)) refl x y)

reopenSignedSplit : ∀ p → signedReopen (proj₁ (signedSplit p)) (proj₂ (signedSplit p)) ≡ p
reopenSignedSplit p =
  trans (sym (unsignedReopen (proj₁ (signedSplit p)) (proj₂ (signedSplit p))))
    (trans (cong (λ q → R.reopen (proj₁ q) (proj₂ q)) (signedLeft (R.split p)))
      (R.reopenSplit p))

splitSignedReopen : ∀ t p → signedSplit (signedReopen t p) ≡ (t , p)
splitSignedReopen t p =
  trans (cong signedSplit (sym (unsignedReopen t p)))
    (trans (cong signed (R.splitReopen (proj₁ (unsigned (t , p))) (proj₂ (unsigned (t , p)))))
      (signedRight (t , p)))

decode : (n : Nat) → R.Pair → Vec Trit n × R.Pair
decode zero p = [] , p
decode (suc n) p =
  (proj₁ (signedSplit p) ∷ proj₁ (decode n (proj₂ (signedSplit p)))) ,
  proj₂ (decode n (proj₂ (signedSplit p)))

encode : ∀ {n} → Vec Trit n → R.Pair → R.Pair
encode [] tail = tail
encode (t ∷ ts) tail = signedReopen t (encode ts tail)

decodeEncode : ∀ {n} (ds : Vec Trit n) tail → decode n (encode ds tail) ≡ (ds , tail)
decodeEncode [] tail = refl
decodeEncode (t ∷ ts) tail rewrite splitSignedReopen t (encode ts tail)
  | decodeEncode ts tail = refl

encodeDecode : ∀ n p → encode (proj₁ (decode n p)) (proj₂ (decode n p)) ≡ p
encodeDecode zero p = refl
encodeDecode (suc n) p =
  trans (cong (signedReopen (proj₁ (signedSplit p))) (encodeDecode n (proj₂ (signedSplit p))))
    (reopenSignedSplit p)

stepAdd : ∀ t p q → signedReopen t (R.add p q) ≡ R.add (signedReopen t p) (R.lam q)
stepAdd t (x , y) (u , v) = cong₂ _,_
  (solve 3 (λ t y v → t :+ (y :+ v) := (t :+ y) :+ v) refl (signedValue t) y v)
  (solve 5 (λ t x y u v → t :+ con (+ 3) :* ((y :+ v) :+ con A.minusOne :* (x :+ u))
    := (t :+ con (+ 3) :* (y :+ con A.minusOne :* x)) :+ con (+ 3) :* (v :+ con A.minusOne :* u))
    refl (signedValue t) x y u v)

tailShift : ∀ {n} (ds : Vec Trit n) tail q →
  encode ds (R.add tail q) ≡ R.add (encode ds tail) (R.power n q)
tailShift [] tail q = refl
tailShift {suc n} (t ∷ ts) tail q =
  trans (cong (signedReopen t) (tailShift ts tail q)) (stepAdd t (encode ts tail) (R.power n q))

-- Marking the jth digit preserves the prefix; explicitly recover the new
-- tail and hence the next head. The native support decoder is the original.
mark : R.Pair
mark = (+ 1) , (+ 1)

markedTail : ∀ n p →
  decode n (R.add p (R.power n mark)) ≡
  (proj₁ (decode n p) , R.add (proj₂ (decode n p)) mark)
markedTail n p =
  trans (cong (decode n) (cong (λ x → R.add x (R.power n mark)) (sym (encodeDecode n p))))
    (trans (cong (decode n) (sym (tailShift (proj₁ (decode n p)) (proj₂ (decode n p)) mark)))
      (decodeEncode (proj₁ (decode n p)) (R.add (proj₂ (decode n p)) mark)))

-- On -1 and 0, +1 only changes head; on +1 it becomes -1 and
-- carries (2,3) into the next tail.
advanceTail : Trit → R.Pair → R.Pair
advanceTail pos = carryUp
advanceTail zer = λ p → p
advanceTail neg = λ p → p

advanceReopen : ∀ t p → R.add (signedReopen t p) mark ≡
  signedReopen (Future.advanceDigit t) (advanceTail t p)
advanceReopen neg (x , y) = cong₂ _,_
  (solve 1 (λ y → con (-[1+ 0 ]) :+ y :+ con (+ 1) := con (+ 0) :+ y) refl y)
  (solve 2 (λ x y → con (-[1+ 0 ]) :+ con (+ 3) :* (y :+ con A.minusOne :* x) :+ con (+ 1)
    := con (+ 0) :+ con (+ 3) :* (y :+ con A.minusOne :* x)) refl x y)
advanceReopen zer (x , y) = cong₂ _,_
  (solve 1 (λ y → con (+ 0) :+ y :+ con (+ 1) := con (+ 1) :+ y) refl y)
  (solve 2 (λ x y → con (+ 0) :+ con (+ 3) :* (y :+ con A.minusOne :* x) :+ con (+ 1)
    := con (+ 1) :+ con (+ 3) :* (y :+ con A.minusOne :* x)) refl x y)
advanceReopen pos (x , y) = cong₂ _,_
  (solve 1 (λ y → con (+ 1) :+ y :+ con (+ 1) := con (-[1+ 0 ]) :+ (y :+ con (+ 3))) refl y)
  (solve 2 (λ x y → con (+ 1) :+ con (+ 3) :* (y :+ con A.minusOne :* x) :+ con (+ 1)
    := con (-[1+ 0 ]) :+ con (+ 3) :* ((y :+ con (+ 3)) :+ con A.minusOne :* (x :+ con (+ 2)))) refl x y)

headAdvance : ∀ p →
  proj₁ (signedSplit (R.add p mark)) ≡ Future.advanceDigit (proj₁ (signedSplit p))
headAdvance p =
  trans (cong (λ q → proj₁ (signedSplit (R.add q mark))) (sym (reopenSignedSplit p)))
    (trans (cong (λ q → proj₁ (signedSplit q)) (advanceReopen (proj₁ (signedSplit p)) (proj₂ (signedSplit p))))
      (cong proj₁ (splitSignedReopen (Future.advanceDigit (proj₁ (signedSplit p)))
                                      (advanceTail (proj₁ (signedSplit p)) (proj₂ (signedSplit p))))))

atDepth : Nat → R.Pair → Trit
atDepth n p = proj₁ (signedSplit (proj₂ (decode n p)))

markedAdvance : ∀ n p → atDepth n (R.add p (R.power n mark)) ≡ Future.advanceDigit (atDepth n p)
markedAdvance n p =
  trans (cong (λ q → proj₁ (signedSplit (proj₂ q))) (markedTail n p))
    (headAdvance (proj₂ (decode n p)))

markedRecover : ∀ n p →
  Future.recover (Future.supportDigit (atDepth n p) ,
                  Future.supportDigit (atDepth n (R.add p (R.power n mark)))) ≡ atDepth n p
markedRecover n p rewrite markedAdvance n p = Future.probeRoundTrip (atDepth n p)

-- Apply signed digit histories to the actual four E8 Smith pairs.
decode4 : (n : Nat) → H.Lattice → H.Four (Vec Trit n × R.Pair)
decode4 n x = H.map4 (decode n) (H.toPairs x)

encode4 : ∀ {n} → H.Four (Vec Trit n × R.Pair) → H.Lattice
encode4 h = H.fromPairs (H.map4 (λ p → encode (proj₁ p) (proj₂ p)) h)

fourReadback : ∀ n p →
  H.map4 (λ q → encode (proj₁ q) (proj₂ q)) (H.map4 (decode n) p) ≡ p
fourReadback n (H.four a b c d)
  rewrite encodeDecode n a | encodeDecode n b | encodeDecode n c | encodeDecode n d = refl

readback : ∀ n x → encode4 (decode4 n x) ≡ x
readback n x = trans (cong H.fromPairs (fourReadback n (H.toPairs x))) (H.pairLeft x)
