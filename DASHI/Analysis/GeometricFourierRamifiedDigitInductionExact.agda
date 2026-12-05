module DASHI.Analysis.GeometricFourierRamifiedDigitInductionExact where

-- Original EisensteinNineCRTPhaseMaxCutExact Smith coordinates:
-- (x,y)=(a,a+b), lambda=(1,0). Work over integer lifts before
-- reducing by the finite period lattice; the digit one is (1,1).
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Data.Integer using (ℤ; +_; -[1+_]; _+_; _*_)
open import Data.Integer.DivMod using (_/ℕ_; _%ℕ_; n%ℕd<d; a≡a%ℕn+[a/ℕn]*n)
open import Data.Fin.Base using (Fin; fromℕ<)
import Data.Fin.Properties as FP
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Vec using (Vec; []; _∷_)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; sym; trans)
open import Data.Integer.Solver using (module +-*-Solver)
open +-*-Solver using (solve; con; _:+_; _:*_; _:=_)
import DASHI.Analysis.GeometricFourierPackedAlgebraExact as A
import DASHI.Analysis.GeometricFourierTriangularQuotientExact as T

Pair : Set
Pair = ℤ × ℤ

Digit : Set
Digit = Fin 3

three : ℤ
three = + 3

add : Pair → Pair → Pair
add (x , y) (u , v) = (x + u) , (y + v)

lam : Pair → Pair
lam (x , y) = y , three * A.sub y x

reopen : Digit → Pair → Pair
reopen t (x , y) = (T.emb t + y) , (T.emb t + three * A.sub y x)

split : Pair → Digit × Pair
split (x , y) = t , (A.sub (A.sub x (T.emb t)) (y /ℕ 3) , A.sub x (T.emb t))
  where
  t = fromℕ< (n%ℕd<d y 3)

residueEquation : ∀ y →
  y ≡ T.emb (fromℕ< (n%ℕd<d y 3)) + (y /ℕ 3) * three
residueEquation y =
  trans (a≡a%ℕn+[a/ℕn]*n y 3)
    (cong (λ r → (+ r) + (y /ℕ 3) * three)
      (sym (FP.toℕ-fromℕ< (n%ℕd<d y 3))))

reopenSplit : ∀ p → reopen (proj₁ (split p)) (proj₂ (split p)) ≡ p
reopenSplit (x , y) =
  cong₂ _,_
    (solve 2 (λ t x → t :+ (x :+ con A.minusOne :* t) := x)
      refl (T.emb (proj₁ (split (x , y)))) x)
    (trans
      (solve 3 (λ t x q →
        t :+ con three :* ((x :+ con A.minusOne :* t) :+
          con A.minusOne :* ((x :+ con A.minusOne :* t) :+ con A.minusOne :* q))
        := t :+ q :* con three)
        refl (T.emb (proj₁ (split (x , y)))) x (y /ℕ 3))
      (sym (residueEquation y)))

splitReopen : ∀ t p → split (reopen t p) ≡ (t , p)
splitReopen t (x , y) = cong₂ _,_ te (cong₂ _,_ xe ye)
  where
  Y = T.emb t + three * A.sub y x
  X = T.emb t + y
  t′ = proj₁ (split (X , Y))
  q = Y /ℕ 3
  Yeq : T.emb t′ + q * three ≡ T.emb t + A.sub y x * three
  Yeq = trans (sym (residueEquation Y))
    (solve 3 (λ t y x →
      t :+ con three :* (y :+ con A.minusOne :* x)
      := t :+ (y :+ con A.minusOne :* x) :* con three)
      refl (T.emb t) y x)
  te : t′ ≡ t
  te = T.commonResidue 2 t′ t q (A.sub y x) Yeq
  qe : q ≡ A.sub y x
  qe = T.commonQuotient 2 t q (A.sub y x)
    (trans (cong (λ v → T.emb v + q * three) (sym te)) Yeq)
  ye : A.sub X (T.emb t′) ≡ y
  ye = trans (cong (λ v → A.sub X (T.emb v)) te)
    (solve 2 (λ t y → (t :+ y) :+ con A.minusOne :* t := y)
      refl (T.emb t) y)
  xe : A.sub (A.sub X (T.emb t′)) q ≡ x
  xe = trans (cong₂ A.sub ye qe)
    (solve 2 (λ y x → y :+ con A.minusOne :* (y :+ con A.minusOne :* x) := x)
      refl y x)

-- A finite digit sequence and its arbitrary integer tail are a complete
-- bidirectional chart at every depth. No loss of the relative fine tail.
decode : (n : Nat) → Pair → Vec Digit n × Pair
decode zero p = [] , p
decode (suc n) p with split p
... | t , q with decode n q
... | ds , tail = (t ∷ ds) , tail

encode : ∀ {n} → Vec Digit n → Pair → Pair
encode [] tail = tail
encode (t ∷ ds) tail = reopen t (encode ds tail)

decodeEncode : ∀ {n} (ds : Vec Digit n) tail →
  decode n (encode ds tail) ≡ (ds , tail)
decodeEncode [] tail = refl
decodeEncode (t ∷ ds) tail rewrite splitReopen t (encode ds tail)
  | decodeEncode ds tail = refl

encodeDecode : ∀ n p → encode (proj₁ (decode n p)) (proj₂ (decode n p)) ≡ p
encodeDecode zero p = refl
encodeDecode (suc n) p with split p in eq
... | t , q with decode n q in eq′
... | ds , tail =
  trans (cong (reopen t) recursive)
    (trans (cong (λ v → reopen (proj₁ v) (proj₂ v)) (sym eq)) (reopenSplit p))
  where
  recursive : encode ds tail ≡ q
  recursive = trans (cong (λ v → encode (proj₁ v) (proj₂ v)) (sym eq′))
                    (encodeDecode n q)

power : Nat → Pair → Pair
power zero p = p
power (suc n) p = lam (power n p)

-- Translating the fine tail changes only the lambda^n component.
stepAdd : ∀ t p q → reopen t (add p q) ≡ add (reopen t p) (lam q)
stepAdd t (x , y) (u , v) = cong₂ _,_
  (solve 3 (λ t y v → t :+ (y :+ v) := (t :+ y) :+ v)
    refl (T.emb t) y v)
  (solve 5 (λ t x y u v →
    t :+ con three :* ((y :+ v) :+ con A.minusOne :* (x :+ u))
    := (t :+ con three :* (y :+ con A.minusOne :* x)) :+
        con three :* (v :+ con A.minusOne :* u))
    refl (T.emb t) x y u v)

tailShift : ∀ {n} (ds : Vec Digit n) tail q →
  encode ds (add tail q) ≡ add (encode ds tail) (power n q)
tailShift [] tail q = refl
tailShift (t ∷ ds) tail q =
  trans (cong (reopen t) (tailShift ds tail q))
    (stepAdd t (encode ds tail) (power _ q))

digits : (n : Nat) → Pair → Vec Digit n
digits n p = proj₁ (decode n p)

-- Arbitrary depth lift invariance, with explicit lambda^n witness.
digitsInvariant : ∀ n p q → digits n (add p (power n q)) ≡ digits n p
digitsInvariant n p q =
  trans
    (cong (digits n) (cong (λ v → add v (power n q)) (sym (encodeDecode n p))))
    (trans
      (cong (digits n) (sym (tailShift (digits n p) (proj₂ (decode n p)) q)))
      (cong proj₁ (decodeEncode (digits n p) (add (proj₂ (decode n p)) q))))

-- Literal powers of the original lambda matrix, no change of group law.

power1 : ∀ x y → power 1 (x , y) ≡ ((+ 0) * x + (+ 1) * y , (-[1+ 2 ]) * x + (+ 3) * y)
power1 x y =
  (cong₂ _,_
    (solve 2 (λ x y → y := ((con (+ 0)) :* x :+ (con (+ 1)) :* y)) refl x y)
    (solve 2 (λ x y → con three :* (y :+ con A.minusOne :* x) := ((con (-[1+ 2 ])) :* x :+ (con (+ 3)) :* y)) refl x y))

power2 : ∀ x y → power 2 (x , y) ≡ ((-[1+ 2 ]) * x + (+ 3) * y , (-[1+ 8 ]) * x + (+ 6) * y)
power2 x y =
  trans (cong lam (power1 x y)) (cong₂ _,_
    (solve 2 (λ x y → ((con (-[1+ 2 ])) :* x :+ (con (+ 3)) :* y) := ((con (-[1+ 2 ])) :* x :+ (con (+ 3)) :* y)) refl x y)
    (solve 2 (λ x y → con three :* (((con (-[1+ 2 ])) :* x :+ (con (+ 3)) :* y) :+ con A.minusOne :* ((con (+ 0)) :* x :+ (con (+ 1)) :* y)) := ((con (-[1+ 8 ])) :* x :+ (con (+ 6)) :* y)) refl x y))

power3 : ∀ x y → power 3 (x , y) ≡ ((-[1+ 8 ]) * x + (+ 6) * y , (-[1+ 17 ]) * x + (+ 9) * y)
power3 x y =
  trans (cong lam (power2 x y)) (cong₂ _,_
    (solve 2 (λ x y → ((con (-[1+ 8 ])) :* x :+ (con (+ 6)) :* y) := ((con (-[1+ 8 ])) :* x :+ (con (+ 6)) :* y)) refl x y)
    (solve 2 (λ x y → con three :* (((con (-[1+ 8 ])) :* x :+ (con (+ 6)) :* y) :+ con A.minusOne :* ((con (-[1+ 2 ])) :* x :+ (con (+ 3)) :* y)) := ((con (-[1+ 17 ])) :* x :+ (con (+ 9)) :* y)) refl x y))

power4 : ∀ x y → power 4 (x , y) ≡ ((-[1+ 17 ]) * x + (+ 9) * y , (-[1+ 26 ]) * x + (+ 9) * y)
power4 x y =
  trans (cong lam (power3 x y)) (cong₂ _,_
    (solve 2 (λ x y → ((con (-[1+ 17 ])) :* x :+ (con (+ 9)) :* y) := ((con (-[1+ 17 ])) :* x :+ (con (+ 9)) :* y)) refl x y)
    (solve 2 (λ x y → con three :* (((con (-[1+ 17 ])) :* x :+ (con (+ 9)) :* y) :+ con A.minusOne :* ((con (-[1+ 8 ])) :* x :+ (con (+ 6)) :* y)) := ((con (-[1+ 26 ])) :* x :+ (con (+ 9)) :* y)) refl x y))

power5 : ∀ x y → power 5 (x , y) ≡ ((-[1+ 26 ]) * x + (+ 9) * y , (-[1+ 26 ]) * x + (+ 0) * y)
power5 x y =
  trans (cong lam (power4 x y)) (cong₂ _,_
    (solve 2 (λ x y → ((con (-[1+ 26 ])) :* x :+ (con (+ 9)) :* y) := ((con (-[1+ 26 ])) :* x :+ (con (+ 9)) :* y)) refl x y)
    (solve 2 (λ x y → con three :* (((con (-[1+ 26 ])) :* x :+ (con (+ 9)) :* y) :+ con A.minusOne :* ((con (-[1+ 17 ])) :* x :+ (con (+ 9)) :* y)) := ((con (-[1+ 26 ])) :* x :+ (con (+ 0)) :* y)) refl x y))

power6 : ∀ x y → power 6 (x , y) ≡ ((-[1+ 26 ]) * x + (+ 0) * y , (+ 0) * x + (-[1+ 26 ]) * y)
power6 x y =
  trans (cong lam (power5 x y)) (cong₂ _,_
    (solve 2 (λ x y → ((con (-[1+ 26 ])) :* x :+ (con (+ 0)) :* y) := ((con (-[1+ 26 ])) :* x :+ (con (+ 0)) :* y)) refl x y)
    (solve 2 (λ x y → con three :* (((con (-[1+ 26 ])) :* x :+ (con (+ 0)) :* y) :+ con A.minusOne :* ((con (-[1+ 26 ])) :* x :+ (con (+ 9)) :* y)) := ((con (+ 0)) :* x :+ (con (-[1+ 26 ])) :* y)) refl x y))

power7 : ∀ x y → power 7 (x , y) ≡ ((+ 0) * x + (-[1+ 26 ]) * y , (+ 81) * x + (-[1+ 80 ]) * y)
power7 x y =
  trans (cong lam (power6 x y)) (cong₂ _,_
    (solve 2 (λ x y → ((con (+ 0)) :* x :+ (con (-[1+ 26 ])) :* y) := ((con (+ 0)) :* x :+ (con (-[1+ 26 ])) :* y)) refl x y)
    (solve 2 (λ x y → con three :* (((con (+ 0)) :* x :+ (con (-[1+ 26 ])) :* y) :+ con A.minusOne :* ((con (-[1+ 26 ])) :* x :+ (con (+ 0)) :* y)) := ((con (+ 81)) :* x :+ (con (-[1+ 80 ])) :* y)) refl x y))

power8 : ∀ x y → power 8 (x , y) ≡ ((+ 81) * x + (-[1+ 80 ]) * y , (+ 243) * x + (-[1+ 161 ]) * y)
power8 x y =
  trans (cong lam (power7 x y)) (cong₂ _,_
    (solve 2 (λ x y → ((con (+ 81)) :* x :+ (con (-[1+ 80 ])) :* y) := ((con (+ 81)) :* x :+ (con (-[1+ 80 ])) :* y)) refl x y)
    (solve 2 (λ x y → con three :* (((con (+ 81)) :* x :+ (con (-[1+ 80 ])) :* y) :+ con A.minusOne :* ((con (+ 0)) :* x :+ (con (-[1+ 26 ])) :* y)) := ((con (+ 243)) :* x :+ (con (-[1+ 161 ])) :* y)) refl x y))

power9 : ∀ x y → power 9 (x , y) ≡ ((+ 243) * x + (-[1+ 161 ]) * y , (+ 486) * x + (-[1+ 242 ]) * y)
power9 x y =
  trans (cong lam (power8 x y)) (cong₂ _,_
    (solve 2 (λ x y → ((con (+ 243)) :* x :+ (con (-[1+ 161 ])) :* y) := ((con (+ 243)) :* x :+ (con (-[1+ 161 ])) :* y)) refl x y)
    (solve 2 (λ x y → con three :* (((con (+ 243)) :* x :+ (con (-[1+ 161 ])) :* y) :+ con A.minusOne :* ((con (+ 81)) :* x :+ (con (-[1+ 80 ])) :* y)) := ((con (+ 486)) :* x :+ (con (-[1+ 242 ])) :* y)) refl x y))

-- Rectangular Smith periods at depth 9 and the stronger depth-8
-- period used when the shader chooses a normalized division lift.
period9 : ∀ a b → power 9 ((-[1+ 0 ]) * a + (+ 2) * b , (-[1+ 1 ]) * a + (+ 3) * b)
  ≡ ((+ 81) * a , (+ 243) * b)
period9 a b = trans (power9 _ _)
  (cong₂ _,_
    (solve 2 (λ a b → con (+ 243) :* (con (-[1+ 0 ]) :* a :+ con (+ 2) :* b) :+
      con (-[1+ 161 ]) :* (con (-[1+ 1 ]) :* a :+ con (+ 3) :* b) := con (+ 81) :* a) refl a b)
    (solve 2 (λ a b → con (+ 486) :* (con (-[1+ 0 ]) :* a :+ con (+ 2) :* b) :+
      con (-[1+ 242 ]) :* (con (-[1+ 1 ]) :* a :+ con (+ 3) :* b) := con (+ 243) :* b) refl a b))

period8 : ∀ a b → power 8 ((-[1+ 1 ]) * a + b , (-[1+ 2 ]) * a + b)
  ≡ ((+ 81) * a , (+ 81) * b)
period8 a b = trans (power8 _ _)
  (cong₂ _,_
    (solve 2 (λ a b → con (+ 81) :* (con (-[1+ 1 ]) :* a :+ b) :+
      con (-[1+ 80 ]) :* (con (-[1+ 2 ]) :* a :+ b) := con (+ 81) :* a) refl a b)
    (solve 2 (λ a b → con (+ 243) :* (con (-[1+ 1 ]) :* a :+ b) :+
      con (-[1+ 161 ]) :* (con (-[1+ 2 ]) :* a :+ b) := con (+ 81) :* b) refl a b))

depth9Lift : ∀ p a b → digits 9 (add p ((+ 81) * a , (+ 243) * b)) ≡ digits 9 p
depth9Lift p a b = trans
  (cong (λ v → digits 9 (add p v)) (sym (period9 a b)))
  (digitsInvariant 9 p _)

depth8Lift : ∀ p a b → digits 8 (add p ((+ 81) * a , (+ 81) * b)) ≡ digits 8 p
depth8Lift p a b = trans
  (cong (λ v → digits 8 (add p v)) (sym (period8 a b)))
  (digitsInvariant 8 p _)
