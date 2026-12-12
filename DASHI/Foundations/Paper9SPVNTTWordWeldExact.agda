module DASHI.Foundations.Paper9SPVNTTWordWeldExact where

-- Reuse the original radix Euclidean and CRT owners. These equations
-- interpret the exact word cuts, not an arbitrary machine instruction.
open import DASHI.Core.Prelude
open import Data.Nat.DivMod using (_%_; [m+kn]%n≡m%n; m*n%n≡0)
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; con; _:=_)
import DASHI.Foundations.Paper9SPVIntegerFibreExact as W
import DASHI.Foundations.Paper9SPVCarryPrefixExact as C
import DASHI.Foundations.Paper9SPVNTTBlockedExact as B
import DASHI.Foundations.BishopPiDecimalSourceCarryExact as E

-- The two extended products plus the low-word carry determine the
-- unreduced Montgomery quotient. lo+qlo = R*c is the actual low-zero cut.
montgomeryLift : (R xy qp lo hi qlo qhi c : Nat) →
  xy ≡ lo + R * hi → qp ≡ qlo + R * qhi →
  lo + qlo ≡ R * c →
  xy + qp ≡ R * (hi + qhi + c)
montgomeryLift R xy qp lo hi qlo qhi c e₀ e₁ e₂ =
  trans (cong₂ _+_ e₀ e₁)
    (trans (solve 5 (λ r l h q t →
      (l :+ r :* h) :+ (q :+ r :* t) :=
      (l :+ q) :+ r :* (h :+ t)) refl R lo hi qlo qhi)
      (trans (cong (λ v → v + R * (hi + qhi)) e₂)
        (solve 4 (λ r h q c →
          r :* c :+ r :* (h :+ q) := r :* (h :+ q :+ c))
          refl R hi qhi c)))

-- Derive the actual low-zero cut from the inverse word and two
-- ordinary extended-product decompositions. R=suc r is positive.
montgomeryLowZero : (r p ni lo q qlo a b k : Nat) →
  ni * p + 1 ≡ k * suc r →
  lo * ni ≡ q + a * suc r →
  q * p ≡ qlo + b * suc r →
  (lo + qlo) % suc r ≡ zero
montgomeryLowZero r p ni lo q qlo a b k inv e₀ e₁ =
  trans (sym ([m+kn]%n≡m%n (lo + qlo) (a * p + b) (suc r)))
    (trans (cong (_% suc r) combined) (m*n%n≡0 (lo * k) (suc r)))
  where
  combined : lo + qlo + (a * p + b) * suc r ≡ (lo * k) * suc r
  combined =
    trans (solve 6 (λ l q a p b R →
      l :+ q :+ (a :* p :+ b) :* R :=
      l :+ (q :+ b :* R) :+ a :* R :* p)
      refl lo qlo a p b (suc r))
      (trans (cong (λ v → lo + v + a * suc r * p) (sym e₁))
        (trans (solve 5 (λ l q p a R →
          l :+ q :* p :+ a :* R :* p := l :+ (q :+ a :* R) :* p)
          refl lo q p a (suc r))
          (trans (cong (λ v → lo + v * p) (sym e₀))
            (trans (solve 3 (λ l n p →
              l :+ (l :* n) :* p := l :* (n :* p :+ con 1))
              refl lo ni p)
              (trans (cong (lo *_) inv) (sym (*-assoc lo k (suc r))))))))

montgomeryCarry : (r p ni lo q qlo a b k : Nat) →
  ni * p + 1 ≡ k * suc r →
  lo * ni ≡ q + a * suc r →
  q * p ≡ qlo + b * suc r →
  lo + qlo ≡ suc r * E.quot (lo + qlo) r
montgomeryCarry r p ni lo q qlo a b k inv e₀ e₁ =
  trans (E.decompose (lo + qlo) r)
    (trans (cong (λ v → v + E.quot (lo + qlo) r * suc r)
      (montgomeryLowZero r p ni lo q qlo a b k inv e₀ e₁))
      (*-comm (E.quot (lo + qlo) r) (suc r)))

-- Conditional subtraction preserves exactly the scaled residue.
-- The bound t<2p and the branch's result<p are separate range witnesses.
montgomeryResidue : (p R xy q t result k : Nat) →
  xy + q * suc p ≡ R * t →
  t ≡ result + k * suc p →
  xy % suc p ≡ (R * result) % suc p
montgomeryResidue p R xy q t result k lift cut =
  trans (sym ([m+kn]%n≡m%n xy q (suc p)))
    (trans (cong (_% suc p) lift)
      (trans (cong (λ v → (R * v) % suc p) cut)
        (trans (cong (_% suc p)
          (solve 4 (λ r z k p →
            r :* (z :+ k :* p) := r :* z :+ (r :* k) :* p)
            refl R result k (suc p)))
          ([m+kn]%n≡m%n (R * result) (R * k) (suc p)))))

-- Literal butterfly slot chart: if i=q*h+j, the two slots are
-- j+(2q)h and j+(2q+1)h. This does not assume an arbitrary permutation.
butterflySecond : (q h j : Nat) →
  j + q * (2 * h) + h ≡ j + (2 * q + 1) * h
butterflySecond q h j =
  solve 3 (λ q h j →
    j :+ q :* (con 2 :* h) :+ h :=
    j :+ (con 2 :* q :+ con 1) :* h) refl q h j

-- Exact inverse chart for both exclusive butterfly slots. The
-- quotient gives the block and side; the remainder is the twiddle j.
firstSlot : Nat → Nat → Nat → Nat
firstSlot h q j = j + (2 * q) * suc h

secondSlot : Nat → Nat → Nat → Nat
secondSlot h q j = j + suc (2 * q) * suc h

firstAddress : ∀ h q j → j < suc h →
  (E.quot (firstSlot h q j) h ≡ 2 * q) × (E.rem (firstSlot h q j) h ≡ j)
firstAddress h q j jb = E.readQuot (2 * q) j h jb , E.readRem (2 * q) j h jb

secondAddress : ∀ h q j → j < suc h →
  (E.quot (secondSlot h q j) h ≡ suc (2 * q)) × (E.rem (secondSlot h q j) h ≡ j)
secondAddress h q j jb = E.readQuot (suc (2 * q)) j h jb , E.readRem (suc (2 * q)) j h jb

-- Shifted overlap-add has the same evaluated integer after normalization.
-- The caller supplies the actual addressed coefficient list.
blockedCarry : (xs ys : List (Nat × Nat)) (cols : List Nat) →
  B.grid xs ys ≡ C.value W.basePred cols →
  B.weighted xs * B.weighted ys ≡ C.value W.basePred (C.normalize W.basePred cols zero)
blockedCarry xs ys cols addressed =
  trans (B.gridExact xs ys)
    (trans addressed (trans (sym (+-identityʳ (C.value W.basePred cols)))
      (C.reassemble W.basePred cols zero)))



-- Inverse physical slot chart: quotient gives block and side, remainder j.
blockOf : Nat → Nat → Nat
blockOf h k = E.quot (E.quot k h) 1

sideOf : Nat → Nat → Nat
sideOf h k = E.rem (E.quot k h) 1

twiddleOf : Nat → Nat → Nat
twiddleOf h k = E.rem k h

slotReopen : ∀ h k →
  k ≡ twiddleOf h k + (2 * blockOf h k + sideOf h k) * suc h
slotReopen h k =
  trans (E.decompose k h)
    (trans (cong (λ v → twiddleOf h k + v * suc h) (E.decompose (E.quot k h) 1))
      (cong (λ v → twiddleOf h k + v * suc h)
        (solve 2 (λ a b → a :+ b :* con 2 := con 2 :* b :+ a)
          refl (sideOf h k) (blockOf h k))))

firstReopen : ∀ h q j → j < suc h → blockOf h (firstSlot h q j) ≡ q
firstReopen h q j jb =
  trans (cong (λ v → E.quot v 1) (proj₁ (firstAddress h q j jb)))
    (trans (cong (λ v → E.quot v 1) (*-comm 2 q))
      (E.readQuot q zero 1 (s≤s z≤n)))

secondReopen : ∀ h q j → j < suc h → blockOf h (secondSlot h q j) ≡ q
secondReopen h q j jb =
  trans (cong (λ v → E.quot v 1) (proj₁ (secondAddress h q j jb)))
    (trans (cong (λ v → E.quot (suc v) 1) (*-comm 2 q))
      (E.readQuot q 1 1 (s≤s (s≤s z≤n))))

firstSide : ∀ h q j → j < suc h → sideOf h (firstSlot h q j) ≡ zero
firstSide h q j jb =
  trans (cong (λ v → E.rem v 1) (proj₁ (firstAddress h q j jb)))
    (trans (cong (λ v → E.rem v 1) (*-comm 2 q))
      (E.readRem q zero 1 (s≤s z≤n)))

secondSide : ∀ h q j → j < suc h → sideOf h (secondSlot h q j) ≡ 1
secondSide h q j jb =
  trans (cong (λ v → E.rem v 1) (proj₁ (secondAddress h q j jb)))
    (trans (cong (λ v → E.rem (suc v) 1) (*-comm 2 q))
      (E.readRem q 1 1 (s≤s (s≤s z≤n))))

exclusiveSides : ∀ h q j q′ j′ → j < suc h → j′ < suc h →
  firstSlot h q j ≡ secondSlot h q′ j′ → ⊥
exclusiveSides h q j q′ j′ jb j′b eq =
  impossible (trans (sym (firstSide h q j jb))
    (trans (cong (sideOf h) eq) (secondSide h q′ j′ j′b)))
  where
  impossible : zero ≡ 1 → ⊥
  impossible ()

firstInjective : ∀ h q j q′ j′ → j < suc h → j′ < suc h →
  firstSlot h q j ≡ firstSlot h q′ j′ → (q ≡ q′) × (j ≡ j′)
firstInjective h q j q′ j′ jb j′b eq =
  trans (sym (firstReopen h q j jb))
    (trans (cong (blockOf h) eq) (firstReopen h q′ j′ j′b)) ,
  trans (sym (proj₂ (firstAddress h q j jb)))
    (trans (cong (twiddleOf h) eq) (proj₂ (firstAddress h q′ j′ j′b)))

secondInjective : ∀ h q j q′ j′ → j < suc h → j′ < suc h →
  secondSlot h q j ≡ secondSlot h q′ j′ → (q ≡ q′) × (j ≡ j′)
secondInjective h q j q′ j′ jb j′b eq =
  trans (sym (secondReopen h q j jb))
    (trans (cong (blockOf h) eq) (secondReopen h q′ j′ j′b)) ,
  trans (sym (proj₂ (secondAddress h q j jb)))
    (trans (cong (twiddleOf h) eq) (proj₂ (secondAddress h q′ j′ j′b)))

-- Actual extended arithmetic instruction interpretation in the natural
-- word carrier. Both components are canonical Euclidean readouts.
lowWord highWord : Nat → Nat → Nat
lowWord r x = E.rem x r
highWord r x = E.quot x r

extendedProduct : ∀ r a b →
  a * b ≡ lowWord r (a * b) + suc r * highWord r (a * b)
extendedProduct r a b =
  trans (E.decompose (a * b) r)
    (cong (lowWord r (a * b) +_) (*-comm (highWord r (a * b)) (suc r)))

extendedAdd : ∀ r a b →
  a + b ≡ lowWord r (a + b) + suc r * highWord r (a + b)
extendedAdd r a b =
  trans (E.decompose (a + b) r)
    (cong (lowWord r (a + b) +_) (*-comm (highWord r (a + b)) (suc r)))

-- If both exact extended products are <R*p, their sum gives t<2p.
-- The actual operands a,b<p<R and q<R supply those strict bounds.
upperBound : ∀ r p xy qp t →
  xy < suc r * p → qp < suc r * p →
  xy + qp ≡ suc r * t → t < 2 * p
upperBound r p xy qp t bx bq lift =
  *-cancelˡ-< (suc r) t (2 * p)
    (subst (λ v → suc r * t < v)
      (solve 2 (λ R p → R :* p :+ R :* p := R :* (con 2 :* p)) refl (suc r) p)
      (subst (_< (suc r * p + suc r * p)) lift (+-mono-< bx bq)))

productBound : ∀ r p a b →
  a < p → b ≤ suc r → a * b < suc r * p
productBound r p a b ab bb =
  ≤-<-trans (*-monoʳ-≤ a bb)
    (subst (λ v → a * suc r < v) (*-comm p (suc r))
      (*-monoˡ-< (suc r) ab))

-- t<2p and 2p≤R exclude u32 overflow in the final high sum.
upperFits : ∀ r p t → t < 2 * p → 2 * p ≤ suc r → t < suc r
upperFits r p t below fits = <-≤-trans below fits

-- Concrete SPIR-V u32 lowering still needs machine-word equations,
-- low-zero and range proof for the actual Montgomery inverse.
