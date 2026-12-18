module DASHI.Cognition.Teleodynamics.T5E8CoxeterOriginalResidueExact where

-- Johl Brown / DASHI: actual U on the original cyclic chart factors via
-- Phi10 reduction with a literal integer carry. Existing F81 owner used.
-- Classical cyclotomic reduction retained; source-written only.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Integer using (ℤ; +_; -[1+_]; _+_; _*_)
open import Data.Integer.Solver using (module +-*-Solver)
open +-*-Solver using (solve; con; _:+_; _:*_; _:=_)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; sym; trans)
open import DASHI.Algebra.Trit using (Trit; zer; pos; neg)
import DASHI.Cognition.Teleodynamics.T5E8DirectionalLatticeExact as E
import DASHI.Cognition.Teleodynamics.T5E8CoxeterCyclotomicChartExact as C
import DASHI.Cognition.Teleodynamics.T5E8CoxeterTraceResidueExact as F
import DASHI.Cognition.Teleodynamics.T5E8RamifiedHistoryExact as H
import DASHI.Cognition.Teleodynamics.T5E8OriginalResidueExact as R
import DASHI.Cognition.Teleodynamics.T5E8OriginalFieldTraceExact as Field
import DASHI.Cognition.Teleodynamics.ExceptionalE6E8PluckerDualityExact as P
open E using (v8)

reduceInteger : C.Lattice → H.V4 ℤ
reduceInteger (v8 a b c d e f g h) = H.v4
  ((a + ((+ 2) * e)) + ((+ 2) * f))
  ((b + e) + ((+ 2) * g))
  ((c + ((+ 2) * e)) + ((+ 2) * h))
  (d + e)

reduce10 : C.Lattice → P.Symplectic4
reduce10 x = R.res4 (reduceInteger x)

rawInteger : H.V4 ℤ → H.V4 ℤ
rawInteger (H.v4 a b c d) = H.v4
  ((a + b) + ((+ 2) * c))
  ((b + ((+ 2) * c)) + d)
  (((((+ 2) * a) + b) + ((+ 2) * c)) + d)
  c

s4Cong : ∀ {a b c d e f g h : Trit} →
  a ≡ e → b ≡ f → c ≡ g → d ≡ h → P.s4 a b c d ≡ P.s4 e f g h
s4Cong refl refl refl refl = refl

rawRead : (x : H.V4 ℤ) → R.res4 (rawInteger x) ≡ F.rawQuotient (R.res4 x)
rawRead (H.v4 a b c d) = s4Cong
  (trans (R.resAdd (a + b) ((+ 2) * c)) (cong₂ P._⊕_ (trans (R.resAdd a b) (cong₂ P._⊕_ refl refl)) (trans (R.resDouble c) (cong P.neg3 refl))))
  (trans (R.resAdd (b + ((+ 2) * c)) d) (cong₂ P._⊕_ (trans (R.resAdd b ((+ 2) * c)) (cong₂ P._⊕_ refl (trans (R.resDouble c) (cong P.neg3 refl)))) refl))
  (trans (R.resAdd ((((+ 2) * a) + b) + ((+ 2) * c)) d) (cong₂ P._⊕_ (trans (R.resAdd (((+ 2) * a) + b) ((+ 2) * c)) (cong₂ P._⊕_ (trans (R.resAdd ((+ 2) * a) b) (cong₂ P._⊕_ (trans (R.resDouble a) (cong P.neg3 refl)) refl)) (trans (R.resDouble c) (cong P.neg3 refl)))) refl))
  refl

carry : C.Lattice → H.V4 ℤ
carry (v8 a b c d e f g h) = H.v4
  ((((((((-[1+ 1 ]) * b) + ((-[1+ 0 ]) * c)) + ((-[1+ 0 ]) * d)) + ((-[1+ 3 ]) * e)) + ((-[1+ 1 ]) * f)) + ((-[1+ 2 ]) * g)) + ((-[1+ 2 ]) * h))
  ((((((((-[1+ 2 ]) * b) + ((-[1+ 2 ]) * c)) + ((-[1+ 1 ]) * d)) + ((-[1+ 5 ]) * e)) + ((-[1+ 2 ]) * f)) + ((-[1+ 4 ]) * g)) + ((-[1+ 4 ]) * h))
  ((((((((-[1+ 2 ]) * b) + ((-[1+ 1 ]) * c)) + ((-[1+ 1 ]) * d)) + ((-[1+ 6 ]) * e)) + ((-[1+ 3 ]) * f)) + ((-[1+ 4 ]) * g)) + ((-[1+ 4 ]) * h))
  ((((((((-[1+ 0 ]) * b) + ((-[1+ 0 ]) * c)) + ((-[1+ 0 ]) * d)) + ((-[1+ 1 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 1 ]) * g)) + ((-[1+ 1 ]) * h))

carryRow0 : ∀ (a b c d e f g h : ℤ) → (((((((a + ((-[1+ 0 ]) * b)) + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h)) + ((+ 2) * (((((((-[1+ 0 ]) * b) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 1 ]) * g)) + ((-[1+ 0 ]) * h)))) + (((((((-[1+ 0 ]) * b) + ((-[1+ 0 ]) * c)) + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h))) + (((((((-[1+ 0 ]) * b) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h))) ≡ (((((a + ((+ 2) * e)) + ((+ 2) * f)) + ((b + e) + ((+ 2) * g))) + ((+ 2) * ((c + ((+ 2) * e)) + ((+ 2) * h)))) + ((+ 3) * ((((((((-[1+ 1 ]) * b) + ((-[1+ 0 ]) * c)) + ((-[1+ 0 ]) * d)) + ((-[1+ 3 ]) * e)) + ((-[1+ 1 ]) * f)) + ((-[1+ 2 ]) * g)) + ((-[1+ 2 ]) * h))))
carryRow0 a b c d e f g h = solve 8 (λ a b c d e f g h → (((((((a :+ (con (-[1+ 0 ]) :* b)) :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h)) :+ (con (+ 2) :* ((((((con (-[1+ 0 ]) :* b) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 1 ]) :* g)) :+ (con (-[1+ 0 ]) :* h)))) :+ ((((((con (-[1+ 0 ]) :* b) :+ (con (-[1+ 0 ]) :* c)) :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h))) :+ ((((((con (-[1+ 0 ]) :* b) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h))) := (((((a :+ (con (+ 2) :* e)) :+ (con (+ 2) :* f)) :+ ((b :+ e) :+ (con (+ 2) :* g))) :+ (con (+ 2) :* ((c :+ (con (+ 2) :* e)) :+ (con (+ 2) :* h)))) :+ (con (+ 3) :* (((((((con (-[1+ 1 ]) :* b) :+ (con (-[1+ 0 ]) :* c)) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 3 ]) :* e)) :+ (con (-[1+ 1 ]) :* f)) :+ (con (-[1+ 2 ]) :* g)) :+ (con (-[1+ 2 ]) :* h))))) refl a b c d e f g h

carryRow1 : ∀ (a b c d e f g h : ℤ) → ((((((+ 2) * ((((((((-[1+ 0 ]) * b) + ((-[1+ 0 ]) * c)) + ((-[1+ 0 ]) * d)) + ((-[1+ 1 ]) * e)) + ((-[1+ 1 ]) * f)) + ((-[1+ 1 ]) * g)) + ((-[1+ 1 ]) * h))) + ((+ 2) * ((((((((-[1+ 0 ]) * b) + ((-[1+ 0 ]) * c)) + ((-[1+ 0 ]) * d)) + ((-[1+ 1 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 1 ]) * g)) + ((-[1+ 1 ]) * h)))) + ((((((((-[1+ 0 ]) * b) + ((-[1+ 0 ]) * c)) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 1 ]) * g)) + ((-[1+ 0 ]) * h))) + ((+ 2) * (((((((-[1+ 0 ]) * b) + ((-[1+ 0 ]) * c)) + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h)))) + ((((-[1+ 0 ]) * b) + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * g))) ≡ (((((b + e) + ((+ 2) * g)) + ((+ 2) * ((c + ((+ 2) * e)) + ((+ 2) * h)))) + (d + e)) + ((+ 3) * ((((((((-[1+ 2 ]) * b) + ((-[1+ 2 ]) * c)) + ((-[1+ 1 ]) * d)) + ((-[1+ 5 ]) * e)) + ((-[1+ 2 ]) * f)) + ((-[1+ 4 ]) * g)) + ((-[1+ 4 ]) * h))))
carryRow1 a b c d e f g h = solve 8 (λ a b c d e f g h → (((((con (+ 2) :* (((((((con (-[1+ 0 ]) :* b) :+ (con (-[1+ 0 ]) :* c)) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 1 ]) :* e)) :+ (con (-[1+ 1 ]) :* f)) :+ (con (-[1+ 1 ]) :* g)) :+ (con (-[1+ 1 ]) :* h))) :+ (con (+ 2) :* (((((((con (-[1+ 0 ]) :* b) :+ (con (-[1+ 0 ]) :* c)) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 1 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 1 ]) :* g)) :+ (con (-[1+ 1 ]) :* h)))) :+ (((((((con (-[1+ 0 ]) :* b) :+ (con (-[1+ 0 ]) :* c)) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 1 ]) :* g)) :+ (con (-[1+ 0 ]) :* h))) :+ (con (+ 2) :* ((((((con (-[1+ 0 ]) :* b) :+ (con (-[1+ 0 ]) :* c)) :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h)))) :+ (((con (-[1+ 0 ]) :* b) :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* g))) := (((((b :+ e) :+ (con (+ 2) :* g)) :+ (con (+ 2) :* ((c :+ (con (+ 2) :* e)) :+ (con (+ 2) :* h)))) :+ (d :+ e)) :+ (con (+ 3) :* (((((((con (-[1+ 2 ]) :* b) :+ (con (-[1+ 2 ]) :* c)) :+ (con (-[1+ 1 ]) :* d)) :+ (con (-[1+ 5 ]) :* e)) :+ (con (-[1+ 2 ]) :* f)) :+ (con (-[1+ 4 ]) :* g)) :+ (con (-[1+ 4 ]) :* h))))) refl a b c d e f g h

carryRow2 : ∀ (a b c d e f g h : ℤ) → ((((((+ 2) * ((((a + ((-[1+ 0 ]) * b)) + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h))) + ((+ 2) * (((((((-[1+ 0 ]) * b) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 1 ]) * g)) + ((-[1+ 0 ]) * h)))) + ((+ 2) * ((((((((-[1+ 0 ]) * b) + ((-[1+ 0 ]) * c)) + ((-[1+ 0 ]) * d)) + ((-[1+ 1 ]) * e)) + ((-[1+ 1 ]) * f)) + ((-[1+ 1 ]) * g)) + ((-[1+ 1 ]) * h)))) + ((((((((-[1+ 0 ]) * b) + ((-[1+ 0 ]) * c)) + ((-[1+ 0 ]) * d)) + ((-[1+ 1 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 1 ]) * g)) + ((-[1+ 1 ]) * h))) + (((((((-[1+ 0 ]) * b) + ((-[1+ 0 ]) * c)) + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h))) ≡ ((((((+ 2) * ((a + ((+ 2) * e)) + ((+ 2) * f))) + ((b + e) + ((+ 2) * g))) + ((+ 2) * ((c + ((+ 2) * e)) + ((+ 2) * h)))) + (d + e)) + ((+ 3) * ((((((((-[1+ 2 ]) * b) + ((-[1+ 1 ]) * c)) + ((-[1+ 1 ]) * d)) + ((-[1+ 6 ]) * e)) + ((-[1+ 3 ]) * f)) + ((-[1+ 4 ]) * g)) + ((-[1+ 4 ]) * h))))
carryRow2 a b c d e f g h = solve 8 (λ a b c d e f g h → (((((con (+ 2) :* ((((a :+ (con (-[1+ 0 ]) :* b)) :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h))) :+ (con (+ 2) :* ((((((con (-[1+ 0 ]) :* b) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 1 ]) :* g)) :+ (con (-[1+ 0 ]) :* h)))) :+ (con (+ 2) :* (((((((con (-[1+ 0 ]) :* b) :+ (con (-[1+ 0 ]) :* c)) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 1 ]) :* e)) :+ (con (-[1+ 1 ]) :* f)) :+ (con (-[1+ 1 ]) :* g)) :+ (con (-[1+ 1 ]) :* h)))) :+ (((((((con (-[1+ 0 ]) :* b) :+ (con (-[1+ 0 ]) :* c)) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 1 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 1 ]) :* g)) :+ (con (-[1+ 1 ]) :* h))) :+ ((((((con (-[1+ 0 ]) :* b) :+ (con (-[1+ 0 ]) :* c)) :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h))) := (((((con (+ 2) :* ((a :+ (con (+ 2) :* e)) :+ (con (+ 2) :* f))) :+ ((b :+ e) :+ (con (+ 2) :* g))) :+ (con (+ 2) :* ((c :+ (con (+ 2) :* e)) :+ (con (+ 2) :* h)))) :+ (d :+ e)) :+ (con (+ 3) :* (((((((con (-[1+ 2 ]) :* b) :+ (con (-[1+ 1 ]) :* c)) :+ (con (-[1+ 1 ]) :* d)) :+ (con (-[1+ 6 ]) :* e)) :+ (con (-[1+ 3 ]) :* f)) :+ (con (-[1+ 4 ]) :* g)) :+ (con (-[1+ 4 ]) :* h))))) refl a b c d e f g h

carryRow3 : ∀ (a b c d e f g h : ℤ) → (((((((((-[1+ 0 ]) * b) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 1 ]) * g)) + ((-[1+ 0 ]) * h)) + ((((((((-[1+ 0 ]) * b) + ((-[1+ 0 ]) * c)) + ((-[1+ 0 ]) * d)) + ((-[1+ 1 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 1 ]) * g)) + ((-[1+ 1 ]) * h))) + ((((((((-[1+ 0 ]) * b) + ((-[1+ 0 ]) * c)) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 1 ]) * g)) + ((-[1+ 0 ]) * h))) ≡ (((c + ((+ 2) * e)) + ((+ 2) * h)) + ((+ 3) * ((((((((-[1+ 0 ]) * b) + ((-[1+ 0 ]) * c)) + ((-[1+ 0 ]) * d)) + ((-[1+ 1 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 1 ]) * g)) + ((-[1+ 1 ]) * h))))
carryRow3 a b c d e f g h = solve 8 (λ a b c d e f g h → ((((((((con (-[1+ 0 ]) :* b) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 1 ]) :* g)) :+ (con (-[1+ 0 ]) :* h)) :+ (((((((con (-[1+ 0 ]) :* b) :+ (con (-[1+ 0 ]) :* c)) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 1 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 1 ]) :* g)) :+ (con (-[1+ 1 ]) :* h))) :+ (((((((con (-[1+ 0 ]) :* b) :+ (con (-[1+ 0 ]) :* c)) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 1 ]) :* g)) :+ (con (-[1+ 0 ]) :* h))) := (((c :+ (con (+ 2) :* e)) :+ (con (+ 2) :* h)) :+ (con (+ 3) :* (((((((con (-[1+ 0 ]) :* b) :+ (con (-[1+ 0 ]) :* c)) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 1 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 1 ]) :* g)) :+ (con (-[1+ 1 ]) :* h))))) refl a b c d e f g h

carryExact : (x : C.Lattice) → H.originalU (C.toLattice x) ≡
  H.addCarry (rawInteger (reduceInteger x)) (carry x)
carryExact (v8 a b c d e f g h) = H.v4Cong
  (carryRow0 a b c d e f g h)
  (carryRow1 a b c d e f g h)
  (carryRow2 a b c d e f g h)
  (carryRow3 a b c d e f g h)

originalReduction : (x : C.Lattice) → R.originalQuotient (C.toLattice x) ≡ F.rawQuotient (reduce10 x)
originalReduction x = trans (sym (R.uRes (C.toLattice x)))
  (trans (cong R.res4 (carryExact x))
    (trans (sym (R.convertRes (H.addCarry (rawInteger (reduceInteger x)) (carry x))))
      (trans (cong R.convert (H.residue4Carry (rawInteger (reduceInteger x)) (carry x)))
        (trans (R.convertRes (rawInteger (reduceInteger x))) (rawRead (reduceInteger x))))))

normalizedReduction : (x : C.Lattice) →
  F.toField (reduce10 x) ≡ Field.multiply F.seedInverse (R.originalQuotient (C.toLattice x))
normalizedReduction x = trans (F.normalized (reduce10 x))
  (cong (Field.multiply F.seedInverse) (sym (originalReduction x)))
