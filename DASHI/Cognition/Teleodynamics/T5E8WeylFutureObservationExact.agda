module DASHI.Cognition.Teleodynamics.T5E8WeylFutureObservationExact where

-- Johl Brown / DASHI: joint future observation on the actual E8 U quotient.
-- Original Weyl and U: PR #1098, exceptional_e8_centralizer_transport.py,
-- ExceptionalE8Order3SameObjectSymplecticExact, T5E8OriginalResidueExact.
-- Consumer-relative nonfactorability reuses original DASHI observation
-- programme and Loewner PR #1582; distinct from physical/social claims.
-- Classical finite linear algebra retained. Source-written, not kernel run.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Integer using (ℤ; +_; -[1+_]; _+_; _*_)
open import Data.Integer.DivMod using (_/ℕ_)
open import Data.Product using (_×_; _,_; Σ)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; sym; trans)
open import Data.Integer.Solver using (module +-*-Solver)
open +-*-Solver using (solve; con; _:+_; _:*_; _:=_)
open import DASHI.Algebra.Trit using (Trit; zer; pos; neg)
import DASHI.Cognition.Teleodynamics.T5E8DirectionalLatticeExact as E
import DASHI.Cognition.Teleodynamics.T5E8RamifiedHistoryExact as H
import DASHI.Cognition.Teleodynamics.T5E8OriginalResidueExact as R
import DASHI.Cognition.Teleodynamics.T5E8NormalizerHistoryExact as N
import DASHI.Cognition.Teleodynamics.ExceptionalE8Order3SameObjectSymplecticExact as U
import DASHI.Cognition.Teleodynamics.ExceptionalE6E8PluckerDualityExact as P
import DASHI.Analysis.GeometricFourierRamifiedDigitInductionExact as D
import DASHI.Analysis.GeometricFourierTriangularQuotientExact as T
open E using (v8; v8Cong)

-- Original word s3 s2 s1 s0; rightmost reflection applied first.
future : H.Lattice → H.Lattice
future (v8 a b c d e f g h) = v8
  (((-[1+ 0 ]) * a) + b)
  (((-[1+ 0 ]) * a) + c)
  ((((-[1+ 0 ]) * a) + d) + h)
  ((((-[1+ 0 ]) * a) + e) + h)
  e
  f
  g
  h

observe : H.Lattice → P.Symplectic4 × P.Symplectic4
observe x = R.originalQuotient x , R.originalQuotient (future x)

-- The literal inverse modulo three of the stacked original U and U future.
readFuture : P.Symplectic4 → P.Symplectic4 → U.E8SimpleRootMod3
readFuture (P.s4 a b c d) (P.s4 e f g h) = U.e8m3
  (((P.neg3 b) P.⊕ f) P.⊕ (P.neg3 h))
  ((c P.⊕ d) P.⊕ (P.neg3 g))
  (((((((a P.⊕ b) P.⊕ (P.neg3 c)) P.⊕ (P.neg3 d)) P.⊕ (P.neg3 e)) P.⊕ (P.neg3 f)) P.⊕ g) P.⊕ h)
  (((a P.⊕ b) P.⊕ (P.neg3 f)) P.⊕ (P.neg3 g))
  (((((P.neg3 a) P.⊕ (P.neg3 b)) P.⊕ (P.neg3 c)) P.⊕ f) P.⊕ (P.neg3 g))
  (((((P.neg3 b) P.⊕ c) P.⊕ (P.neg3 e)) P.⊕ f) P.⊕ g)
  (((((c P.⊕ (P.neg3 d)) P.⊕ e) P.⊕ f) P.⊕ (P.neg3 g)) P.⊕ h)
  ((((((a P.⊕ (P.neg3 b)) P.⊕ d) P.⊕ e) P.⊕ f) P.⊕ g) P.⊕ h)

readInteger : H.V4 ℤ → H.V4 ℤ → H.Lattice
readInteger (H.v4 a b c d) (H.v4 e f g h) = v8
  ((((+ 2) * b) + f) + ((+ 2) * h))
  ((c + d) + ((+ 2) * g))
  (((((((a + b) + ((+ 2) * c)) + ((+ 2) * d)) + ((+ 2) * e)) + ((+ 2) * f)) + g) + h)
  (((a + b) + ((+ 2) * f)) + ((+ 2) * g))
  ((((((+ 2) * a) + ((+ 2) * b)) + ((+ 2) * c)) + f) + ((+ 2) * g))
  ((((((+ 2) * b) + c) + ((+ 2) * e)) + f) + g)
  (((((c + ((+ 2) * d)) + e) + f) + ((+ 2) * g)) + h)
  ((((((a + ((+ 2) * b)) + d) + e) + f) + g) + h)

readResidues : (x y : H.V4 ℤ) →
  R.mod3 (readInteger x y) ≡ readFuture (R.res4 x) (R.res4 y)
readResidues (H.v4 a b c d) (H.v4 e f g h) =
  modCong
    (trans (R.resAdd (((+ 2) * b) + f) ((+ 2) * h)) (cong₂ P._⊕_ (trans (R.resAdd ((+ 2) * b) f) (cong₂ P._⊕_ (R.resDouble b) refl)) (R.resDouble h)))
    (trans (R.resAdd (c + d) ((+ 2) * g)) (cong₂ P._⊕_ (trans (R.resAdd c d) (cong₂ P._⊕_ refl refl)) (R.resDouble g)))
    (trans (R.resAdd ((((((a + b) + ((+ 2) * c)) + ((+ 2) * d)) + ((+ 2) * e)) + ((+ 2) * f)) + g) h) (cong₂ P._⊕_ (trans (R.resAdd (((((a + b) + ((+ 2) * c)) + ((+ 2) * d)) + ((+ 2) * e)) + ((+ 2) * f)) g) (cong₂ P._⊕_ (trans (R.resAdd ((((a + b) + ((+ 2) * c)) + ((+ 2) * d)) + ((+ 2) * e)) ((+ 2) * f)) (cong₂ P._⊕_ (trans (R.resAdd (((a + b) + ((+ 2) * c)) + ((+ 2) * d)) ((+ 2) * e)) (cong₂ P._⊕_ (trans (R.resAdd ((a + b) + ((+ 2) * c)) ((+ 2) * d)) (cong₂ P._⊕_ (trans (R.resAdd (a + b) ((+ 2) * c)) (cong₂ P._⊕_ (trans (R.resAdd a b) (cong₂ P._⊕_ refl refl)) (R.resDouble c))) (R.resDouble d))) (R.resDouble e))) (R.resDouble f))) refl)) refl))
    (trans (R.resAdd ((a + b) + ((+ 2) * f)) ((+ 2) * g)) (cong₂ P._⊕_ (trans (R.resAdd (a + b) ((+ 2) * f)) (cong₂ P._⊕_ (trans (R.resAdd a b) (cong₂ P._⊕_ refl refl)) (R.resDouble f))) (R.resDouble g)))
    (trans (R.resAdd (((((+ 2) * a) + ((+ 2) * b)) + ((+ 2) * c)) + f) ((+ 2) * g)) (cong₂ P._⊕_ (trans (R.resAdd ((((+ 2) * a) + ((+ 2) * b)) + ((+ 2) * c)) f) (cong₂ P._⊕_ (trans (R.resAdd (((+ 2) * a) + ((+ 2) * b)) ((+ 2) * c)) (cong₂ P._⊕_ (trans (R.resAdd ((+ 2) * a) ((+ 2) * b)) (cong₂ P._⊕_ (R.resDouble a) (R.resDouble b))) (R.resDouble c))) refl)) (R.resDouble g)))
    (trans (R.resAdd (((((+ 2) * b) + c) + ((+ 2) * e)) + f) g) (cong₂ P._⊕_ (trans (R.resAdd ((((+ 2) * b) + c) + ((+ 2) * e)) f) (cong₂ P._⊕_ (trans (R.resAdd (((+ 2) * b) + c) ((+ 2) * e)) (cong₂ P._⊕_ (trans (R.resAdd ((+ 2) * b) c) (cong₂ P._⊕_ (R.resDouble b) refl)) (R.resDouble e))) refl)) refl))
    (trans (R.resAdd ((((c + ((+ 2) * d)) + e) + f) + ((+ 2) * g)) h) (cong₂ P._⊕_ (trans (R.resAdd (((c + ((+ 2) * d)) + e) + f) ((+ 2) * g)) (cong₂ P._⊕_ (trans (R.resAdd ((c + ((+ 2) * d)) + e) f) (cong₂ P._⊕_ (trans (R.resAdd (c + ((+ 2) * d)) e) (cong₂ P._⊕_ (trans (R.resAdd c ((+ 2) * d)) (cong₂ P._⊕_ refl (R.resDouble d))) refl)) refl)) (R.resDouble g))) refl))
    (trans (R.resAdd (((((a + ((+ 2) * b)) + d) + e) + f) + g) h) (cong₂ P._⊕_ (trans (R.resAdd ((((a + ((+ 2) * b)) + d) + e) + f) g) (cong₂ P._⊕_ (trans (R.resAdd (((a + ((+ 2) * b)) + d) + e) f) (cong₂ P._⊕_ (trans (R.resAdd ((a + ((+ 2) * b)) + d) e) (cong₂ P._⊕_ (trans (R.resAdd (a + ((+ 2) * b)) d) (cong₂ P._⊕_ (trans (R.resAdd a ((+ 2) * b)) (cong₂ P._⊕_ refl (R.resDouble b))) refl)) refl)) refl)) refl)) refl))
  where
  modCong : ∀ {a b c d e f g h i j k l m n o p : Trit} →
    a ≡ i → b ≡ j → c ≡ k → d ≡ l → e ≡ m → f ≡ n → g ≡ o → h ≡ p →
    U.e8m3 a b c d e f g h ≡ U.e8m3 i j k l m n o p
  modCong refl refl refl refl refl refl refl refl = refl

carry : H.Lattice → H.Lattice
carry (v8 a b c d e f g h) = v8
  ((((((((-[1+ 2 ]) * a) + ((+ 2) * c)) + ((+ 2) * d)) + ((+ 3) * e)) + ((+ 2) * f)) + g) + ((+ 2) * h))
  ((((((((-[1+ 3 ]) * a) + ((+ 2) * b)) + ((+ 2) * c)) + ((+ 2) * d)) + e) + f) + ((+ 2) * h))
  (((((((((-[1+ 5 ]) * a) + ((+ 4) * b)) + ((+ 4) * c)) + ((+ 4) * d)) + ((+ 4) * e)) + ((+ 4) * f)) + g) + ((+ 5) * h))
  (((((((((-[1+ 6 ]) * a) + ((+ 2) * b)) + ((+ 2) * c)) + ((+ 3) * d)) + ((+ 3) * e)) + ((+ 3) * f)) + g) + ((+ 5) * h))
  (((((((((-[1+ 3 ]) * a) + ((+ 4) * b)) + ((+ 4) * c)) + ((+ 4) * d)) + ((+ 2) * e)) + ((+ 4) * f)) + g) + ((+ 4) * h))
  (((((((((-[1+ 4 ]) * a) + ((+ 2) * b)) + ((+ 4) * c)) + ((+ 3) * d)) + ((+ 2) * e)) + ((+ 3) * f)) + g) + ((+ 3) * h))
  ((((((((-[1+ 6 ]) * a) + ((+ 3) * b)) + ((+ 3) * c)) + ((+ 3) * d)) + ((+ 3) * e)) + ((+ 2) * f)) + ((+ 4) * h))
  (((((((((-[1+ 4 ]) * a) + ((+ 2) * b)) + ((+ 3) * c)) + ((+ 3) * d)) + ((+ 3) * e)) + ((+ 3) * f)) + g) + ((+ 3) * h))

readCarry0 : ∀ (a b c d e f g h : ℤ) → ((((+ 2) * ((((((+ 2) * c) + ((+ 2) * d)) + e) + ((+ 2) * f)) + g)) + ((((((+ 2) * ((((-[1+ 0 ]) * a) + d) + h)) + ((+ 2) * ((((-[1+ 0 ]) * a) + e) + h))) + e) + ((+ 2) * f)) + g)) + ((+ 2) * (((((-[1+ 0 ]) * a) + c) + ((((-[1+ 0 ]) * a) + e) + h)) + e))) ≡ (a + ((+ 3) * ((((((((-[1+ 2 ]) * a) + ((+ 2) * c)) + ((+ 2) * d)) + ((+ 3) * e)) + ((+ 2) * f)) + g) + ((+ 2) * h))))
readCarry0 a b c d e f g h = solve 8 (λ a b c d e f g h → (((con (+ 2) :* (((((con (+ 2) :* c) :+ (con (+ 2) :* d)) :+ e) :+ (con (+ 2) :* f)) :+ g)) :+ (((((con (+ 2) :* (((con (-[1+ 0 ]) :* a) :+ d) :+ h)) :+ (con (+ 2) :* (((con (-[1+ 0 ]) :* a) :+ e) :+ h))) :+ e) :+ (con (+ 2) :* f)) :+ g)) :+ (con (+ 2) :* ((((con (-[1+ 0 ]) :* a) :+ c) :+ (((con (-[1+ 0 ]) :* a) :+ e) :+ h)) :+ e))) := (a :+ (con (+ 3) :* (((((((con (-[1+ 2 ]) :* a) :+ (con (+ 2) :* c)) :+ (con (+ 2) :* d)) :+ (con (+ 3) :* e)) :+ (con (+ 2) :* f)) :+ g) :+ (con (+ 2) :* h))))) refl a b c d e f g h

readCarry1 : ∀ (a b c d e f g h : ℤ) → ((((((((+ 2) * a) + ((+ 2) * b)) + ((+ 2) * c)) + d) + f) + ((b + d) + e)) + ((+ 2) * ((((((+ 2) * (((-[1+ 0 ]) * a) + b)) + ((+ 2) * (((-[1+ 0 ]) * a) + c))) + ((+ 2) * ((((-[1+ 0 ]) * a) + d) + h))) + ((((-[1+ 0 ]) * a) + e) + h)) + f))) ≡ (b + ((+ 3) * ((((((((-[1+ 3 ]) * a) + ((+ 2) * b)) + ((+ 2) * c)) + ((+ 2) * d)) + e) + f) + ((+ 2) * h))))
readCarry1 a b c d e f g h = solve 8 (λ a b c d e f g h → (((((((con (+ 2) :* a) :+ (con (+ 2) :* b)) :+ (con (+ 2) :* c)) :+ d) :+ f) :+ ((b :+ d) :+ e)) :+ (con (+ 2) :* (((((con (+ 2) :* ((con (-[1+ 0 ]) :* a) :+ b)) :+ (con (+ 2) :* ((con (-[1+ 0 ]) :* a) :+ c))) :+ (con (+ 2) :* (((con (-[1+ 0 ]) :* a) :+ d) :+ h))) :+ (((con (-[1+ 0 ]) :* a) :+ e) :+ h)) :+ f))) := (b :+ (con (+ 3) :* (((((((con (-[1+ 3 ]) :* a) :+ (con (+ 2) :* b)) :+ (con (+ 2) :* c)) :+ (con (+ 2) :* d)) :+ e) :+ f) :+ (con (+ 2) :* h))))) refl a b c d e f g h

readCarry2 : ∀ (a b c d e f g h : ℤ) → ((((((((((a + ((+ 2) * b)) + f) + h) + ((((((+ 2) * c) + ((+ 2) * d)) + e) + ((+ 2) * f)) + g)) + ((+ 2) * ((((((+ 2) * a) + ((+ 2) * b)) + ((+ 2) * c)) + d) + f))) + ((+ 2) * ((b + d) + e))) + ((+ 2) * ((((((-[1+ 0 ]) * a) + b) + ((+ 2) * (((-[1+ 0 ]) * a) + c))) + f) + h))) + ((+ 2) * ((((((+ 2) * ((((-[1+ 0 ]) * a) + d) + h)) + ((+ 2) * ((((-[1+ 0 ]) * a) + e) + h))) + e) + ((+ 2) * f)) + g))) + ((((((+ 2) * (((-[1+ 0 ]) * a) + b)) + ((+ 2) * (((-[1+ 0 ]) * a) + c))) + ((+ 2) * ((((-[1+ 0 ]) * a) + d) + h))) + ((((-[1+ 0 ]) * a) + e) + h)) + f)) + (((((-[1+ 0 ]) * a) + c) + ((((-[1+ 0 ]) * a) + e) + h)) + e)) ≡ (c + ((+ 3) * (((((((((-[1+ 5 ]) * a) + ((+ 4) * b)) + ((+ 4) * c)) + ((+ 4) * d)) + ((+ 4) * e)) + ((+ 4) * f)) + g) + ((+ 5) * h))))
readCarry2 a b c d e f g h = solve 8 (λ a b c d e f g h → ((((((((((a :+ (con (+ 2) :* b)) :+ f) :+ h) :+ (((((con (+ 2) :* c) :+ (con (+ 2) :* d)) :+ e) :+ (con (+ 2) :* f)) :+ g)) :+ (con (+ 2) :* (((((con (+ 2) :* a) :+ (con (+ 2) :* b)) :+ (con (+ 2) :* c)) :+ d) :+ f))) :+ (con (+ 2) :* ((b :+ d) :+ e))) :+ (con (+ 2) :* (((((con (-[1+ 0 ]) :* a) :+ b) :+ (con (+ 2) :* ((con (-[1+ 0 ]) :* a) :+ c))) :+ f) :+ h))) :+ (con (+ 2) :* (((((con (+ 2) :* (((con (-[1+ 0 ]) :* a) :+ d) :+ h)) :+ (con (+ 2) :* (((con (-[1+ 0 ]) :* a) :+ e) :+ h))) :+ e) :+ (con (+ 2) :* f)) :+ g))) :+ (((((con (+ 2) :* ((con (-[1+ 0 ]) :* a) :+ b)) :+ (con (+ 2) :* ((con (-[1+ 0 ]) :* a) :+ c))) :+ (con (+ 2) :* (((con (-[1+ 0 ]) :* a) :+ d) :+ h))) :+ (((con (-[1+ 0 ]) :* a) :+ e) :+ h)) :+ f)) :+ ((((con (-[1+ 0 ]) :* a) :+ c) :+ (((con (-[1+ 0 ]) :* a) :+ e) :+ h)) :+ e)) := (c :+ (con (+ 3) :* ((((((((con (-[1+ 5 ]) :* a) :+ (con (+ 4) :* b)) :+ (con (+ 4) :* c)) :+ (con (+ 4) :* d)) :+ (con (+ 4) :* e)) :+ (con (+ 4) :* f)) :+ g) :+ (con (+ 5) :* h))))) refl a b c d e f g h

readCarry3 : ∀ (a b c d e f g h : ℤ) → ((((((a + ((+ 2) * b)) + f) + h) + ((((((+ 2) * c) + ((+ 2) * d)) + e) + ((+ 2) * f)) + g)) + ((+ 2) * ((((((+ 2) * ((((-[1+ 0 ]) * a) + d) + h)) + ((+ 2) * ((((-[1+ 0 ]) * a) + e) + h))) + e) + ((+ 2) * f)) + g))) + ((+ 2) * ((((((+ 2) * (((-[1+ 0 ]) * a) + b)) + ((+ 2) * (((-[1+ 0 ]) * a) + c))) + ((+ 2) * ((((-[1+ 0 ]) * a) + d) + h))) + ((((-[1+ 0 ]) * a) + e) + h)) + f))) ≡ (d + ((+ 3) * (((((((((-[1+ 6 ]) * a) + ((+ 2) * b)) + ((+ 2) * c)) + ((+ 3) * d)) + ((+ 3) * e)) + ((+ 3) * f)) + g) + ((+ 5) * h))))
readCarry3 a b c d e f g h = solve 8 (λ a b c d e f g h → ((((((a :+ (con (+ 2) :* b)) :+ f) :+ h) :+ (((((con (+ 2) :* c) :+ (con (+ 2) :* d)) :+ e) :+ (con (+ 2) :* f)) :+ g)) :+ (con (+ 2) :* (((((con (+ 2) :* (((con (-[1+ 0 ]) :* a) :+ d) :+ h)) :+ (con (+ 2) :* (((con (-[1+ 0 ]) :* a) :+ e) :+ h))) :+ e) :+ (con (+ 2) :* f)) :+ g))) :+ (con (+ 2) :* (((((con (+ 2) :* ((con (-[1+ 0 ]) :* a) :+ b)) :+ (con (+ 2) :* ((con (-[1+ 0 ]) :* a) :+ c))) :+ (con (+ 2) :* (((con (-[1+ 0 ]) :* a) :+ d) :+ h))) :+ (((con (-[1+ 0 ]) :* a) :+ e) :+ h)) :+ f))) := (d :+ (con (+ 3) :* ((((((((con (-[1+ 6 ]) :* a) :+ (con (+ 2) :* b)) :+ (con (+ 2) :* c)) :+ (con (+ 3) :* d)) :+ (con (+ 3) :* e)) :+ (con (+ 3) :* f)) :+ g) :+ (con (+ 5) :* h))))) refl a b c d e f g h

readCarry4 : ∀ (a b c d e f g h : ℤ) → ((((((+ 2) * (((a + ((+ 2) * b)) + f) + h)) + ((+ 2) * ((((((+ 2) * c) + ((+ 2) * d)) + e) + ((+ 2) * f)) + g))) + ((+ 2) * ((((((+ 2) * a) + ((+ 2) * b)) + ((+ 2) * c)) + d) + f))) + ((((((+ 2) * ((((-[1+ 0 ]) * a) + d) + h)) + ((+ 2) * ((((-[1+ 0 ]) * a) + e) + h))) + e) + ((+ 2) * f)) + g)) + ((+ 2) * ((((((+ 2) * (((-[1+ 0 ]) * a) + b)) + ((+ 2) * (((-[1+ 0 ]) * a) + c))) + ((+ 2) * ((((-[1+ 0 ]) * a) + d) + h))) + ((((-[1+ 0 ]) * a) + e) + h)) + f))) ≡ (e + ((+ 3) * (((((((((-[1+ 3 ]) * a) + ((+ 4) * b)) + ((+ 4) * c)) + ((+ 4) * d)) + ((+ 2) * e)) + ((+ 4) * f)) + g) + ((+ 4) * h))))
readCarry4 a b c d e f g h = solve 8 (λ a b c d e f g h → (((((con (+ 2) :* (((a :+ (con (+ 2) :* b)) :+ f) :+ h)) :+ (con (+ 2) :* (((((con (+ 2) :* c) :+ (con (+ 2) :* d)) :+ e) :+ (con (+ 2) :* f)) :+ g))) :+ (con (+ 2) :* (((((con (+ 2) :* a) :+ (con (+ 2) :* b)) :+ (con (+ 2) :* c)) :+ d) :+ f))) :+ (((((con (+ 2) :* (((con (-[1+ 0 ]) :* a) :+ d) :+ h)) :+ (con (+ 2) :* (((con (-[1+ 0 ]) :* a) :+ e) :+ h))) :+ e) :+ (con (+ 2) :* f)) :+ g)) :+ (con (+ 2) :* (((((con (+ 2) :* ((con (-[1+ 0 ]) :* a) :+ b)) :+ (con (+ 2) :* ((con (-[1+ 0 ]) :* a) :+ c))) :+ (con (+ 2) :* (((con (-[1+ 0 ]) :* a) :+ d) :+ h))) :+ (((con (-[1+ 0 ]) :* a) :+ e) :+ h)) :+ f))) := (e :+ (con (+ 3) :* ((((((((con (-[1+ 3 ]) :* a) :+ (con (+ 4) :* b)) :+ (con (+ 4) :* c)) :+ (con (+ 4) :* d)) :+ (con (+ 2) :* e)) :+ (con (+ 4) :* f)) :+ g) :+ (con (+ 4) :* h))))) refl a b c d e f g h

readCarry5 : ∀ (a b c d e f g h : ℤ) → ((((((+ 2) * ((((((+ 2) * c) + ((+ 2) * d)) + e) + ((+ 2) * f)) + g)) + ((((((+ 2) * a) + ((+ 2) * b)) + ((+ 2) * c)) + d) + f)) + ((+ 2) * ((((((-[1+ 0 ]) * a) + b) + ((+ 2) * (((-[1+ 0 ]) * a) + c))) + f) + h))) + ((((((+ 2) * ((((-[1+ 0 ]) * a) + d) + h)) + ((+ 2) * ((((-[1+ 0 ]) * a) + e) + h))) + e) + ((+ 2) * f)) + g)) + ((((((+ 2) * (((-[1+ 0 ]) * a) + b)) + ((+ 2) * (((-[1+ 0 ]) * a) + c))) + ((+ 2) * ((((-[1+ 0 ]) * a) + d) + h))) + ((((-[1+ 0 ]) * a) + e) + h)) + f)) ≡ (f + ((+ 3) * (((((((((-[1+ 4 ]) * a) + ((+ 2) * b)) + ((+ 4) * c)) + ((+ 3) * d)) + ((+ 2) * e)) + ((+ 3) * f)) + g) + ((+ 3) * h))))
readCarry5 a b c d e f g h = solve 8 (λ a b c d e f g h → (((((con (+ 2) :* (((((con (+ 2) :* c) :+ (con (+ 2) :* d)) :+ e) :+ (con (+ 2) :* f)) :+ g)) :+ (((((con (+ 2) :* a) :+ (con (+ 2) :* b)) :+ (con (+ 2) :* c)) :+ d) :+ f)) :+ (con (+ 2) :* (((((con (-[1+ 0 ]) :* a) :+ b) :+ (con (+ 2) :* ((con (-[1+ 0 ]) :* a) :+ c))) :+ f) :+ h))) :+ (((((con (+ 2) :* (((con (-[1+ 0 ]) :* a) :+ d) :+ h)) :+ (con (+ 2) :* (((con (-[1+ 0 ]) :* a) :+ e) :+ h))) :+ e) :+ (con (+ 2) :* f)) :+ g)) :+ (((((con (+ 2) :* ((con (-[1+ 0 ]) :* a) :+ b)) :+ (con (+ 2) :* ((con (-[1+ 0 ]) :* a) :+ c))) :+ (con (+ 2) :* (((con (-[1+ 0 ]) :* a) :+ d) :+ h))) :+ (((con (-[1+ 0 ]) :* a) :+ e) :+ h)) :+ f)) := (f :+ (con (+ 3) :* ((((((((con (-[1+ 4 ]) :* a) :+ (con (+ 2) :* b)) :+ (con (+ 4) :* c)) :+ (con (+ 3) :* d)) :+ (con (+ 2) :* e)) :+ (con (+ 3) :* f)) :+ g) :+ (con (+ 3) :* h))))) refl a b c d e f g h

readCarry6 : ∀ (a b c d e f g h : ℤ) → (((((((((((+ 2) * a) + ((+ 2) * b)) + ((+ 2) * c)) + d) + f) + ((+ 2) * ((b + d) + e))) + ((((((-[1+ 0 ]) * a) + b) + ((+ 2) * (((-[1+ 0 ]) * a) + c))) + f) + h)) + ((((((+ 2) * ((((-[1+ 0 ]) * a) + d) + h)) + ((+ 2) * ((((-[1+ 0 ]) * a) + e) + h))) + e) + ((+ 2) * f)) + g)) + ((+ 2) * ((((((+ 2) * (((-[1+ 0 ]) * a) + b)) + ((+ 2) * (((-[1+ 0 ]) * a) + c))) + ((+ 2) * ((((-[1+ 0 ]) * a) + d) + h))) + ((((-[1+ 0 ]) * a) + e) + h)) + f))) + (((((-[1+ 0 ]) * a) + c) + ((((-[1+ 0 ]) * a) + e) + h)) + e)) ≡ (g + ((+ 3) * ((((((((-[1+ 6 ]) * a) + ((+ 3) * b)) + ((+ 3) * c)) + ((+ 3) * d)) + ((+ 3) * e)) + ((+ 2) * f)) + ((+ 4) * h))))
readCarry6 a b c d e f g h = solve 8 (λ a b c d e f g h → ((((((((((con (+ 2) :* a) :+ (con (+ 2) :* b)) :+ (con (+ 2) :* c)) :+ d) :+ f) :+ (con (+ 2) :* ((b :+ d) :+ e))) :+ (((((con (-[1+ 0 ]) :* a) :+ b) :+ (con (+ 2) :* ((con (-[1+ 0 ]) :* a) :+ c))) :+ f) :+ h)) :+ (((((con (+ 2) :* (((con (-[1+ 0 ]) :* a) :+ d) :+ h)) :+ (con (+ 2) :* (((con (-[1+ 0 ]) :* a) :+ e) :+ h))) :+ e) :+ (con (+ 2) :* f)) :+ g)) :+ (con (+ 2) :* (((((con (+ 2) :* ((con (-[1+ 0 ]) :* a) :+ b)) :+ (con (+ 2) :* ((con (-[1+ 0 ]) :* a) :+ c))) :+ (con (+ 2) :* (((con (-[1+ 0 ]) :* a) :+ d) :+ h))) :+ (((con (-[1+ 0 ]) :* a) :+ e) :+ h)) :+ f))) :+ ((((con (-[1+ 0 ]) :* a) :+ c) :+ (((con (-[1+ 0 ]) :* a) :+ e) :+ h)) :+ e)) := (g :+ (con (+ 3) :* (((((((con (-[1+ 6 ]) :* a) :+ (con (+ 3) :* b)) :+ (con (+ 3) :* c)) :+ (con (+ 3) :* d)) :+ (con (+ 3) :* e)) :+ (con (+ 2) :* f)) :+ (con (+ 4) :* h))))) refl a b c d e f g h

readCarry7 : ∀ (a b c d e f g h : ℤ) → (((((((((a + ((+ 2) * b)) + f) + h) + ((+ 2) * ((((((+ 2) * c) + ((+ 2) * d)) + e) + ((+ 2) * f)) + g))) + ((b + d) + e)) + ((((((-[1+ 0 ]) * a) + b) + ((+ 2) * (((-[1+ 0 ]) * a) + c))) + f) + h)) + ((((((+ 2) * ((((-[1+ 0 ]) * a) + d) + h)) + ((+ 2) * ((((-[1+ 0 ]) * a) + e) + h))) + e) + ((+ 2) * f)) + g)) + ((((((+ 2) * (((-[1+ 0 ]) * a) + b)) + ((+ 2) * (((-[1+ 0 ]) * a) + c))) + ((+ 2) * ((((-[1+ 0 ]) * a) + d) + h))) + ((((-[1+ 0 ]) * a) + e) + h)) + f)) + (((((-[1+ 0 ]) * a) + c) + ((((-[1+ 0 ]) * a) + e) + h)) + e)) ≡ (h + ((+ 3) * (((((((((-[1+ 4 ]) * a) + ((+ 2) * b)) + ((+ 3) * c)) + ((+ 3) * d)) + ((+ 3) * e)) + ((+ 3) * f)) + g) + ((+ 3) * h))))
readCarry7 a b c d e f g h = solve 8 (λ a b c d e f g h → (((((((((a :+ (con (+ 2) :* b)) :+ f) :+ h) :+ (con (+ 2) :* (((((con (+ 2) :* c) :+ (con (+ 2) :* d)) :+ e) :+ (con (+ 2) :* f)) :+ g))) :+ ((b :+ d) :+ e)) :+ (((((con (-[1+ 0 ]) :* a) :+ b) :+ (con (+ 2) :* ((con (-[1+ 0 ]) :* a) :+ c))) :+ f) :+ h)) :+ (((((con (+ 2) :* (((con (-[1+ 0 ]) :* a) :+ d) :+ h)) :+ (con (+ 2) :* (((con (-[1+ 0 ]) :* a) :+ e) :+ h))) :+ e) :+ (con (+ 2) :* f)) :+ g)) :+ (((((con (+ 2) :* ((con (-[1+ 0 ]) :* a) :+ b)) :+ (con (+ 2) :* ((con (-[1+ 0 ]) :* a) :+ c))) :+ (con (+ 2) :* (((con (-[1+ 0 ]) :* a) :+ d) :+ h))) :+ (((con (-[1+ 0 ]) :* a) :+ e) :+ h)) :+ f)) :+ ((((con (-[1+ 0 ]) :* a) :+ c) :+ (((con (-[1+ 0 ]) :* a) :+ e) :+ h)) :+ e)) := (h :+ (con (+ 3) :* ((((((((con (-[1+ 4 ]) :* a) :+ (con (+ 2) :* b)) :+ (con (+ 3) :* c)) :+ (con (+ 3) :* d)) :+ (con (+ 3) :* e)) :+ (con (+ 3) :* f)) :+ g) :+ (con (+ 3) :* h))))) refl a b c d e f g h

readCarry : (x : H.Lattice) →
  readInteger (H.originalU x) (H.originalU (future x)) ≡
    H.addZ x (N.scaleZ (+ 3) (carry x))
readCarry (v8 a b c d e f g h) = v8Cong
  (readCarry0 a b c d e f g h)
  (readCarry1 a b c d e f g h)
  (readCarry2 a b c d e f g h)
  (readCarry3 a b c d e f g h)
  (readCarry4 a b c d e f g h)
  (readCarry5 a b c d e f g h)
  (readCarry6 a b c d e f g h)
  (readCarry7 a b c d e f g h)

modCarry : (x k : H.Lattice) → R.mod3 (H.addZ x (N.scaleZ (+ 3) k)) ≡ R.mod3 x
modCarry (v8 a b c d e f g h) (v8 i j k l m n o p)
  rewrite H.residueCarry a i | H.residueCarry b j | H.residueCarry c k
    | H.residueCarry d l | H.residueCarry e m | H.residueCarry f n
    | H.residueCarry g o | H.residueCarry h p = refl

-- Exact recovery modulo three, not an assertion of whole integer recovery.
readExact : (x : H.Lattice) →
  readFuture (R.originalQuotient x) (R.originalQuotient (future x)) ≡ R.mod3 x
readExact x = trans
  (cong₂ readFuture (sym (R.uRes x)) (sym (R.uRes (future x))))
  (trans (sym (readResidues (H.originalU x) (H.originalU (future x))))
    (trans (cong R.mod3 (readCarry x)) (modCarry x (carry x))))

jointMod : (x y : H.Lattice) → observe x ≡ observe y → R.mod3 x ≡ R.mod3 y
jointMod x y p = trans (sym (readExact x))
  (trans (cong (λ { (a , b) → readFuture a b }) p) (readExact y))

-- The reverse direction has an explicit integer carry witness.
resFinEqual : ∀ x y → R.res x ≡ R.res y → H.residue x ≡ H.residue y
resFinEqual x y p = trans (sym (R.finLeft (H.residue x)))
  (trans (cong R.toFin p) (R.finLeft (H.residue y)))

resDifference : ∀ x y → R.res x ≡ R.res y →
  x + (+ 3) * ((y /ℕ 3) + (-[1+ 0 ]) * (x /ℕ 3)) ≡ y
resDifference x y p =
  trans (cong (λ a → a + (+ 3) * ((y /ℕ 3) + (-[1+ 0 ]) * (x /ℕ 3))) (D.residueEquation x))
    (trans (solve 3 (λ a b c →
      (a :+ b :* con (+ 3)) :+ con (+ 3) :* (c :+ con (-[1+ 0 ]) :* b)
      := a :+ c :* con (+ 3)) refl (T.emb (H.residue x)) (x /ℕ 3) (y /ℕ 3))
      (trans (cong (λ d → T.emb d + (y /ℕ 3) * (+ 3)) (resFinEqual x y p))
        (sym (D.residueEquation y))))

carryDifference : H.Lattice → H.Lattice → H.Lattice
carryDifference (v8 a b c d e f g h) (v8 i j k l m n o p) = v8
  ((i /ℕ 3) + (-[1+ 0 ]) * (a /ℕ 3))
  ((j /ℕ 3) + (-[1+ 0 ]) * (b /ℕ 3))
  ((k /ℕ 3) + (-[1+ 0 ]) * (c /ℕ 3))
  ((l /ℕ 3) + (-[1+ 0 ]) * (d /ℕ 3))
  ((m /ℕ 3) + (-[1+ 0 ]) * (e /ℕ 3))
  ((n /ℕ 3) + (-[1+ 0 ]) * (f /ℕ 3))
  ((o /ℕ 3) + (-[1+ 0 ]) * (g /ℕ 3))
  ((p /ℕ 3) + (-[1+ 0 ]) * (h /ℕ 3))

modWitness : (x y : H.Lattice) → R.mod3 x ≡ R.mod3 y →
  H.addZ x (N.scaleZ (+ 3) (carryDifference x y)) ≡ y
modWitness (v8 a b c d e f g h) (v8 i j k l m n o p) q = v8Cong
  (resDifference a i (cong U.x0 q))
  (resDifference b j (cong U.x1 q))
  (resDifference c k (cong U.x2 q))
  (resDifference d l (cong U.x3 q))
  (resDifference e m (cong U.x4 q))
  (resDifference f n (cong U.x5 q))
  (resDifference g o (cong U.x6 q))
  (resDifference h p (cong U.x7 q))

jointWitness : (x y : H.Lattice) → observe x ≡ observe y →
  Σ H.Lattice (λ z → H.addZ x (N.scaleZ (+ 3) z) ≡ y)
jointWitness x y p = carryDifference x y , modWitness x y (jointMod x y p)
