module DASHI.Cognition.Teleodynamics.T5E8RamifiedHistoryExact where

-- Johl Brown / DASHI: concrete receiver for original E8 module and
-- original Fourier ramified digit induction (#1576, 723c632e).
-- Eisenstein arithmetic and CRT are classical; source-written, not checked.

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Data.Integer.DivMod using (_/ℕ_)
import DASHI.Analysis.GeometricFourierTriangularQuotientExact as T
open import Data.Integer using (ℤ; +_; -[1+_]; _+_; _*_)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Vec using (Vec; []; _∷_)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; sym; trans)
open import Data.Integer.Solver using (module +-*-Solver)
open +-*-Solver using (solve; con; _:+_; _:*_; _:=_)
import DASHI.Cognition.Teleodynamics.T5E8DirectionalLatticeExact as E
import DASHI.Analysis.GeometricFourierRamifiedDigitInductionExact as R
import DASHI.Analysis.GeometricFourierPackedAlgebraExact as A

open E using (V8; v8; v8Cong)
Lattice : Set
Lattice = V8 ℤ

smith : Lattice → Lattice
smith (v8 a b c d e f g h) = v8
  (a + ((-[1+ 0 ]) * f))
  ((a + ((-[1+ 1 ]) * f)) + g)
  ((b + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h))
  ((b + ((-[1+ 1 ]) * g)) + ((-[1+ 0 ]) * h))
  ((c + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * h))
  (((c + ((-[1+ 1 ]) * e)) + f) + ((-[1+ 0 ]) * h))
  ((d + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * g))
  (((d + ((-[1+ 1 ]) * e)) + ((-[1+ 0 ]) * g)) + h)

unSmith : Lattice → Lattice
unSmith (v8 a b c d e f g h) = v8
  (((((+ 2) * a) + ((-[1+ 0 ]) * b)) + c) + ((-[1+ 0 ]) * d))
  (((((((a + ((-[1+ 0 ]) * b)) + ((+ 3) * c)) + ((-[1+ 1 ]) * d)) + e) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + h)
  (((((((((+ 2) * a) + ((-[1+ 1 ]) * b)) + ((+ 2) * c)) + ((-[1+ 1 ]) * d)) + ((+ 3) * e)) + ((-[1+ 1 ]) * f)) + ((-[1+ 0 ]) * g)) + h)
  ((((((a + ((-[1+ 0 ]) * b)) + ((+ 2) * c)) + ((-[1+ 1 ]) * d)) + e) + ((-[1+ 0 ]) * f)) + g)
  (((((a + ((-[1+ 0 ]) * b)) + c) + ((-[1+ 0 ]) * d)) + e) + ((-[1+ 0 ]) * f))
  (((a + ((-[1+ 0 ]) * b)) + c) + ((-[1+ 0 ]) * d))
  (c + ((-[1+ 0 ]) * d))
  (((((((a + ((-[1+ 0 ]) * b)) + c) + ((-[1+ 0 ]) * d)) + e) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + h)

lam8 : Lattice → Lattice
lam8 (v8 a b c d e f g h) = v8
  b
  (((-[1+ 2 ]) * a) + ((+ 3) * b))
  d
  (((-[1+ 2 ]) * c) + ((+ 3) * d))
  f
  (((-[1+ 2 ]) * e) + ((+ 3) * f))
  h
  (((-[1+ 2 ]) * g) + ((+ 3) * h))

smithLeft0 : ∀ (a b c d e f g h : ℤ) → (((((+ 2) * (a + ((-[1+ 0 ]) * f))) + ((-[1+ 0 ]) * ((a + ((-[1+ 1 ]) * f)) + g))) + ((b + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h))) + ((-[1+ 0 ]) * ((b + ((-[1+ 1 ]) * g)) + ((-[1+ 0 ]) * h)))) ≡ a
smithLeft0 a b c d e f g h = solve 8 (λ a b c d e f g h → ((((con (+ 2) :* (a :+ (con (-[1+ 0 ]) :* f))) :+ (con (-[1+ 0 ]) :* ((a :+ (con (-[1+ 1 ]) :* f)) :+ g))) :+ ((b :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h))) :+ (con (-[1+ 0 ]) :* ((b :+ (con (-[1+ 1 ]) :* g)) :+ (con (-[1+ 0 ]) :* h)))) := a) refl a b c d e f g h

smithLeft1 : ∀ (a b c d e f g h : ℤ) → ((((((((a + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * ((a + ((-[1+ 1 ]) * f)) + g))) + ((+ 3) * ((b + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h)))) + ((-[1+ 1 ]) * ((b + ((-[1+ 1 ]) * g)) + ((-[1+ 0 ]) * h)))) + ((c + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * h))) + ((-[1+ 0 ]) * (((c + ((-[1+ 1 ]) * e)) + f) + ((-[1+ 0 ]) * h)))) + ((-[1+ 0 ]) * ((d + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * g)))) + (((d + ((-[1+ 1 ]) * e)) + ((-[1+ 0 ]) * g)) + h)) ≡ b
smithLeft1 a b c d e f g h = solve 8 (λ a b c d e f g h → ((((((((a :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* ((a :+ (con (-[1+ 1 ]) :* f)) :+ g))) :+ (con (+ 3) :* ((b :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h)))) :+ (con (-[1+ 1 ]) :* ((b :+ (con (-[1+ 1 ]) :* g)) :+ (con (-[1+ 0 ]) :* h)))) :+ ((c :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* h))) :+ (con (-[1+ 0 ]) :* (((c :+ (con (-[1+ 1 ]) :* e)) :+ f) :+ (con (-[1+ 0 ]) :* h)))) :+ (con (-[1+ 0 ]) :* ((d :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* g)))) :+ (((d :+ (con (-[1+ 1 ]) :* e)) :+ (con (-[1+ 0 ]) :* g)) :+ h)) := b) refl a b c d e f g h

smithLeft2 : ∀ (a b c d e f g h : ℤ) → (((((((((+ 2) * (a + ((-[1+ 0 ]) * f))) + ((-[1+ 1 ]) * ((a + ((-[1+ 1 ]) * f)) + g))) + ((+ 2) * ((b + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h)))) + ((-[1+ 1 ]) * ((b + ((-[1+ 1 ]) * g)) + ((-[1+ 0 ]) * h)))) + ((+ 3) * ((c + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * h)))) + ((-[1+ 1 ]) * (((c + ((-[1+ 1 ]) * e)) + f) + ((-[1+ 0 ]) * h)))) + ((-[1+ 0 ]) * ((d + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * g)))) + (((d + ((-[1+ 1 ]) * e)) + ((-[1+ 0 ]) * g)) + h)) ≡ c
smithLeft2 a b c d e f g h = solve 8 (λ a b c d e f g h → ((((((((con (+ 2) :* (a :+ (con (-[1+ 0 ]) :* f))) :+ (con (-[1+ 1 ]) :* ((a :+ (con (-[1+ 1 ]) :* f)) :+ g))) :+ (con (+ 2) :* ((b :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h)))) :+ (con (-[1+ 1 ]) :* ((b :+ (con (-[1+ 1 ]) :* g)) :+ (con (-[1+ 0 ]) :* h)))) :+ (con (+ 3) :* ((c :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* h)))) :+ (con (-[1+ 1 ]) :* (((c :+ (con (-[1+ 1 ]) :* e)) :+ f) :+ (con (-[1+ 0 ]) :* h)))) :+ (con (-[1+ 0 ]) :* ((d :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* g)))) :+ (((d :+ (con (-[1+ 1 ]) :* e)) :+ (con (-[1+ 0 ]) :* g)) :+ h)) := c) refl a b c d e f g h

smithLeft3 : ∀ (a b c d e f g h : ℤ) → (((((((a + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * ((a + ((-[1+ 1 ]) * f)) + g))) + ((+ 2) * ((b + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h)))) + ((-[1+ 1 ]) * ((b + ((-[1+ 1 ]) * g)) + ((-[1+ 0 ]) * h)))) + ((c + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * h))) + ((-[1+ 0 ]) * (((c + ((-[1+ 1 ]) * e)) + f) + ((-[1+ 0 ]) * h)))) + ((d + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * g))) ≡ d
smithLeft3 a b c d e f g h = solve 8 (λ a b c d e f g h → (((((((a :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* ((a :+ (con (-[1+ 1 ]) :* f)) :+ g))) :+ (con (+ 2) :* ((b :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h)))) :+ (con (-[1+ 1 ]) :* ((b :+ (con (-[1+ 1 ]) :* g)) :+ (con (-[1+ 0 ]) :* h)))) :+ ((c :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* h))) :+ (con (-[1+ 0 ]) :* (((c :+ (con (-[1+ 1 ]) :* e)) :+ f) :+ (con (-[1+ 0 ]) :* h)))) :+ ((d :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* g))) := d) refl a b c d e f g h

smithLeft4 : ∀ (a b c d e f g h : ℤ) → ((((((a + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * ((a + ((-[1+ 1 ]) * f)) + g))) + ((b + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h))) + ((-[1+ 0 ]) * ((b + ((-[1+ 1 ]) * g)) + ((-[1+ 0 ]) * h)))) + ((c + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * h))) + ((-[1+ 0 ]) * (((c + ((-[1+ 1 ]) * e)) + f) + ((-[1+ 0 ]) * h)))) ≡ e
smithLeft4 a b c d e f g h = solve 8 (λ a b c d e f g h → ((((((a :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* ((a :+ (con (-[1+ 1 ]) :* f)) :+ g))) :+ ((b :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h))) :+ (con (-[1+ 0 ]) :* ((b :+ (con (-[1+ 1 ]) :* g)) :+ (con (-[1+ 0 ]) :* h)))) :+ ((c :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* h))) :+ (con (-[1+ 0 ]) :* (((c :+ (con (-[1+ 1 ]) :* e)) :+ f) :+ (con (-[1+ 0 ]) :* h)))) := e) refl a b c d e f g h

smithLeft5 : ∀ (a b c d e f g h : ℤ) → ((((a + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * ((a + ((-[1+ 1 ]) * f)) + g))) + ((b + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h))) + ((-[1+ 0 ]) * ((b + ((-[1+ 1 ]) * g)) + ((-[1+ 0 ]) * h)))) ≡ f
smithLeft5 a b c d e f g h = solve 8 (λ a b c d e f g h → ((((a :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* ((a :+ (con (-[1+ 1 ]) :* f)) :+ g))) :+ ((b :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h))) :+ (con (-[1+ 0 ]) :* ((b :+ (con (-[1+ 1 ]) :* g)) :+ (con (-[1+ 0 ]) :* h)))) := f) refl a b c d e f g h

smithLeft6 : ∀ (a b c d e f g h : ℤ) → (((b + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h)) + ((-[1+ 0 ]) * ((b + ((-[1+ 1 ]) * g)) + ((-[1+ 0 ]) * h)))) ≡ g
smithLeft6 a b c d e f g h = solve 8 (λ a b c d e f g h → (((b :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h)) :+ (con (-[1+ 0 ]) :* ((b :+ (con (-[1+ 1 ]) :* g)) :+ (con (-[1+ 0 ]) :* h)))) := g) refl a b c d e f g h

smithLeft7 : ∀ (a b c d e f g h : ℤ) → ((((((((a + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * ((a + ((-[1+ 1 ]) * f)) + g))) + ((b + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h))) + ((-[1+ 0 ]) * ((b + ((-[1+ 1 ]) * g)) + ((-[1+ 0 ]) * h)))) + ((c + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * h))) + ((-[1+ 0 ]) * (((c + ((-[1+ 1 ]) * e)) + f) + ((-[1+ 0 ]) * h)))) + ((-[1+ 0 ]) * ((d + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * g)))) + (((d + ((-[1+ 1 ]) * e)) + ((-[1+ 0 ]) * g)) + h)) ≡ h
smithLeft7 a b c d e f g h = solve 8 (λ a b c d e f g h → ((((((((a :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* ((a :+ (con (-[1+ 1 ]) :* f)) :+ g))) :+ ((b :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h))) :+ (con (-[1+ 0 ]) :* ((b :+ (con (-[1+ 1 ]) :* g)) :+ (con (-[1+ 0 ]) :* h)))) :+ ((c :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* h))) :+ (con (-[1+ 0 ]) :* (((c :+ (con (-[1+ 1 ]) :* e)) :+ f) :+ (con (-[1+ 0 ]) :* h)))) :+ (con (-[1+ 0 ]) :* ((d :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* g)))) :+ (((d :+ (con (-[1+ 1 ]) :* e)) :+ (con (-[1+ 0 ]) :* g)) :+ h)) := h) refl a b c d e f g h

smithLeft : (x : Lattice) → (unSmith (smith x)) ≡ x
smithLeft (v8 a b c d e f g h) = v8Cong
  (smithLeft0 a b c d e f g h)
  (smithLeft1 a b c d e f g h)
  (smithLeft2 a b c d e f g h)
  (smithLeft3 a b c d e f g h)
  (smithLeft4 a b c d e f g h)
  (smithLeft5 a b c d e f g h)
  (smithLeft6 a b c d e f g h)
  (smithLeft7 a b c d e f g h)

smithRight0 : ∀ (a b c d e f g h : ℤ) → ((((((+ 2) * a) + ((-[1+ 0 ]) * b)) + c) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * (((a + ((-[1+ 0 ]) * b)) + c) + ((-[1+ 0 ]) * d)))) ≡ a
smithRight0 a b c d e f g h = solve 8 (λ a b c d e f g h → (((((con (+ 2) :* a) :+ (con (-[1+ 0 ]) :* b)) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* (((a :+ (con (-[1+ 0 ]) :* b)) :+ c) :+ (con (-[1+ 0 ]) :* d)))) := a) refl a b c d e f g h

smithRight1 : ∀ (a b c d e f g h : ℤ) → (((((((+ 2) * a) + ((-[1+ 0 ]) * b)) + c) + ((-[1+ 0 ]) * d)) + ((-[1+ 1 ]) * (((a + ((-[1+ 0 ]) * b)) + c) + ((-[1+ 0 ]) * d)))) + (c + ((-[1+ 0 ]) * d))) ≡ b
smithRight1 a b c d e f g h = solve 8 (λ a b c d e f g h → ((((((con (+ 2) :* a) :+ (con (-[1+ 0 ]) :* b)) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 1 ]) :* (((a :+ (con (-[1+ 0 ]) :* b)) :+ c) :+ (con (-[1+ 0 ]) :* d)))) :+ (c :+ (con (-[1+ 0 ]) :* d))) := b) refl a b c d e f g h

smithRight2 : ∀ (a b c d e f g h : ℤ) → (((((((((a + ((-[1+ 0 ]) * b)) + ((+ 3) * c)) + ((-[1+ 1 ]) * d)) + e) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + h) + ((-[1+ 0 ]) * (c + ((-[1+ 0 ]) * d)))) + ((-[1+ 0 ]) * (((((((a + ((-[1+ 0 ]) * b)) + c) + ((-[1+ 0 ]) * d)) + e) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + h))) ≡ c
smithRight2 a b c d e f g h = solve 8 (λ a b c d e f g h → (((((((((a :+ (con (-[1+ 0 ]) :* b)) :+ (con (+ 3) :* c)) :+ (con (-[1+ 1 ]) :* d)) :+ e) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ h) :+ (con (-[1+ 0 ]) :* (c :+ (con (-[1+ 0 ]) :* d)))) :+ (con (-[1+ 0 ]) :* (((((((a :+ (con (-[1+ 0 ]) :* b)) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ e) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ h))) := c) refl a b c d e f g h

smithRight3 : ∀ (a b c d e f g h : ℤ) → (((((((((a + ((-[1+ 0 ]) * b)) + ((+ 3) * c)) + ((-[1+ 1 ]) * d)) + e) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + h) + ((-[1+ 1 ]) * (c + ((-[1+ 0 ]) * d)))) + ((-[1+ 0 ]) * (((((((a + ((-[1+ 0 ]) * b)) + c) + ((-[1+ 0 ]) * d)) + e) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + h))) ≡ d
smithRight3 a b c d e f g h = solve 8 (λ a b c d e f g h → (((((((((a :+ (con (-[1+ 0 ]) :* b)) :+ (con (+ 3) :* c)) :+ (con (-[1+ 1 ]) :* d)) :+ e) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ h) :+ (con (-[1+ 1 ]) :* (c :+ (con (-[1+ 0 ]) :* d)))) :+ (con (-[1+ 0 ]) :* (((((((a :+ (con (-[1+ 0 ]) :* b)) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ e) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ h))) := d) refl a b c d e f g h

smithRight4 : ∀ (a b c d e f g h : ℤ) → (((((((((((+ 2) * a) + ((-[1+ 1 ]) * b)) + ((+ 2) * c)) + ((-[1+ 1 ]) * d)) + ((+ 3) * e)) + ((-[1+ 1 ]) * f)) + ((-[1+ 0 ]) * g)) + h) + ((-[1+ 0 ]) * (((((a + ((-[1+ 0 ]) * b)) + c) + ((-[1+ 0 ]) * d)) + e) + ((-[1+ 0 ]) * f)))) + ((-[1+ 0 ]) * (((((((a + ((-[1+ 0 ]) * b)) + c) + ((-[1+ 0 ]) * d)) + e) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + h))) ≡ e
smithRight4 a b c d e f g h = solve 8 (λ a b c d e f g h → ((((((((((con (+ 2) :* a) :+ (con (-[1+ 1 ]) :* b)) :+ (con (+ 2) :* c)) :+ (con (-[1+ 1 ]) :* d)) :+ (con (+ 3) :* e)) :+ (con (-[1+ 1 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ h) :+ (con (-[1+ 0 ]) :* (((((a :+ (con (-[1+ 0 ]) :* b)) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ e) :+ (con (-[1+ 0 ]) :* f)))) :+ (con (-[1+ 0 ]) :* (((((((a :+ (con (-[1+ 0 ]) :* b)) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ e) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ h))) := e) refl a b c d e f g h

smithRight5 : ∀ (a b c d e f g h : ℤ) → ((((((((((((+ 2) * a) + ((-[1+ 1 ]) * b)) + ((+ 2) * c)) + ((-[1+ 1 ]) * d)) + ((+ 3) * e)) + ((-[1+ 1 ]) * f)) + ((-[1+ 0 ]) * g)) + h) + ((-[1+ 1 ]) * (((((a + ((-[1+ 0 ]) * b)) + c) + ((-[1+ 0 ]) * d)) + e) + ((-[1+ 0 ]) * f)))) + (((a + ((-[1+ 0 ]) * b)) + c) + ((-[1+ 0 ]) * d))) + ((-[1+ 0 ]) * (((((((a + ((-[1+ 0 ]) * b)) + c) + ((-[1+ 0 ]) * d)) + e) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + h))) ≡ f
smithRight5 a b c d e f g h = solve 8 (λ a b c d e f g h → (((((((((((con (+ 2) :* a) :+ (con (-[1+ 1 ]) :* b)) :+ (con (+ 2) :* c)) :+ (con (-[1+ 1 ]) :* d)) :+ (con (+ 3) :* e)) :+ (con (-[1+ 1 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ h) :+ (con (-[1+ 1 ]) :* (((((a :+ (con (-[1+ 0 ]) :* b)) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ e) :+ (con (-[1+ 0 ]) :* f)))) :+ (((a :+ (con (-[1+ 0 ]) :* b)) :+ c) :+ (con (-[1+ 0 ]) :* d))) :+ (con (-[1+ 0 ]) :* (((((((a :+ (con (-[1+ 0 ]) :* b)) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ e) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ h))) := f) refl a b c d e f g h

smithRight6 : ∀ (a b c d e f g h : ℤ) → ((((((((a + ((-[1+ 0 ]) * b)) + ((+ 2) * c)) + ((-[1+ 1 ]) * d)) + e) + ((-[1+ 0 ]) * f)) + g) + ((-[1+ 0 ]) * (((((a + ((-[1+ 0 ]) * b)) + c) + ((-[1+ 0 ]) * d)) + e) + ((-[1+ 0 ]) * f)))) + ((-[1+ 0 ]) * (c + ((-[1+ 0 ]) * d)))) ≡ g
smithRight6 a b c d e f g h = solve 8 (λ a b c d e f g h → ((((((((a :+ (con (-[1+ 0 ]) :* b)) :+ (con (+ 2) :* c)) :+ (con (-[1+ 1 ]) :* d)) :+ e) :+ (con (-[1+ 0 ]) :* f)) :+ g) :+ (con (-[1+ 0 ]) :* (((((a :+ (con (-[1+ 0 ]) :* b)) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ e) :+ (con (-[1+ 0 ]) :* f)))) :+ (con (-[1+ 0 ]) :* (c :+ (con (-[1+ 0 ]) :* d)))) := g) refl a b c d e f g h

smithRight7 : ∀ (a b c d e f g h : ℤ) → (((((((((a + ((-[1+ 0 ]) * b)) + ((+ 2) * c)) + ((-[1+ 1 ]) * d)) + e) + ((-[1+ 0 ]) * f)) + g) + ((-[1+ 1 ]) * (((((a + ((-[1+ 0 ]) * b)) + c) + ((-[1+ 0 ]) * d)) + e) + ((-[1+ 0 ]) * f)))) + ((-[1+ 0 ]) * (c + ((-[1+ 0 ]) * d)))) + (((((((a + ((-[1+ 0 ]) * b)) + c) + ((-[1+ 0 ]) * d)) + e) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + h)) ≡ h
smithRight7 a b c d e f g h = solve 8 (λ a b c d e f g h → (((((((((a :+ (con (-[1+ 0 ]) :* b)) :+ (con (+ 2) :* c)) :+ (con (-[1+ 1 ]) :* d)) :+ e) :+ (con (-[1+ 0 ]) :* f)) :+ g) :+ (con (-[1+ 1 ]) :* (((((a :+ (con (-[1+ 0 ]) :* b)) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ e) :+ (con (-[1+ 0 ]) :* f)))) :+ (con (-[1+ 0 ]) :* (c :+ (con (-[1+ 0 ]) :* d)))) :+ (((((((a :+ (con (-[1+ 0 ]) :* b)) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ e) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ h)) := h) refl a b c d e f g h

smithRight : (x : Lattice) → (smith (unSmith x)) ≡ x
smithRight (v8 a b c d e f g h) = v8Cong
  (smithRight0 a b c d e f g h)
  (smithRight1 a b c d e f g h)
  (smithRight2 a b c d e f g h)
  (smithRight3 a b c d e f g h)
  (smithRight4 a b c d e f g h)
  (smithRight5 a b c d e f g h)
  (smithRight6 a b c d e f g h)
  (smithRight7 a b c d e f g h)

refineConjugacy0 : ∀ (a b c d e f g h : ℤ) → ((((((+ 2) * a) + b) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * h)) + ((-[1+ 0 ]) * ((((a + b) + f) + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h)))) ≡ ((a + ((-[1+ 1 ]) * f)) + g)
refineConjugacy0 a b c d e f g h = solve 8 (λ a b c d e f g h → (((((con (+ 2) :* a) :+ b) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* h)) :+ (con (-[1+ 0 ]) :* ((((a :+ b) :+ f) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h)))) := ((a :+ (con (-[1+ 1 ]) :* f)) :+ g)) refl a b c d e f g h

refineConjugacy1 : ∀ (a b c d e f g h : ℤ) → (((((((+ 2) * a) + b) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * h)) + ((-[1+ 1 ]) * ((((a + b) + f) + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h)))) + ((b + g) + ((-[1+ 0 ]) * h))) ≡ (((-[1+ 2 ]) * (a + ((-[1+ 0 ]) * f))) + ((+ 3) * ((a + ((-[1+ 1 ]) * f)) + g)))
refineConjugacy1 a b c d e f g h = solve 8 (λ a b c d e f g h → ((((((con (+ 2) :* a) :+ b) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* h)) :+ (con (-[1+ 1 ]) :* ((((a :+ b) :+ f) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h)))) :+ ((b :+ g) :+ (con (-[1+ 0 ]) :* h))) := ((con (-[1+ 2 ]) :* (a :+ (con (-[1+ 0 ]) :* f))) :+ (con (+ 3) :* ((a :+ (con (-[1+ 1 ]) :* f)) :+ g)))) refl a b c d e f g h

refineConjugacy2 : ∀ (a b c d e f g h : ℤ) → ((((((((a + ((+ 3) * b)) + c) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h)) + ((-[1+ 0 ]) * ((b + g) + ((-[1+ 0 ]) * h)))) + ((-[1+ 0 ]) * ((((a + b) + c) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * f)))) ≡ ((b + ((-[1+ 1 ]) * g)) + ((-[1+ 0 ]) * h))
refineConjugacy2 a b c d e f g h = solve 8 (λ a b c d e f g h → ((((((((a :+ (con (+ 3) :* b)) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h)) :+ (con (-[1+ 0 ]) :* ((b :+ g) :+ (con (-[1+ 0 ]) :* h)))) :+ (con (-[1+ 0 ]) :* ((((a :+ b) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* f)))) := ((b :+ (con (-[1+ 1 ]) :* g)) :+ (con (-[1+ 0 ]) :* h))) refl a b c d e f g h

refineConjugacy3 : ∀ (a b c d e f g h : ℤ) → ((((((((a + ((+ 3) * b)) + c) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h)) + ((-[1+ 1 ]) * ((b + g) + ((-[1+ 0 ]) * h)))) + ((-[1+ 0 ]) * ((((a + b) + c) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * f)))) ≡ (((-[1+ 2 ]) * ((b + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h))) + ((+ 3) * ((b + ((-[1+ 1 ]) * g)) + ((-[1+ 0 ]) * h))))
refineConjugacy3 a b c d e f g h = solve 8 (λ a b c d e f g h → ((((((((a :+ (con (+ 3) :* b)) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h)) :+ (con (-[1+ 1 ]) :* ((b :+ g) :+ (con (-[1+ 0 ]) :* h)))) :+ (con (-[1+ 0 ]) :* ((((a :+ b) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* f)))) := ((con (-[1+ 2 ]) :* ((b :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h))) :+ (con (+ 3) :* ((b :+ (con (-[1+ 1 ]) :* g)) :+ (con (-[1+ 0 ]) :* h))))) refl a b c d e f g h

refineConjugacy4 : ∀ (a b c d e f g h : ℤ) → (((((((((((+ 2) * a) + ((+ 2) * b)) + ((+ 3) * c)) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 2 ]) * h)) + ((-[1+ 0 ]) * ((((((a + b) + c) + e) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h)))) + ((-[1+ 0 ]) * ((((a + b) + c) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * f)))) ≡ (((c + ((-[1+ 1 ]) * e)) + f) + ((-[1+ 0 ]) * h))
refineConjugacy4 a b c d e f g h = solve 8 (λ a b c d e f g h → ((((((((((con (+ 2) :* a) :+ (con (+ 2) :* b)) :+ (con (+ 3) :* c)) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 2 ]) :* h)) :+ (con (-[1+ 0 ]) :* ((((((a :+ b) :+ c) :+ e) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h)))) :+ (con (-[1+ 0 ]) :* ((((a :+ b) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* f)))) := (((c :+ (con (-[1+ 1 ]) :* e)) :+ f) :+ (con (-[1+ 0 ]) :* h))) refl a b c d e f g h

refineConjugacy5 : ∀ (a b c d e f g h : ℤ) → ((((((((((((+ 2) * a) + ((+ 2) * b)) + ((+ 3) * c)) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 2 ]) * h)) + ((-[1+ 1 ]) * ((((((a + b) + c) + e) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h)))) + ((((a + b) + f) + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h))) + ((-[1+ 0 ]) * ((((a + b) + c) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * f)))) ≡ (((-[1+ 2 ]) * ((c + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * h))) + ((+ 3) * (((c + ((-[1+ 1 ]) * e)) + f) + ((-[1+ 0 ]) * h))))
refineConjugacy5 a b c d e f g h = solve 8 (λ a b c d e f g h → (((((((((((con (+ 2) :* a) :+ (con (+ 2) :* b)) :+ (con (+ 3) :* c)) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 2 ]) :* h)) :+ (con (-[1+ 1 ]) :* ((((((a :+ b) :+ c) :+ e) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h)))) :+ ((((a :+ b) :+ f) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h))) :+ (con (-[1+ 0 ]) :* ((((a :+ b) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* f)))) := ((con (-[1+ 2 ]) :* ((c :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* h))) :+ (con (+ 3) :* (((c :+ (con (-[1+ 1 ]) :* e)) :+ f) :+ (con (-[1+ 0 ]) :* h))))) refl a b c d e f g h

refineConjugacy6 : ∀ (a b c d e f g h : ℤ) → (((((((((a + ((+ 2) * b)) + c) + d) + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h)) + ((-[1+ 0 ]) * ((((((a + b) + c) + e) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h)))) + ((-[1+ 0 ]) * ((b + g) + ((-[1+ 0 ]) * h)))) ≡ (((d + ((-[1+ 1 ]) * e)) + ((-[1+ 0 ]) * g)) + h)
refineConjugacy6 a b c d e f g h = solve 8 (λ a b c d e f g h → (((((((((a :+ (con (+ 2) :* b)) :+ c) :+ d) :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h)) :+ (con (-[1+ 0 ]) :* ((((((a :+ b) :+ c) :+ e) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h)))) :+ (con (-[1+ 0 ]) :* ((b :+ g) :+ (con (-[1+ 0 ]) :* h)))) := (((d :+ (con (-[1+ 1 ]) :* e)) :+ (con (-[1+ 0 ]) :* g)) :+ h)) refl a b c d e f g h

refineConjugacy7 : ∀ (a b c d e f g h : ℤ) → ((((((((((a + ((+ 2) * b)) + c) + d) + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h)) + ((-[1+ 1 ]) * ((((((a + b) + c) + e) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h)))) + ((-[1+ 0 ]) * ((b + g) + ((-[1+ 0 ]) * h)))) + ((((a + b) + c) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * f))) ≡ (((-[1+ 2 ]) * ((d + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * g))) + ((+ 3) * (((d + ((-[1+ 1 ]) * e)) + ((-[1+ 0 ]) * g)) + h)))
refineConjugacy7 a b c d e f g h = solve 8 (λ a b c d e f g h → ((((((((((a :+ (con (+ 2) :* b)) :+ c) :+ d) :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h)) :+ (con (-[1+ 1 ]) :* ((((((a :+ b) :+ c) :+ e) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h)))) :+ (con (-[1+ 0 ]) :* ((b :+ g) :+ (con (-[1+ 0 ]) :* h)))) :+ ((((a :+ b) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* f))) := ((con (-[1+ 2 ]) :* ((d :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* g))) :+ (con (+ 3) :* (((d :+ (con (-[1+ 1 ]) :* e)) :+ (con (-[1+ 0 ]) :* g)) :+ h)))) refl a b c d e f g h

refineConjugacy : (x : Lattice) → (smith (E.refineZ x)) ≡ (lam8 (smith x))
refineConjugacy (v8 a b c d e f g h) = v8Cong
  (refineConjugacy0 a b c d e f g h)
  (refineConjugacy1 a b c d e f g h)
  (refineConjugacy2 a b c d e f g h)
  (refineConjugacy3 a b c d e f g h)
  (refineConjugacy4 a b c d e f g h)
  (refineConjugacy5 a b c d e f g h)
  (refineConjugacy6 a b c d e f g h)
  (refineConjugacy7 a b c d e f g h)

record Four (A : Set) : Set where
  constructor four
  field first second third fourth : A

split4 : Lattice → Four R.Pair
split4 (v8 a b c d e f g h) = four (a , b) (c , d) (e , f) (g , h)

join4 : Four R.Pair → Lattice
join4 (four (a , b) (c , d) (e , f) (g , h)) = v8 a b c d e f g h

joinSplit : (x : Lattice) → join4 (split4 x) ≡ x
joinSplit (v8 a b c d e f g h) = refl

splitJoin : (x : Four R.Pair) → split4 (join4 x) ≡ x
splitJoin (four (a , b) (c , d) (e , f) (g , h)) = refl

toPairs : Lattice → Four R.Pair
toPairs x = split4 (smith x)

fromPairs : Four R.Pair → Lattice
fromPairs p = unSmith (join4 p)

pairLeft : (x : Lattice) → fromPairs (toPairs x) ≡ x
pairLeft x = trans (cong unSmith (joinSplit (smith x))) (smithLeft x)

pairRight : (p : Four R.Pair) → toPairs (fromPairs p) ≡ p
pairRight p = trans (cong split4 (smithRight (join4 p))) (splitJoin p)

map4 : ∀ {A B : Set} → (A → B) → Four A → Four B
map4 f (four a b c d) = four (f a) (f b) (f c) (f d)

lamMatch : ∀ a b → R.lam (a , b) ≡ (b , ((-[1+ 2 ]) * a + (+ 3) * b))
lamMatch a b = cong₂ _,_ refl
  (solve 2 (λ a b → con (+ 3) :* (b :+ con A.minusOne :* a) := con (-[1+ 2 ]) :* a :+ con (+ 3) :* b) refl a b)

-- The donor lam formula differs in polynomial presentation only.
lamSplit : (x : Lattice) → split4 (lam8 x) ≡ map4 R.lam (split4 x)
lamSplit (v8 a b c d e f g h)
  rewrite lamMatch a b | lamMatch c d | lamMatch e f | lamMatch g h = refl

refinePairs : (x : Lattice) → toPairs (E.refineZ x) ≡ map4 R.lam (toPairs x)
refinePairs x = trans (cong split4 (refineConjugacy x)) (lamSplit (smith x))

Digits : Nat → Set
Digits n = Four (Vec R.Digit n)

History : Nat → Set
History n = Four (Vec R.Digit n × R.Pair)

decode4 : (n : Nat) → Lattice → History n
decode4 n x = map4 (R.decode n) (toPairs x)

encode4 : ∀ {n} → History n → Lattice
encode4 h = fromPairs (map4 (λ p → R.encode (proj₁ p) (proj₂ p)) h)

pairDecodeEncode : ∀ {n} (h : Vec R.Digit n × R.Pair) →
  R.decode n (R.encode (proj₁ h) (proj₂ h)) ≡ h
pairDecodeEncode (ds , tail) = R.decodeEncode ds tail

fourDecodeEncode : ∀ {n} (h : History n) →
  map4 (R.decode n) (map4 (λ p → R.encode (proj₁ p) (proj₂ p)) h) ≡ h
fourDecodeEncode (four a b c d)
  rewrite pairDecodeEncode a | pairDecodeEncode b | pairDecodeEncode c | pairDecodeEncode d = refl

fourEncodeDecode : ∀ n p →
  map4 (λ q → R.encode (proj₁ q) (proj₂ q)) (map4 (R.decode n) p) ≡ p
fourEncodeDecode n (four a b c d)
  rewrite R.encodeDecode n a | R.encodeDecode n b | R.encodeDecode n c | R.encodeDecode n d = refl

decodeEncode4 : ∀ {n} (h : History n) → decode4 n (encode4 h) ≡ h
decodeEncode4 {n} h =
  trans (cong (map4 (R.decode n)) (pairRight (map4 (λ p → R.encode (proj₁ p) (proj₂ p)) h)))
    (fourDecodeEncode h)

encodeDecode4 : ∀ n x → encode4 (decode4 n x) ≡ x
encodeDecode4 n x = trans (cong fromPairs (fourEncodeDecode n (toPairs x))) (pairLeft x)

digits4 : ∀ n → Lattice → Digits n
digits4 n x = map4 (R.digits n) (toPairs x)

zip4 : ∀ {A B C : Set} → (A → B → C) → Four A → Four B → Four C
zip4 f (four a b c d) (four e g h i) = four (f a e) (f b g) (f c h) (f d i)

-- The exact ideal relation on the original chart, expressed by a witness
-- in the four original Smith pairs (not a finite count or approximate test).
Shift : Nat → Lattice → Four R.Pair → Lattice
Shift n x q = fromPairs (zip4 R.add (toPairs x) (map4 (R.power n) q))

fourInvariant : ∀ n p q →
  map4 (R.digits n) (zip4 R.add p (map4 (R.power n) q)) ≡ map4 (R.digits n) p
fourInvariant n (four a b c d) (four e f g h)
  rewrite R.digitsInvariant n a e | R.digitsInvariant n b f
        | R.digitsInvariant n c g | R.digitsInvariant n d h = refl

shiftInvariant : ∀ n x q → digits4 n (Shift n x q) ≡ digits4 n x
shiftInvariant n x q =
  trans (cong (map4 (R.digits n)) (pairRight (zip4 R.add (toPairs x) (map4 (R.power n) q))))
    (fourInvariant n (toPairs x) q)

-- Reverse: equal digit histories imply an explicit tail difference.
-- Use the original encoder, not an existential assertion about index.
pairDifference : R.Pair → R.Pair → R.Pair
pairDifference (a , b) (c , d) = A.sub a c , A.sub b d

addDifference : ∀ x y → R.add x (pairDifference y x) ≡ y
addDifference (a , b) (c , d) = cong₂ _,_
  (solve 2 (λ a c → a :+ (c :+ con A.minusOne :* a) := c) refl a c)
  (solve 2 (λ b d → b :+ (d :+ con A.minusOne :* b) := d) refl b d)

pairWitness : ∀ n x y → R.digits n x ≡ R.digits n y →
  R.add x (R.power n (pairDifference (proj₂ (R.decode n y)) (proj₂ (R.decode n x)))) ≡ y
pairWitness n x y eq =
  trans (cong (λ z → R.add z (R.power n delta)) (sym (R.encodeDecode n x)))
    (trans (sym (R.tailShift (R.digits n x) (proj₂ (R.decode n x)) delta))
      (trans (cong (R.encode (R.digits n x)) (addDifference (proj₂ (R.decode n x)) (proj₂ (R.decode n y))))
        (trans (cong (λ ds → R.encode ds (proj₂ (R.decode n y))) eq) (R.encodeDecode n y))))
  where delta = pairDifference (proj₂ (R.decode n y)) (proj₂ (R.decode n x))

fourWitness : ∀ n p q → map4 (R.digits n) p ≡ map4 (R.digits n) q →
  zip4 R.add p (map4 (R.power n) (zip4 pairDifference (map4 (λ x → proj₂ (R.decode n x)) q)
                                     (map4 (λ x → proj₂ (R.decode n x)) p))) ≡ q
fourWitness n (four a b c d) (four e f g h) eq
  rewrite pairWitness n a e (cong Four.first eq)
        | pairWitness n b f (cong Four.second eq)
        | pairWitness n c g (cong Four.third eq)
        | pairWitness n d h (cong Four.fourth eq) = refl

tailWitness : ∀ n x y → Four R.Pair
tailWitness n x y = zip4 pairDifference
  (map4 (λ p → proj₂ (R.decode n p)) (toPairs y))
  (map4 (λ p → proj₂ (R.decode n p)) (toPairs x))

equalDigitsGiveShift : ∀ n x y → digits4 n x ≡ digits4 n y →
  Shift n x (tailWitness n x y) ≡ y
equalDigitsGiveShift n x y eq =
  trans (cong fromPairs (fourWitness n (toPairs x) (toPairs y) eq)) (pairLeft y)

------------------------------------------------------------------------
-- Original quotient U on the same Smith chart. U = Q times the four
-- second coordinates + 3 K. Carry witnesses are integral, not divided
-- in the finite field.
------------------------------------------------------------------------

record V4 (A : Set) : Set where
  constructor v4
  field first4 second4 third4 fourth4 : A

v4Cong : ∀ {A : Set} {x y : V4 A} →
  V4.first4 x ≡ V4.first4 y → V4.second4 x ≡ V4.second4 y →
  V4.third4 x ≡ V4.third4 y → V4.fourth4 x ≡ V4.fourth4 y → x ≡ y
v4Cong {x = v4 a b c d} {y = v4 .a .b .c .d} refl refl refl refl = refl

secondCoordinates : Lattice → V4 ℤ
secondCoordinates (v8 a b c d e f g h) = v4 b d f h

originalU : Lattice → V4 ℤ
originalU (v8 a b c d e f g h) = v4
  (a + (+ 2) * b + f + h)
  ((+ 2) * c + (+ 2) * d + e + (+ 2) * f + g)
  ((+ 2) * a + (+ 2) * b + (+ 2) * c + d + f)
  (b + d + e)

quotientQ : V4 ℤ → V4 ℤ
quotientQ (v4 a b c d) = v4
  (a + (+ 2) * b)
  ((+ 2) * c + (+ 2) * d)
  ((+ 2) * a + (+ 2) * b + (+ 2) * c + d)
  (b + d)

carryK : Lattice → V4 ℤ
carryK (v8 a b c d e f g h) = v4
  (f + g + h)
  ((+ 3) * e + g)
  ((+ 2) * e + f + g + h)
  (e + g)

addCarry : V4 ℤ → V4 ℤ → V4 ℤ
addCarry (v4 a b c d) (v4 e f g h) = v4
  (a + (+ 3) * e) (b + (+ 3) * f) (c + (+ 3) * g) (d + (+ 3) * h)

-- Exact scalar congruence using original triangular quotient uniqueness.
residue : ℤ → R.Digit
residue y = proj₁ (R.split ((+ 0) , y))

residueCarry : ∀ y k → residue (y + (+ 3) * k) ≡ residue y
residueCarry y k = T.commonResidue 2 (residue (y + (+ 3) * k)) (residue y)
  ((y + (+ 3) * k) /ℕ 3) ((y /ℕ 3) + k)
  (trans (sym (R.residueEquation (y + (+ 3) * k)))
    (trans (cong (λ a → a + (+ 3) * k) (R.residueEquation y))
      (solve 3 (λ t q k → (t :+ q :* con (+ 3)) :+ con (+ 3) :* k
        := t :+ (q :+ k) :* con (+ 3)) refl (T.emb (residue y)) (y /ℕ 3) k)))

residue4 : V4 ℤ → V4 R.Digit
residue4 (v4 a b c d) = v4 (residue a) (residue b) (residue c) (residue d)

residue4Carry : ∀ x k → residue4 (addCarry x k) ≡ residue4 x
residue4Carry (v4 a b c d) (v4 e f g h) = v4Cong
  (residueCarry a e) (residueCarry b f) (residueCarry c g) (residueCarry d h)
uCarry0 : ∀ (a b c d e f g h : ℤ) → (((a + ((+ 2) * b)) + f) + h) ≡ ((((a + ((-[1+ 1 ]) * f)) + g) + ((+ 2) * ((b + ((-[1+ 1 ]) * g)) + ((-[1+ 0 ]) * h)))) + (+ 3) * ((f + g) + h))
uCarry0 a b c d e f g h = solve 8 (λ a b c d e f g h → (((a :+ (con (+ 2) :* b)) :+ f) :+ h) := ((((a :+ (con (-[1+ 1 ]) :* f)) :+ g) :+ (con (+ 2) :* ((b :+ (con (-[1+ 1 ]) :* g)) :+ (con (-[1+ 0 ]) :* h)))) :+ con (+ 3) :* ((f :+ g) :+ h))) refl a b c d e f g h

uCarry1 : ∀ (a b c d e f g h : ℤ) → ((((((+ 2) * c) + ((+ 2) * d)) + e) + ((+ 2) * f)) + g) ≡ ((((+ 2) * (((c + ((-[1+ 1 ]) * e)) + f) + ((-[1+ 0 ]) * h))) + ((+ 2) * (((d + ((-[1+ 1 ]) * e)) + ((-[1+ 0 ]) * g)) + h))) + (+ 3) * (((+ 3) * e) + g))
uCarry1 a b c d e f g h = solve 8 (λ a b c d e f g h → (((((con (+ 2) :* c) :+ (con (+ 2) :* d)) :+ e) :+ (con (+ 2) :* f)) :+ g) := (((con (+ 2) :* (((c :+ (con (-[1+ 1 ]) :* e)) :+ f) :+ (con (-[1+ 0 ]) :* h))) :+ (con (+ 2) :* (((d :+ (con (-[1+ 1 ]) :* e)) :+ (con (-[1+ 0 ]) :* g)) :+ h))) :+ con (+ 3) :* ((con (+ 3) :* e) :+ g))) refl a b c d e f g h

uCarry2 : ∀ (a b c d e f g h : ℤ) → ((((((+ 2) * a) + ((+ 2) * b)) + ((+ 2) * c)) + d) + f) ≡ ((((((+ 2) * ((a + ((-[1+ 1 ]) * f)) + g)) + ((+ 2) * ((b + ((-[1+ 1 ]) * g)) + ((-[1+ 0 ]) * h)))) + ((+ 2) * (((c + ((-[1+ 1 ]) * e)) + f) + ((-[1+ 0 ]) * h)))) + (((d + ((-[1+ 1 ]) * e)) + ((-[1+ 0 ]) * g)) + h)) + (+ 3) * (((((+ 2) * e) + f) + g) + h))
uCarry2 a b c d e f g h = solve 8 (λ a b c d e f g h → (((((con (+ 2) :* a) :+ (con (+ 2) :* b)) :+ (con (+ 2) :* c)) :+ d) :+ f) := (((((con (+ 2) :* ((a :+ (con (-[1+ 1 ]) :* f)) :+ g)) :+ (con (+ 2) :* ((b :+ (con (-[1+ 1 ]) :* g)) :+ (con (-[1+ 0 ]) :* h)))) :+ (con (+ 2) :* (((c :+ (con (-[1+ 1 ]) :* e)) :+ f) :+ (con (-[1+ 0 ]) :* h)))) :+ (((d :+ (con (-[1+ 1 ]) :* e)) :+ (con (-[1+ 0 ]) :* g)) :+ h)) :+ con (+ 3) :* ((((con (+ 2) :* e) :+ f) :+ g) :+ h))) refl a b c d e f g h

uCarry3 : ∀ (a b c d e f g h : ℤ) → ((b + d) + e) ≡ ((((b + ((-[1+ 1 ]) * g)) + ((-[1+ 0 ]) * h)) + (((d + ((-[1+ 1 ]) * e)) + ((-[1+ 0 ]) * g)) + h)) + (+ 3) * (e + g))
uCarry3 a b c d e f g h = solve 8 (λ a b c d e f g h → ((b :+ d) :+ e) := ((((b :+ (con (-[1+ 1 ]) :* g)) :+ (con (-[1+ 0 ]) :* h)) :+ (((d :+ (con (-[1+ 1 ]) :* e)) :+ (con (-[1+ 0 ]) :* g)) :+ h)) :+ con (+ 3) :* (e :+ g))) refl a b c d e f g h

uCarry : (x : Lattice) → originalU x ≡ addCarry (quotientQ (secondCoordinates (smith x))) (carryK x)
uCarry (v8 a b c d e f g h) = v4Cong
  (uCarry0 a b c d e f g h)
  (uCarry1 a b c d e f g h)
  (uCarry2 a b c d e f g h)
  (uCarry3 a b c d e f g h)

originalResidueSquare : (x : Lattice) → residue4 (originalU x) ≡ residue4 (quotientQ (secondCoordinates (smith x)))
originalResidueSquare x = trans (cong residue4 (uCarry x)) (residue4Carry (quotientQ (secondCoordinates (smith x))) (carryK x))

------------------------------------------------------------------------
-- Identify the history witness with the original additive ideal D^n L.
------------------------------------------------------------------------
addZ : Lattice → Lattice → Lattice
addZ (v8 a b c d e f g h) (v8 i j k l m n o p) =
  v8 (a + i) (b + j) (c + k) (d + l) (e + m) (f + n) (g + o) (h + p)

smithAdd0 : ∀ (a b c d e f g h i j k l m n o p : ℤ) → ((a + i) + ((-[1+ 0 ]) * (f + n))) ≡ ((a + ((-[1+ 0 ]) * f)) + (i + ((-[1+ 0 ]) * n)))
smithAdd0 a b c d e f g h i j k l m n o p = solve 16 (λ a b c d e f g h i j k l m n o p → ((a :+ i) :+ (con (-[1+ 0 ]) :* (f :+ n))) := ((a :+ (con (-[1+ 0 ]) :* f)) :+ (i :+ (con (-[1+ 0 ]) :* n)))) refl a b c d e f g h i j k l m n o p

smithAdd1 : ∀ (a b c d e f g h i j k l m n o p : ℤ) → (((a + i) + ((-[1+ 1 ]) * (f + n))) + (g + o)) ≡ (((a + ((-[1+ 1 ]) * f)) + g) + ((i + ((-[1+ 1 ]) * n)) + o))
smithAdd1 a b c d e f g h i j k l m n o p = solve 16 (λ a b c d e f g h i j k l m n o p → (((a :+ i) :+ (con (-[1+ 1 ]) :* (f :+ n))) :+ (g :+ o)) := (((a :+ (con (-[1+ 1 ]) :* f)) :+ g) :+ ((i :+ (con (-[1+ 1 ]) :* n)) :+ o))) refl a b c d e f g h i j k l m n o p

smithAdd2 : ∀ (a b c d e f g h i j k l m n o p : ℤ) → (((b + j) + ((-[1+ 0 ]) * (g + o))) + ((-[1+ 0 ]) * (h + p))) ≡ (((b + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h)) + ((j + ((-[1+ 0 ]) * o)) + ((-[1+ 0 ]) * p)))
smithAdd2 a b c d e f g h i j k l m n o p = solve 16 (λ a b c d e f g h i j k l m n o p → (((b :+ j) :+ (con (-[1+ 0 ]) :* (g :+ o))) :+ (con (-[1+ 0 ]) :* (h :+ p))) := (((b :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h)) :+ ((j :+ (con (-[1+ 0 ]) :* o)) :+ (con (-[1+ 0 ]) :* p)))) refl a b c d e f g h i j k l m n o p

smithAdd3 : ∀ (a b c d e f g h i j k l m n o p : ℤ) → (((b + j) + ((-[1+ 1 ]) * (g + o))) + ((-[1+ 0 ]) * (h + p))) ≡ (((b + ((-[1+ 1 ]) * g)) + ((-[1+ 0 ]) * h)) + ((j + ((-[1+ 1 ]) * o)) + ((-[1+ 0 ]) * p)))
smithAdd3 a b c d e f g h i j k l m n o p = solve 16 (λ a b c d e f g h i j k l m n o p → (((b :+ j) :+ (con (-[1+ 1 ]) :* (g :+ o))) :+ (con (-[1+ 0 ]) :* (h :+ p))) := (((b :+ (con (-[1+ 1 ]) :* g)) :+ (con (-[1+ 0 ]) :* h)) :+ ((j :+ (con (-[1+ 1 ]) :* o)) :+ (con (-[1+ 0 ]) :* p)))) refl a b c d e f g h i j k l m n o p

smithAdd4 : ∀ (a b c d e f g h i j k l m n o p : ℤ) → (((c + k) + ((-[1+ 0 ]) * (e + m))) + ((-[1+ 0 ]) * (h + p))) ≡ (((c + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * h)) + ((k + ((-[1+ 0 ]) * m)) + ((-[1+ 0 ]) * p)))
smithAdd4 a b c d e f g h i j k l m n o p = solve 16 (λ a b c d e f g h i j k l m n o p → (((c :+ k) :+ (con (-[1+ 0 ]) :* (e :+ m))) :+ (con (-[1+ 0 ]) :* (h :+ p))) := (((c :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* h)) :+ ((k :+ (con (-[1+ 0 ]) :* m)) :+ (con (-[1+ 0 ]) :* p)))) refl a b c d e f g h i j k l m n o p

smithAdd5 : ∀ (a b c d e f g h i j k l m n o p : ℤ) → ((((c + k) + ((-[1+ 1 ]) * (e + m))) + (f + n)) + ((-[1+ 0 ]) * (h + p))) ≡ ((((c + ((-[1+ 1 ]) * e)) + f) + ((-[1+ 0 ]) * h)) + (((k + ((-[1+ 1 ]) * m)) + n) + ((-[1+ 0 ]) * p)))
smithAdd5 a b c d e f g h i j k l m n o p = solve 16 (λ a b c d e f g h i j k l m n o p → ((((c :+ k) :+ (con (-[1+ 1 ]) :* (e :+ m))) :+ (f :+ n)) :+ (con (-[1+ 0 ]) :* (h :+ p))) := ((((c :+ (con (-[1+ 1 ]) :* e)) :+ f) :+ (con (-[1+ 0 ]) :* h)) :+ (((k :+ (con (-[1+ 1 ]) :* m)) :+ n) :+ (con (-[1+ 0 ]) :* p)))) refl a b c d e f g h i j k l m n o p

smithAdd6 : ∀ (a b c d e f g h i j k l m n o p : ℤ) → (((d + l) + ((-[1+ 0 ]) * (e + m))) + ((-[1+ 0 ]) * (g + o))) ≡ (((d + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * g)) + ((l + ((-[1+ 0 ]) * m)) + ((-[1+ 0 ]) * o)))
smithAdd6 a b c d e f g h i j k l m n o p = solve 16 (λ a b c d e f g h i j k l m n o p → (((d :+ l) :+ (con (-[1+ 0 ]) :* (e :+ m))) :+ (con (-[1+ 0 ]) :* (g :+ o))) := (((d :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* g)) :+ ((l :+ (con (-[1+ 0 ]) :* m)) :+ (con (-[1+ 0 ]) :* o)))) refl a b c d e f g h i j k l m n o p

smithAdd7 : ∀ (a b c d e f g h i j k l m n o p : ℤ) → ((((d + l) + ((-[1+ 1 ]) * (e + m))) + ((-[1+ 0 ]) * (g + o))) + (h + p)) ≡ ((((d + ((-[1+ 1 ]) * e)) + ((-[1+ 0 ]) * g)) + h) + (((l + ((-[1+ 1 ]) * m)) + ((-[1+ 0 ]) * o)) + p))
smithAdd7 a b c d e f g h i j k l m n o p = solve 16 (λ a b c d e f g h i j k l m n o p → ((((d :+ l) :+ (con (-[1+ 1 ]) :* (e :+ m))) :+ (con (-[1+ 0 ]) :* (g :+ o))) :+ (h :+ p)) := ((((d :+ (con (-[1+ 1 ]) :* e)) :+ (con (-[1+ 0 ]) :* g)) :+ h) :+ (((l :+ (con (-[1+ 1 ]) :* m)) :+ (con (-[1+ 0 ]) :* o)) :+ p))) refl a b c d e f g h i j k l m n o p

smithAdd : (x y : Lattice) → smith (addZ x y) ≡ addZ (smith x) (smith y)
smithAdd (v8 a b c d e f g h) (v8 i j k l m n o p) = v8Cong
  (smithAdd0 a b c d e f g h i j k l m n o p)
  (smithAdd1 a b c d e f g h i j k l m n o p)
  (smithAdd2 a b c d e f g h i j k l m n o p)
  (smithAdd3 a b c d e f g h i j k l m n o p)
  (smithAdd4 a b c d e f g h i j k l m n o p)
  (smithAdd5 a b c d e f g h i j k l m n o p)
  (smithAdd6 a b c d e f g h i j k l m n o p)
  (smithAdd7 a b c d e f g h i j k l m n o p)

splitAdd : (x y : Lattice) → split4 (addZ x y) ≡ zip4 R.add (split4 x) (split4 y)
splitAdd (v8 a b c d e f g h) (v8 i j k l m n o p) = refl

pairAdd : (x y : Lattice) → toPairs (addZ x y) ≡ zip4 R.add (toPairs x) (toPairs y)
pairAdd x y = trans (cong split4 (smithAdd x y)) (splitAdd (smith x) (smith y))

powerD : Nat → Lattice → Lattice
powerD zero x = x
powerD (suc n) x = E.refineZ (powerD n x)

powerZero4 : (p : Four R.Pair) → map4 (R.power zero) p ≡ p
powerZero4 (four a b c d) = refl

powerStep4 : ∀ n p → map4 R.lam (map4 (R.power n) p) ≡ map4 (R.power (suc n)) p
powerStep4 n (four a b c d) = refl

powerPairs : ∀ n x → toPairs (powerD n x) ≡ map4 (R.power n) (toPairs x)
powerPairs zero x = sym (powerZero4 (toPairs x))
powerPairs (suc n) x = trans (refinePairs (powerD n x))
  (trans (cong (map4 R.lam) (powerPairs n x)) (powerStep4 n (toPairs x)))

shiftIsOriginalIdeal : ∀ n x q → Shift n x q ≡ addZ x (powerD n (fromPairs q))
shiftIsOriginalIdeal n x q = trans
  (cong fromPairs (cong (zip4 R.add (toPairs x))
    (sym (trans (powerPairs n (fromPairs q))
      (cong (map4 (R.power n)) (pairRight q))))))
  (trans (cong fromPairs (sym (pairAdd x (powerD n (fromPairs q)))))
    (pairLeft (addZ x (powerD n (fromPairs q)))))

originalIdealInvariant : ∀ n x y → digits4 n (addZ x (powerD n y)) ≡ digits4 n x
originalIdealInvariant n x y = trans
  (cong (digits4 n) (cong (λ z → addZ x (powerD n z)) (sym (pairLeft y))))
  (trans (cong (digits4 n) (sym (shiftIsOriginalIdeal n x (toPairs y))))
    (shiftInvariant n x (toPairs y)))

originalIdealWitness : ∀ n x y → digits4 n x ≡ digits4 n y →
  addZ x (powerD n (fromPairs (tailWitness n x y))) ≡ y
originalIdealWitness n x y eq = trans
  (sym (shiftIsOriginalIdeal n x (tailWitness n x y)))
  (equalDigitsGiveShift n x y eq)
