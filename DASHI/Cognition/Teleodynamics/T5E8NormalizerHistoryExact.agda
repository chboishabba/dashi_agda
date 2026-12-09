module DASHI.Cognition.Teleodynamics.T5E8NormalizerHistoryExact where

-- Johl Brown / DASHI: all-depth action of the ORIGINAL E8 normalizer
-- on the original Fourier Smith history. Source owners: PR #1098,
-- exceptional_e8_centralizer_transport.py, ExceptionalE8Order3CentralizerTransportExact,
-- ExceptionalE8NormalizerE6ProjectiveActionExact, T5E8RamifiedHistoryExact.
-- Classical Weyl/ramified ideal mathematics retained; no new field or lattice.
-- Source-written; no Agda kernel acceptance claimed.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Data.Integer using (ℤ; +_; -[1+_]; _+_; _*_)
open import Data.Product using (_,_; proj₁)
open import Relation.Binary.PropositionalEquality using (cong; sym; trans)
open import Data.Integer.Solver using (module +-*-Solver)
open +-*-Solver using (solve; con; _:+_; _:*_; _:=_)
import DASHI.Cognition.Teleodynamics.T5E8DirectionalLatticeExact as E
import DASHI.Cognition.Teleodynamics.T5E8RamifiedHistoryExact as H
import DASHI.Analysis.GeometricFourierRamifiedDigitInductionExact as R
open E using (v8; v8Cong)

data Actor : Set where
  centralA centralB normalizer inverseA inverseB inverseN : Actor

inverse : Actor → Actor
inverse centralA = inverseA
inverse centralB = inverseB
inverse normalizer = inverseN
inverse inverseA = centralA
inverse inverseB = centralB
inverse inverseN = normalizer

centralAZ : H.Lattice → H.Lattice
centralAZ (v8 a b c d e f g h) = v8
  a
  ((a + d) + ((-[1+ 0 ]) * h))
  ((a + ((-[1+ 0 ]) * c)) + ((+ 2) * d))
  (((a + ((-[1+ 0 ]) * c)) + d) + e)
  (((a + ((-[1+ 0 ]) * c)) + d) + f)
  f
  g
  ((a + ((-[1+ 0 ]) * b)) + d)

centralBZ : H.Lattice → H.Lattice
centralBZ (v8 a b c d e f g h) = v8
  (((-[1+ 0 ]) * a) + b)
  (((-[1+ 0 ]) * a) + c)
  ((((-[1+ 0 ]) * a) + d) + h)
  ((((-[1+ 0 ]) * a) + e) + h)
  ((((-[1+ 0 ]) * a) + f) + h)
  ((((-[1+ 0 ]) * a) + g) + h)
  (((-[1+ 0 ]) * a) + h)
  (((-[1+ 0 ]) * a) + d)

normalizerZ : H.Lattice → H.Lattice
normalizerZ (v8 a b c d e f g h) = v8
  ((((-[1+ 0 ]) * c) + d) + h)
  ((((-[1+ 0 ]) * b) + d) + h)
  ((((-[1+ 0 ]) * a) + d) + h)
  d
  (d + ((-[1+ 0 ]) * g))
  (d + ((-[1+ 0 ]) * f))
  (d + ((-[1+ 0 ]) * e))
  h

inverseAZ : H.Lattice → H.Lattice
inverseAZ (v8 a b c d e f g h) = v8
  a
  ((((a + c) + ((-[1+ 0 ]) * e)) + f) + ((-[1+ 0 ]) * h))
  (((a + c) + ((-[1+ 1 ]) * e)) + ((+ 2) * f))
  ((c + ((-[1+ 0 ]) * e)) + f)
  ((d + ((-[1+ 0 ]) * e)) + f)
  f
  g
  ((((a + ((-[1+ 0 ]) * b)) + c) + ((-[1+ 0 ]) * e)) + f)

inverseBZ : H.Lattice → H.Lattice
inverseBZ (v8 a b c d e f g h) = v8
  ((c + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h))
  (((a + c) + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h))
  (((b + c) + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h))
  (c + ((-[1+ 0 ]) * g))
  (d + ((-[1+ 0 ]) * g))
  (e + ((-[1+ 0 ]) * g))
  (f + ((-[1+ 0 ]) * g))
  (c + ((-[1+ 0 ]) * h))

inverseNZ : H.Lattice → H.Lattice
inverseNZ (v8 a b c d e f g h) = v8
  ((((-[1+ 0 ]) * c) + d) + h)
  ((((-[1+ 0 ]) * b) + d) + h)
  ((((-[1+ 0 ]) * a) + d) + h)
  d
  (d + ((-[1+ 0 ]) * g))
  (d + ((-[1+ 0 ]) * f))
  (d + ((-[1+ 0 ]) * e))
  h

twistZ : H.Lattice → H.Lattice
twistZ (v8 a b c d e f g h) = v8
  ((((-[1+ 0 ]) * b) + f) + h)
  ((((((((-[1+ 0 ]) * a) + ((-[1+ 0 ]) * b)) + ((-[1+ 0 ]) * c)) + d) + f) + g) + ((+ 2) * h))
  (((((((((-[1+ 1 ]) * a) + ((-[1+ 1 ]) * b)) + ((-[1+ 0 ]) * c)) + d) + e) + f) + g) + ((+ 3) * h))
  (((((((((-[1+ 0 ]) * a) + ((-[1+ 1 ]) * b)) + ((-[1+ 0 ]) * c)) + d) + e) + f) + g) + ((+ 2) * h))
  ((((((((-[1+ 0 ]) * a) + ((-[1+ 0 ]) * b)) + ((-[1+ 0 ]) * c)) + e) + f) + g) + ((+ 2) * h))
  ((((((-[1+ 0 ]) * a) + ((-[1+ 0 ]) * b)) + f) + g) + h)
  ((((-[1+ 0 ]) * b) + g) + h)
  (((((((-[1+ 0 ]) * a) + ((-[1+ 0 ]) * b)) + ((-[1+ 0 ]) * c)) + d) + f) + ((+ 2) * h))

act : Actor → H.Lattice → H.Lattice
act centralA = centralAZ
act centralB = centralBZ
act normalizer = normalizerZ
act inverseA = inverseAZ
act inverseB = inverseBZ
act inverseN = inverseNZ

twist : Actor → H.Lattice → H.Lattice
twist centralA x = x
twist centralB x = x
twist normalizer x = twistZ x
twist inverseA x = x
twist inverseB x = x
twist inverseN x = twistZ x

centralAAdd0 : ∀ (a b c d e f g h i j k l m n o p : ℤ) → (a + i) ≡ (a + i)
centralAAdd0 a b c d e f g h i j k l m n o p = solve 16 (λ a b c d e f g h i j k l m n o p → (a :+ i) := (a :+ i)) refl a b c d e f g h i j k l m n o p

centralAAdd1 : ∀ (a b c d e f g h i j k l m n o p : ℤ) → (((a + i) + (d + l)) + ((-[1+ 0 ]) * (h + p))) ≡ (((a + d) + ((-[1+ 0 ]) * h)) + ((i + l) + ((-[1+ 0 ]) * p)))
centralAAdd1 a b c d e f g h i j k l m n o p = solve 16 (λ a b c d e f g h i j k l m n o p → (((a :+ i) :+ (d :+ l)) :+ (con (-[1+ 0 ]) :* (h :+ p))) := (((a :+ d) :+ (con (-[1+ 0 ]) :* h)) :+ ((i :+ l) :+ (con (-[1+ 0 ]) :* p)))) refl a b c d e f g h i j k l m n o p

centralAAdd2 : ∀ (a b c d e f g h i j k l m n o p : ℤ) → (((a + i) + ((-[1+ 0 ]) * (c + k))) + ((+ 2) * (d + l))) ≡ (((a + ((-[1+ 0 ]) * c)) + ((+ 2) * d)) + ((i + ((-[1+ 0 ]) * k)) + ((+ 2) * l)))
centralAAdd2 a b c d e f g h i j k l m n o p = solve 16 (λ a b c d e f g h i j k l m n o p → (((a :+ i) :+ (con (-[1+ 0 ]) :* (c :+ k))) :+ (con (+ 2) :* (d :+ l))) := (((a :+ (con (-[1+ 0 ]) :* c)) :+ (con (+ 2) :* d)) :+ ((i :+ (con (-[1+ 0 ]) :* k)) :+ (con (+ 2) :* l)))) refl a b c d e f g h i j k l m n o p

centralAAdd3 : ∀ (a b c d e f g h i j k l m n o p : ℤ) → ((((a + i) + ((-[1+ 0 ]) * (c + k))) + (d + l)) + (e + m)) ≡ ((((a + ((-[1+ 0 ]) * c)) + d) + e) + (((i + ((-[1+ 0 ]) * k)) + l) + m))
centralAAdd3 a b c d e f g h i j k l m n o p = solve 16 (λ a b c d e f g h i j k l m n o p → ((((a :+ i) :+ (con (-[1+ 0 ]) :* (c :+ k))) :+ (d :+ l)) :+ (e :+ m)) := ((((a :+ (con (-[1+ 0 ]) :* c)) :+ d) :+ e) :+ (((i :+ (con (-[1+ 0 ]) :* k)) :+ l) :+ m))) refl a b c d e f g h i j k l m n o p

centralAAdd4 : ∀ (a b c d e f g h i j k l m n o p : ℤ) → ((((a + i) + ((-[1+ 0 ]) * (c + k))) + (d + l)) + (f + n)) ≡ ((((a + ((-[1+ 0 ]) * c)) + d) + f) + (((i + ((-[1+ 0 ]) * k)) + l) + n))
centralAAdd4 a b c d e f g h i j k l m n o p = solve 16 (λ a b c d e f g h i j k l m n o p → ((((a :+ i) :+ (con (-[1+ 0 ]) :* (c :+ k))) :+ (d :+ l)) :+ (f :+ n)) := ((((a :+ (con (-[1+ 0 ]) :* c)) :+ d) :+ f) :+ (((i :+ (con (-[1+ 0 ]) :* k)) :+ l) :+ n))) refl a b c d e f g h i j k l m n o p

centralAAdd5 : ∀ (a b c d e f g h i j k l m n o p : ℤ) → (f + n) ≡ (f + n)
centralAAdd5 a b c d e f g h i j k l m n o p = solve 16 (λ a b c d e f g h i j k l m n o p → (f :+ n) := (f :+ n)) refl a b c d e f g h i j k l m n o p

centralAAdd6 : ∀ (a b c d e f g h i j k l m n o p : ℤ) → (g + o) ≡ (g + o)
centralAAdd6 a b c d e f g h i j k l m n o p = solve 16 (λ a b c d e f g h i j k l m n o p → (g :+ o) := (g :+ o)) refl a b c d e f g h i j k l m n o p

centralAAdd7 : ∀ (a b c d e f g h i j k l m n o p : ℤ) → (((a + i) + ((-[1+ 0 ]) * (b + j))) + (d + l)) ≡ (((a + ((-[1+ 0 ]) * b)) + d) + ((i + ((-[1+ 0 ]) * j)) + l))
centralAAdd7 a b c d e f g h i j k l m n o p = solve 16 (λ a b c d e f g h i j k l m n o p → (((a :+ i) :+ (con (-[1+ 0 ]) :* (b :+ j))) :+ (d :+ l)) := (((a :+ (con (-[1+ 0 ]) :* b)) :+ d) :+ ((i :+ (con (-[1+ 0 ]) :* j)) :+ l))) refl a b c d e f g h i j k l m n o p
centralAAdd : (x y : H.Lattice) → centralAZ (H.addZ x y) ≡ H.addZ (centralAZ x) (centralAZ y)
centralAAdd (v8 a b c d e f g h) (v8 i j k l m n o p) = v8Cong
  (centralAAdd0 a b c d e f g h i j k l m n o p)
  (centralAAdd1 a b c d e f g h i j k l m n o p)
  (centralAAdd2 a b c d e f g h i j k l m n o p)
  (centralAAdd3 a b c d e f g h i j k l m n o p)
  (centralAAdd4 a b c d e f g h i j k l m n o p)
  (centralAAdd5 a b c d e f g h i j k l m n o p)
  (centralAAdd6 a b c d e f g h i j k l m n o p)
  (centralAAdd7 a b c d e f g h i j k l m n o p)
centralARefine0 : ∀ (a b c d e f g h : ℤ) → (((((+ 2) * a) + b) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * h)) ≡ (((((+ 2) * a) + ((a + d) + ((-[1+ 0 ]) * h))) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * ((a + ((-[1+ 0 ]) * b)) + d)))
centralARefine0 a b c d e f g h = solve 8 (λ a b c d e f g h → ((((con (+ 2) :* a) :+ b) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* h)) := ((((con (+ 2) :* a) :+ ((a :+ d) :+ (con (-[1+ 0 ]) :* h))) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* ((a :+ (con (-[1+ 0 ]) :* b)) :+ d)))) refl a b c d e f g h

centralARefine1 : ∀ (a b c d e f g h : ℤ) → (((((((+ 2) * a) + b) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * h)) + (((((((a + ((+ 2) * b)) + c) + d) + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h))) + ((-[1+ 0 ]) * ((((a + b) + c) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * f)))) ≡ ((((((a + ((+ 3) * ((a + d) + ((-[1+ 0 ]) * h)))) + ((a + ((-[1+ 0 ]) * c)) + ((+ 2) * d))) + ((-[1+ 0 ]) * (((a + ((-[1+ 0 ]) * c)) + d) + e))) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * ((a + ((-[1+ 0 ]) * b)) + d)))
centralARefine1 a b c d e f g h = solve 8 (λ a b c d e f g h → ((((((con (+ 2) :* a) :+ b) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* h)) :+ (((((((a :+ (con (+ 2) :* b)) :+ c) :+ d) :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h))) :+ (con (-[1+ 0 ]) :* ((((a :+ b) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* f)))) := ((((((a :+ (con (+ 3) :* ((a :+ d) :+ (con (-[1+ 0 ]) :* h)))) :+ ((a :+ (con (-[1+ 0 ]) :* c)) :+ (con (+ 2) :* d))) :+ (con (-[1+ 0 ]) :* (((a :+ (con (-[1+ 0 ]) :* c)) :+ d) :+ e))) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* ((a :+ (con (-[1+ 0 ]) :* b)) :+ d)))) refl a b c d e f g h

centralARefine2 : ∀ (a b c d e f g h : ℤ) → (((((((+ 2) * a) + b) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * h)) + ((-[1+ 0 ]) * (((((((((+ 2) * a) + ((+ 2) * b)) + ((+ 3) * c)) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 2 ]) * h)))) + ((+ 2) * (((((((a + ((+ 2) * b)) + c) + d) + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h)))) ≡ (((((((((+ 2) * a) + ((+ 2) * ((a + d) + ((-[1+ 0 ]) * h)))) + ((+ 3) * ((a + ((-[1+ 0 ]) * c)) + ((+ 2) * d)))) + ((-[1+ 0 ]) * (((a + ((-[1+ 0 ]) * c)) + d) + e))) + ((-[1+ 0 ]) * (((a + ((-[1+ 0 ]) * c)) + d) + f))) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 2 ]) * ((a + ((-[1+ 0 ]) * b)) + d)))
centralARefine2 a b c d e f g h = solve 8 (λ a b c d e f g h → ((((((con (+ 2) :* a) :+ b) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* h)) :+ (con (-[1+ 0 ]) :* ((((((((con (+ 2) :* a) :+ (con (+ 2) :* b)) :+ (con (+ 3) :* c)) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 2 ]) :* h)))) :+ (con (+ 2) :* (((((((a :+ (con (+ 2) :* b)) :+ c) :+ d) :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h)))) := ((((((((con (+ 2) :* a) :+ (con (+ 2) :* ((a :+ d) :+ (con (-[1+ 0 ]) :* h)))) :+ (con (+ 3) :* ((a :+ (con (-[1+ 0 ]) :* c)) :+ (con (+ 2) :* d)))) :+ (con (-[1+ 0 ]) :* (((a :+ (con (-[1+ 0 ]) :* c)) :+ d) :+ e))) :+ (con (-[1+ 0 ]) :* (((a :+ (con (-[1+ 0 ]) :* c)) :+ d) :+ f))) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 2 ]) :* ((a :+ (con (-[1+ 0 ]) :* b)) :+ d)))) refl a b c d e f g h

centralARefine3 : ∀ (a b c d e f g h : ℤ) → ((((((((+ 2) * a) + b) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * h)) + ((-[1+ 0 ]) * (((((((((+ 2) * a) + ((+ 2) * b)) + ((+ 3) * c)) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 2 ]) * h)))) + (((((((a + ((+ 2) * b)) + c) + d) + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h))) + ((((((a + b) + c) + e) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h))) ≡ (((((((a + ((+ 2) * ((a + d) + ((-[1+ 0 ]) * h)))) + ((a + ((-[1+ 0 ]) * c)) + ((+ 2) * d))) + (((a + ((-[1+ 0 ]) * c)) + d) + e)) + ((-[1+ 0 ]) * (((a + ((-[1+ 0 ]) * c)) + d) + f))) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * ((a + ((-[1+ 0 ]) * b)) + d)))
centralARefine3 a b c d e f g h = solve 8 (λ a b c d e f g h → (((((((con (+ 2) :* a) :+ b) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* h)) :+ (con (-[1+ 0 ]) :* ((((((((con (+ 2) :* a) :+ (con (+ 2) :* b)) :+ (con (+ 3) :* c)) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 2 ]) :* h)))) :+ (((((((a :+ (con (+ 2) :* b)) :+ c) :+ d) :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h))) :+ ((((((a :+ b) :+ c) :+ e) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h))) := (((((((a :+ (con (+ 2) :* ((a :+ d) :+ (con (-[1+ 0 ]) :* h)))) :+ ((a :+ (con (-[1+ 0 ]) :* c)) :+ (con (+ 2) :* d))) :+ (((a :+ (con (-[1+ 0 ]) :* c)) :+ d) :+ e)) :+ (con (-[1+ 0 ]) :* (((a :+ (con (-[1+ 0 ]) :* c)) :+ d) :+ f))) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* ((a :+ (con (-[1+ 0 ]) :* b)) :+ d)))) refl a b c d e f g h

centralARefine4 : ∀ (a b c d e f g h : ℤ) → ((((((((+ 2) * a) + b) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * h)) + ((-[1+ 0 ]) * (((((((((+ 2) * a) + ((+ 2) * b)) + ((+ 3) * c)) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 2 ]) * h)))) + (((((((a + ((+ 2) * b)) + c) + d) + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h))) + ((((a + b) + f) + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h))) ≡ ((((((a + ((a + d) + ((-[1+ 0 ]) * h))) + ((a + ((-[1+ 0 ]) * c)) + ((+ 2) * d))) + (((a + ((-[1+ 0 ]) * c)) + d) + f)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * ((a + ((-[1+ 0 ]) * b)) + d)))
centralARefine4 a b c d e f g h = solve 8 (λ a b c d e f g h → (((((((con (+ 2) :* a) :+ b) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* h)) :+ (con (-[1+ 0 ]) :* ((((((((con (+ 2) :* a) :+ (con (+ 2) :* b)) :+ (con (+ 3) :* c)) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 2 ]) :* h)))) :+ (((((((a :+ (con (+ 2) :* b)) :+ c) :+ d) :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h))) :+ ((((a :+ b) :+ f) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h))) := ((((((a :+ ((a :+ d) :+ (con (-[1+ 0 ]) :* h))) :+ ((a :+ (con (-[1+ 0 ]) :* c)) :+ (con (+ 2) :* d))) :+ (((a :+ (con (-[1+ 0 ]) :* c)) :+ d) :+ f)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* ((a :+ (con (-[1+ 0 ]) :* b)) :+ d)))) refl a b c d e f g h

centralARefine5 : ∀ (a b c d e f g h : ℤ) → ((((a + b) + f) + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h)) ≡ ((((a + ((a + d) + ((-[1+ 0 ]) * h))) + f) + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * ((a + ((-[1+ 0 ]) * b)) + d)))
centralARefine5 a b c d e f g h = solve 8 (λ a b c d e f g h → ((((a :+ b) :+ f) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h)) := ((((a :+ ((a :+ d) :+ (con (-[1+ 0 ]) :* h))) :+ f) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* ((a :+ (con (-[1+ 0 ]) :* b)) :+ d)))) refl a b c d e f g h

centralARefine6 : ∀ (a b c d e f g h : ℤ) → ((b + g) + ((-[1+ 0 ]) * h)) ≡ ((((a + d) + ((-[1+ 0 ]) * h)) + g) + ((-[1+ 0 ]) * ((a + ((-[1+ 0 ]) * b)) + d)))
centralARefine6 a b c d e f g h = solve 8 (λ a b c d e f g h → ((b :+ g) :+ (con (-[1+ 0 ]) :* h)) := ((((a :+ d) :+ (con (-[1+ 0 ]) :* h)) :+ g) :+ (con (-[1+ 0 ]) :* ((a :+ (con (-[1+ 0 ]) :* b)) :+ d)))) refl a b c d e f g h

centralARefine7 : ∀ (a b c d e f g h : ℤ) → (((((((+ 2) * a) + b) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * h)) + ((-[1+ 0 ]) * ((((((a + ((+ 3) * b)) + c) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h)))) + (((((((a + ((+ 2) * b)) + c) + d) + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h))) ≡ ((((a + ((a + d) + ((-[1+ 0 ]) * h))) + ((a + ((-[1+ 0 ]) * c)) + ((+ 2) * d))) + ((-[1+ 0 ]) * (((a + ((-[1+ 0 ]) * c)) + d) + e))) + ((-[1+ 0 ]) * f))
centralARefine7 a b c d e f g h = solve 8 (λ a b c d e f g h → ((((((con (+ 2) :* a) :+ b) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* h)) :+ (con (-[1+ 0 ]) :* ((((((a :+ (con (+ 3) :* b)) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h)))) :+ (((((((a :+ (con (+ 2) :* b)) :+ c) :+ d) :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h))) := ((((a :+ ((a :+ d) :+ (con (-[1+ 0 ]) :* h))) :+ ((a :+ (con (-[1+ 0 ]) :* c)) :+ (con (+ 2) :* d))) :+ (con (-[1+ 0 ]) :* (((a :+ (con (-[1+ 0 ]) :* c)) :+ d) :+ e))) :+ (con (-[1+ 0 ]) :* f))) refl a b c d e f g h
centralARefine : (x : H.Lattice) → centralAZ (E.refineZ x) ≡ E.refineZ (centralAZ x)
centralARefine (v8 a b c d e f g h) = v8Cong
  (centralARefine0 a b c d e f g h)
  (centralARefine1 a b c d e f g h)
  (centralARefine2 a b c d e f g h)
  (centralARefine3 a b c d e f g h)
  (centralARefine4 a b c d e f g h)
  (centralARefine5 a b c d e f g h)
  (centralARefine6 a b c d e f g h)
  (centralARefine7 a b c d e f g h)
centralAInverse0 : ∀ (a b c d e f g h : ℤ) → a ≡ a
centralAInverse0 a b c d e f g h = solve 8 (λ a b c d e f g h → a := a) refl a b c d e f g h

centralAInverse1 : ∀ (a b c d e f g h : ℤ) → ((((a + ((a + ((-[1+ 0 ]) * c)) + ((+ 2) * d))) + ((-[1+ 0 ]) * (((a + ((-[1+ 0 ]) * c)) + d) + f))) + f) + ((-[1+ 0 ]) * ((a + ((-[1+ 0 ]) * b)) + d))) ≡ b
centralAInverse1 a b c d e f g h = solve 8 (λ a b c d e f g h → ((((a :+ ((a :+ (con (-[1+ 0 ]) :* c)) :+ (con (+ 2) :* d))) :+ (con (-[1+ 0 ]) :* (((a :+ (con (-[1+ 0 ]) :* c)) :+ d) :+ f))) :+ f) :+ (con (-[1+ 0 ]) :* ((a :+ (con (-[1+ 0 ]) :* b)) :+ d))) := b) refl a b c d e f g h

centralAInverse2 : ∀ (a b c d e f g h : ℤ) → (((a + ((a + ((-[1+ 0 ]) * c)) + ((+ 2) * d))) + ((-[1+ 1 ]) * (((a + ((-[1+ 0 ]) * c)) + d) + f))) + ((+ 2) * f)) ≡ c
centralAInverse2 a b c d e f g h = solve 8 (λ a b c d e f g h → (((a :+ ((a :+ (con (-[1+ 0 ]) :* c)) :+ (con (+ 2) :* d))) :+ (con (-[1+ 1 ]) :* (((a :+ (con (-[1+ 0 ]) :* c)) :+ d) :+ f))) :+ (con (+ 2) :* f)) := c) refl a b c d e f g h

centralAInverse3 : ∀ (a b c d e f g h : ℤ) → ((((a + ((-[1+ 0 ]) * c)) + ((+ 2) * d)) + ((-[1+ 0 ]) * (((a + ((-[1+ 0 ]) * c)) + d) + f))) + f) ≡ d
centralAInverse3 a b c d e f g h = solve 8 (λ a b c d e f g h → ((((a :+ (con (-[1+ 0 ]) :* c)) :+ (con (+ 2) :* d)) :+ (con (-[1+ 0 ]) :* (((a :+ (con (-[1+ 0 ]) :* c)) :+ d) :+ f))) :+ f) := d) refl a b c d e f g h

centralAInverse4 : ∀ (a b c d e f g h : ℤ) → (((((a + ((-[1+ 0 ]) * c)) + d) + e) + ((-[1+ 0 ]) * (((a + ((-[1+ 0 ]) * c)) + d) + f))) + f) ≡ e
centralAInverse4 a b c d e f g h = solve 8 (λ a b c d e f g h → (((((a :+ (con (-[1+ 0 ]) :* c)) :+ d) :+ e) :+ (con (-[1+ 0 ]) :* (((a :+ (con (-[1+ 0 ]) :* c)) :+ d) :+ f))) :+ f) := e) refl a b c d e f g h

centralAInverse5 : ∀ (a b c d e f g h : ℤ) → f ≡ f
centralAInverse5 a b c d e f g h = solve 8 (λ a b c d e f g h → f := f) refl a b c d e f g h

centralAInverse6 : ∀ (a b c d e f g h : ℤ) → g ≡ g
centralAInverse6 a b c d e f g h = solve 8 (λ a b c d e f g h → g := g) refl a b c d e f g h

centralAInverse7 : ∀ (a b c d e f g h : ℤ) → ((((a + ((-[1+ 0 ]) * ((a + d) + ((-[1+ 0 ]) * h)))) + ((a + ((-[1+ 0 ]) * c)) + ((+ 2) * d))) + ((-[1+ 0 ]) * (((a + ((-[1+ 0 ]) * c)) + d) + f))) + f) ≡ h
centralAInverse7 a b c d e f g h = solve 8 (λ a b c d e f g h → ((((a :+ (con (-[1+ 0 ]) :* ((a :+ d) :+ (con (-[1+ 0 ]) :* h)))) :+ ((a :+ (con (-[1+ 0 ]) :* c)) :+ (con (+ 2) :* d))) :+ (con (-[1+ 0 ]) :* (((a :+ (con (-[1+ 0 ]) :* c)) :+ d) :+ f))) :+ f) := h) refl a b c d e f g h
centralAInverse : (x : H.Lattice) → inverseAZ (centralAZ x) ≡ x
centralAInverse (v8 a b c d e f g h) = v8Cong
  (centralAInverse0 a b c d e f g h)
  (centralAInverse1 a b c d e f g h)
  (centralAInverse2 a b c d e f g h)
  (centralAInverse3 a b c d e f g h)
  (centralAInverse4 a b c d e f g h)
  (centralAInverse5 a b c d e f g h)
  (centralAInverse6 a b c d e f g h)
  (centralAInverse7 a b c d e f g h)
centralBAdd0 : ∀ (a b c d e f g h i j k l m n o p : ℤ) → (((-[1+ 0 ]) * (a + i)) + (b + j)) ≡ ((((-[1+ 0 ]) * a) + b) + (((-[1+ 0 ]) * i) + j))
centralBAdd0 a b c d e f g h i j k l m n o p = solve 16 (λ a b c d e f g h i j k l m n o p → ((con (-[1+ 0 ]) :* (a :+ i)) :+ (b :+ j)) := (((con (-[1+ 0 ]) :* a) :+ b) :+ ((con (-[1+ 0 ]) :* i) :+ j))) refl a b c d e f g h i j k l m n o p

centralBAdd1 : ∀ (a b c d e f g h i j k l m n o p : ℤ) → (((-[1+ 0 ]) * (a + i)) + (c + k)) ≡ ((((-[1+ 0 ]) * a) + c) + (((-[1+ 0 ]) * i) + k))
centralBAdd1 a b c d e f g h i j k l m n o p = solve 16 (λ a b c d e f g h i j k l m n o p → ((con (-[1+ 0 ]) :* (a :+ i)) :+ (c :+ k)) := (((con (-[1+ 0 ]) :* a) :+ c) :+ ((con (-[1+ 0 ]) :* i) :+ k))) refl a b c d e f g h i j k l m n o p

centralBAdd2 : ∀ (a b c d e f g h i j k l m n o p : ℤ) → ((((-[1+ 0 ]) * (a + i)) + (d + l)) + (h + p)) ≡ (((((-[1+ 0 ]) * a) + d) + h) + ((((-[1+ 0 ]) * i) + l) + p))
centralBAdd2 a b c d e f g h i j k l m n o p = solve 16 (λ a b c d e f g h i j k l m n o p → (((con (-[1+ 0 ]) :* (a :+ i)) :+ (d :+ l)) :+ (h :+ p)) := ((((con (-[1+ 0 ]) :* a) :+ d) :+ h) :+ (((con (-[1+ 0 ]) :* i) :+ l) :+ p))) refl a b c d e f g h i j k l m n o p

centralBAdd3 : ∀ (a b c d e f g h i j k l m n o p : ℤ) → ((((-[1+ 0 ]) * (a + i)) + (e + m)) + (h + p)) ≡ (((((-[1+ 0 ]) * a) + e) + h) + ((((-[1+ 0 ]) * i) + m) + p))
centralBAdd3 a b c d e f g h i j k l m n o p = solve 16 (λ a b c d e f g h i j k l m n o p → (((con (-[1+ 0 ]) :* (a :+ i)) :+ (e :+ m)) :+ (h :+ p)) := ((((con (-[1+ 0 ]) :* a) :+ e) :+ h) :+ (((con (-[1+ 0 ]) :* i) :+ m) :+ p))) refl a b c d e f g h i j k l m n o p

centralBAdd4 : ∀ (a b c d e f g h i j k l m n o p : ℤ) → ((((-[1+ 0 ]) * (a + i)) + (f + n)) + (h + p)) ≡ (((((-[1+ 0 ]) * a) + f) + h) + ((((-[1+ 0 ]) * i) + n) + p))
centralBAdd4 a b c d e f g h i j k l m n o p = solve 16 (λ a b c d e f g h i j k l m n o p → (((con (-[1+ 0 ]) :* (a :+ i)) :+ (f :+ n)) :+ (h :+ p)) := ((((con (-[1+ 0 ]) :* a) :+ f) :+ h) :+ (((con (-[1+ 0 ]) :* i) :+ n) :+ p))) refl a b c d e f g h i j k l m n o p

centralBAdd5 : ∀ (a b c d e f g h i j k l m n o p : ℤ) → ((((-[1+ 0 ]) * (a + i)) + (g + o)) + (h + p)) ≡ (((((-[1+ 0 ]) * a) + g) + h) + ((((-[1+ 0 ]) * i) + o) + p))
centralBAdd5 a b c d e f g h i j k l m n o p = solve 16 (λ a b c d e f g h i j k l m n o p → (((con (-[1+ 0 ]) :* (a :+ i)) :+ (g :+ o)) :+ (h :+ p)) := ((((con (-[1+ 0 ]) :* a) :+ g) :+ h) :+ (((con (-[1+ 0 ]) :* i) :+ o) :+ p))) refl a b c d e f g h i j k l m n o p

centralBAdd6 : ∀ (a b c d e f g h i j k l m n o p : ℤ) → (((-[1+ 0 ]) * (a + i)) + (h + p)) ≡ ((((-[1+ 0 ]) * a) + h) + (((-[1+ 0 ]) * i) + p))
centralBAdd6 a b c d e f g h i j k l m n o p = solve 16 (λ a b c d e f g h i j k l m n o p → ((con (-[1+ 0 ]) :* (a :+ i)) :+ (h :+ p)) := (((con (-[1+ 0 ]) :* a) :+ h) :+ ((con (-[1+ 0 ]) :* i) :+ p))) refl a b c d e f g h i j k l m n o p

centralBAdd7 : ∀ (a b c d e f g h i j k l m n o p : ℤ) → (((-[1+ 0 ]) * (a + i)) + (d + l)) ≡ ((((-[1+ 0 ]) * a) + d) + (((-[1+ 0 ]) * i) + l))
centralBAdd7 a b c d e f g h i j k l m n o p = solve 16 (λ a b c d e f g h i j k l m n o p → ((con (-[1+ 0 ]) :* (a :+ i)) :+ (d :+ l)) := (((con (-[1+ 0 ]) :* a) :+ d) :+ ((con (-[1+ 0 ]) :* i) :+ l))) refl a b c d e f g h i j k l m n o p
centralBAdd : (x y : H.Lattice) → centralBZ (H.addZ x y) ≡ H.addZ (centralBZ x) (centralBZ y)
centralBAdd (v8 a b c d e f g h) (v8 i j k l m n o p) = v8Cong
  (centralBAdd0 a b c d e f g h i j k l m n o p)
  (centralBAdd1 a b c d e f g h i j k l m n o p)
  (centralBAdd2 a b c d e f g h i j k l m n o p)
  (centralBAdd3 a b c d e f g h i j k l m n o p)
  (centralBAdd4 a b c d e f g h i j k l m n o p)
  (centralBAdd5 a b c d e f g h i j k l m n o p)
  (centralBAdd6 a b c d e f g h i j k l m n o p)
  (centralBAdd7 a b c d e f g h i j k l m n o p)
centralBRefine0 : ∀ (a b c d e f g h : ℤ) → (((-[1+ 0 ]) * (((((+ 2) * a) + b) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * h))) + ((((((a + ((+ 3) * b)) + c) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h))) ≡ (((((+ 2) * (((-[1+ 0 ]) * a) + b)) + (((-[1+ 0 ]) * a) + c)) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * a) + g) + h))) + ((-[1+ 0 ]) * (((-[1+ 0 ]) * a) + d)))
centralBRefine0 a b c d e f g h = solve 8 (λ a b c d e f g h → ((con (-[1+ 0 ]) :* ((((con (+ 2) :* a) :+ b) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* h))) :+ ((((((a :+ (con (+ 3) :* b)) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h))) := ((((con (+ 2) :* ((con (-[1+ 0 ]) :* a) :+ b)) :+ ((con (-[1+ 0 ]) :* a) :+ c)) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* a) :+ g) :+ h))) :+ (con (-[1+ 0 ]) :* ((con (-[1+ 0 ]) :* a) :+ d)))) refl a b c d e f g h

centralBRefine1 : ∀ (a b c d e f g h : ℤ) → (((-[1+ 0 ]) * (((((+ 2) * a) + b) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * h))) + (((((((((+ 2) * a) + ((+ 2) * b)) + ((+ 3) * c)) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 2 ]) * h))) ≡ (((((((((-[1+ 0 ]) * a) + b) + ((+ 3) * (((-[1+ 0 ]) * a) + c))) + ((((-[1+ 0 ]) * a) + d) + h)) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * a) + e) + h))) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * a) + g) + h))) + ((-[1+ 0 ]) * (((-[1+ 0 ]) * a) + h))) + ((-[1+ 1 ]) * (((-[1+ 0 ]) * a) + d)))
centralBRefine1 a b c d e f g h = solve 8 (λ a b c d e f g h → ((con (-[1+ 0 ]) :* ((((con (+ 2) :* a) :+ b) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* h))) :+ ((((((((con (+ 2) :* a) :+ (con (+ 2) :* b)) :+ (con (+ 3) :* c)) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 2 ]) :* h))) := ((((((((con (-[1+ 0 ]) :* a) :+ b) :+ (con (+ 3) :* ((con (-[1+ 0 ]) :* a) :+ c))) :+ (((con (-[1+ 0 ]) :* a) :+ d) :+ h)) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* a) :+ e) :+ h))) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* a) :+ g) :+ h))) :+ (con (-[1+ 0 ]) :* ((con (-[1+ 0 ]) :* a) :+ h))) :+ (con (-[1+ 1 ]) :* ((con (-[1+ 0 ]) :* a) :+ d)))) refl a b c d e f g h

centralBRefine2 : ∀ (a b c d e f g h : ℤ) → ((((-[1+ 0 ]) * (((((+ 2) * a) + b) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * h))) + (((((((a + ((+ 2) * b)) + c) + d) + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h))) + ((((a + b) + c) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * f))) ≡ (((((((((+ 2) * (((-[1+ 0 ]) * a) + b)) + ((+ 2) * (((-[1+ 0 ]) * a) + c))) + ((+ 3) * ((((-[1+ 0 ]) * a) + d) + h))) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * a) + e) + h))) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * a) + f) + h))) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * a) + g) + h))) + ((-[1+ 0 ]) * (((-[1+ 0 ]) * a) + h))) + ((-[1+ 2 ]) * (((-[1+ 0 ]) * a) + d)))
centralBRefine2 a b c d e f g h = solve 8 (λ a b c d e f g h → (((con (-[1+ 0 ]) :* ((((con (+ 2) :* a) :+ b) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* h))) :+ (((((((a :+ (con (+ 2) :* b)) :+ c) :+ d) :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h))) :+ ((((a :+ b) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* f))) := ((((((((con (+ 2) :* ((con (-[1+ 0 ]) :* a) :+ b)) :+ (con (+ 2) :* ((con (-[1+ 0 ]) :* a) :+ c))) :+ (con (+ 3) :* (((con (-[1+ 0 ]) :* a) :+ d) :+ h))) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* a) :+ e) :+ h))) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* a) :+ f) :+ h))) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* a) :+ g) :+ h))) :+ (con (-[1+ 0 ]) :* ((con (-[1+ 0 ]) :* a) :+ h))) :+ (con (-[1+ 2 ]) :* ((con (-[1+ 0 ]) :* a) :+ d)))) refl a b c d e f g h

centralBRefine3 : ∀ (a b c d e f g h : ℤ) → ((((-[1+ 0 ]) * (((((+ 2) * a) + b) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * h))) + ((((((a + b) + c) + e) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h))) + ((((a + b) + c) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * f))) ≡ ((((((((((-[1+ 0 ]) * a) + b) + ((+ 2) * (((-[1+ 0 ]) * a) + c))) + ((((-[1+ 0 ]) * a) + d) + h)) + ((((-[1+ 0 ]) * a) + e) + h)) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * a) + f) + h))) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * a) + g) + h))) + ((-[1+ 0 ]) * (((-[1+ 0 ]) * a) + h))) + ((-[1+ 1 ]) * (((-[1+ 0 ]) * a) + d)))
centralBRefine3 a b c d e f g h = solve 8 (λ a b c d e f g h → (((con (-[1+ 0 ]) :* ((((con (+ 2) :* a) :+ b) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* h))) :+ ((((((a :+ b) :+ c) :+ e) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h))) :+ ((((a :+ b) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* f))) := (((((((((con (-[1+ 0 ]) :* a) :+ b) :+ (con (+ 2) :* ((con (-[1+ 0 ]) :* a) :+ c))) :+ (((con (-[1+ 0 ]) :* a) :+ d) :+ h)) :+ (((con (-[1+ 0 ]) :* a) :+ e) :+ h)) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* a) :+ f) :+ h))) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* a) :+ g) :+ h))) :+ (con (-[1+ 0 ]) :* ((con (-[1+ 0 ]) :* a) :+ h))) :+ (con (-[1+ 1 ]) :* ((con (-[1+ 0 ]) :* a) :+ d)))) refl a b c d e f g h

centralBRefine4 : ∀ (a b c d e f g h : ℤ) → ((((-[1+ 0 ]) * (((((+ 2) * a) + b) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * h))) + ((((a + b) + f) + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h))) + ((((a + b) + c) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * f))) ≡ (((((((((-[1+ 0 ]) * a) + b) + (((-[1+ 0 ]) * a) + c)) + ((((-[1+ 0 ]) * a) + d) + h)) + ((((-[1+ 0 ]) * a) + f) + h)) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * a) + g) + h))) + ((-[1+ 0 ]) * (((-[1+ 0 ]) * a) + h))) + ((-[1+ 1 ]) * (((-[1+ 0 ]) * a) + d)))
centralBRefine4 a b c d e f g h = solve 8 (λ a b c d e f g h → (((con (-[1+ 0 ]) :* ((((con (+ 2) :* a) :+ b) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* h))) :+ ((((a :+ b) :+ f) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h))) :+ ((((a :+ b) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* f))) := ((((((((con (-[1+ 0 ]) :* a) :+ b) :+ ((con (-[1+ 0 ]) :* a) :+ c)) :+ (((con (-[1+ 0 ]) :* a) :+ d) :+ h)) :+ (((con (-[1+ 0 ]) :* a) :+ f) :+ h)) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* a) :+ g) :+ h))) :+ (con (-[1+ 0 ]) :* ((con (-[1+ 0 ]) :* a) :+ h))) :+ (con (-[1+ 1 ]) :* ((con (-[1+ 0 ]) :* a) :+ d)))) refl a b c d e f g h

centralBRefine5 : ∀ (a b c d e f g h : ℤ) → ((((-[1+ 0 ]) * (((((+ 2) * a) + b) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * h))) + ((b + g) + ((-[1+ 0 ]) * h))) + ((((a + b) + c) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * f))) ≡ (((((((-[1+ 0 ]) * a) + b) + (((-[1+ 0 ]) * a) + c)) + ((((-[1+ 0 ]) * a) + g) + h)) + ((-[1+ 0 ]) * (((-[1+ 0 ]) * a) + h))) + ((-[1+ 0 ]) * (((-[1+ 0 ]) * a) + d)))
centralBRefine5 a b c d e f g h = solve 8 (λ a b c d e f g h → (((con (-[1+ 0 ]) :* ((((con (+ 2) :* a) :+ b) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* h))) :+ ((b :+ g) :+ (con (-[1+ 0 ]) :* h))) :+ ((((a :+ b) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* f))) := ((((((con (-[1+ 0 ]) :* a) :+ b) :+ ((con (-[1+ 0 ]) :* a) :+ c)) :+ (((con (-[1+ 0 ]) :* a) :+ g) :+ h)) :+ (con (-[1+ 0 ]) :* ((con (-[1+ 0 ]) :* a) :+ h))) :+ (con (-[1+ 0 ]) :* ((con (-[1+ 0 ]) :* a) :+ d)))) refl a b c d e f g h

centralBRefine6 : ∀ (a b c d e f g h : ℤ) → (((-[1+ 0 ]) * (((((+ 2) * a) + b) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * h))) + ((((a + b) + c) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * f))) ≡ (((((-[1+ 0 ]) * a) + c) + (((-[1+ 0 ]) * a) + h)) + ((-[1+ 0 ]) * (((-[1+ 0 ]) * a) + d)))
centralBRefine6 a b c d e f g h = solve 8 (λ a b c d e f g h → ((con (-[1+ 0 ]) :* ((((con (+ 2) :* a) :+ b) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* h))) :+ ((((a :+ b) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* f))) := ((((con (-[1+ 0 ]) :* a) :+ c) :+ ((con (-[1+ 0 ]) :* a) :+ h)) :+ (con (-[1+ 0 ]) :* ((con (-[1+ 0 ]) :* a) :+ d)))) refl a b c d e f g h

centralBRefine7 : ∀ (a b c d e f g h : ℤ) → (((-[1+ 0 ]) * (((((+ 2) * a) + b) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * h))) + (((((((a + ((+ 2) * b)) + c) + d) + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h))) ≡ (((((((-[1+ 0 ]) * a) + b) + (((-[1+ 0 ]) * a) + c)) + ((((-[1+ 0 ]) * a) + d) + h)) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * a) + e) + h))) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * a) + g) + h)))
centralBRefine7 a b c d e f g h = solve 8 (λ a b c d e f g h → ((con (-[1+ 0 ]) :* ((((con (+ 2) :* a) :+ b) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* h))) :+ (((((((a :+ (con (+ 2) :* b)) :+ c) :+ d) :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h))) := ((((((con (-[1+ 0 ]) :* a) :+ b) :+ ((con (-[1+ 0 ]) :* a) :+ c)) :+ (((con (-[1+ 0 ]) :* a) :+ d) :+ h)) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* a) :+ e) :+ h))) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* a) :+ g) :+ h)))) refl a b c d e f g h
centralBRefine : (x : H.Lattice) → centralBZ (E.refineZ x) ≡ E.refineZ (centralBZ x)
centralBRefine (v8 a b c d e f g h) = v8Cong
  (centralBRefine0 a b c d e f g h)
  (centralBRefine1 a b c d e f g h)
  (centralBRefine2 a b c d e f g h)
  (centralBRefine3 a b c d e f g h)
  (centralBRefine4 a b c d e f g h)
  (centralBRefine5 a b c d e f g h)
  (centralBRefine6 a b c d e f g h)
  (centralBRefine7 a b c d e f g h)
centralBInverse0 : ∀ (a b c d e f g h : ℤ) → ((((((-[1+ 0 ]) * a) + d) + h) + ((-[1+ 0 ]) * (((-[1+ 0 ]) * a) + h))) + ((-[1+ 0 ]) * (((-[1+ 0 ]) * a) + d))) ≡ a
centralBInverse0 a b c d e f g h = solve 8 (λ a b c d e f g h → (((((con (-[1+ 0 ]) :* a) :+ d) :+ h) :+ (con (-[1+ 0 ]) :* ((con (-[1+ 0 ]) :* a) :+ h))) :+ (con (-[1+ 0 ]) :* ((con (-[1+ 0 ]) :* a) :+ d))) := a) refl a b c d e f g h

centralBInverse1 : ∀ (a b c d e f g h : ℤ) → ((((((-[1+ 0 ]) * a) + b) + ((((-[1+ 0 ]) * a) + d) + h)) + ((-[1+ 0 ]) * (((-[1+ 0 ]) * a) + h))) + ((-[1+ 0 ]) * (((-[1+ 0 ]) * a) + d))) ≡ b
centralBInverse1 a b c d e f g h = solve 8 (λ a b c d e f g h → (((((con (-[1+ 0 ]) :* a) :+ b) :+ (((con (-[1+ 0 ]) :* a) :+ d) :+ h)) :+ (con (-[1+ 0 ]) :* ((con (-[1+ 0 ]) :* a) :+ h))) :+ (con (-[1+ 0 ]) :* ((con (-[1+ 0 ]) :* a) :+ d))) := b) refl a b c d e f g h

centralBInverse2 : ∀ (a b c d e f g h : ℤ) → ((((((-[1+ 0 ]) * a) + c) + ((((-[1+ 0 ]) * a) + d) + h)) + ((-[1+ 0 ]) * (((-[1+ 0 ]) * a) + h))) + ((-[1+ 0 ]) * (((-[1+ 0 ]) * a) + d))) ≡ c
centralBInverse2 a b c d e f g h = solve 8 (λ a b c d e f g h → (((((con (-[1+ 0 ]) :* a) :+ c) :+ (((con (-[1+ 0 ]) :* a) :+ d) :+ h)) :+ (con (-[1+ 0 ]) :* ((con (-[1+ 0 ]) :* a) :+ h))) :+ (con (-[1+ 0 ]) :* ((con (-[1+ 0 ]) :* a) :+ d))) := c) refl a b c d e f g h

centralBInverse3 : ∀ (a b c d e f g h : ℤ) → (((((-[1+ 0 ]) * a) + d) + h) + ((-[1+ 0 ]) * (((-[1+ 0 ]) * a) + h))) ≡ d
centralBInverse3 a b c d e f g h = solve 8 (λ a b c d e f g h → ((((con (-[1+ 0 ]) :* a) :+ d) :+ h) :+ (con (-[1+ 0 ]) :* ((con (-[1+ 0 ]) :* a) :+ h))) := d) refl a b c d e f g h

centralBInverse4 : ∀ (a b c d e f g h : ℤ) → (((((-[1+ 0 ]) * a) + e) + h) + ((-[1+ 0 ]) * (((-[1+ 0 ]) * a) + h))) ≡ e
centralBInverse4 a b c d e f g h = solve 8 (λ a b c d e f g h → ((((con (-[1+ 0 ]) :* a) :+ e) :+ h) :+ (con (-[1+ 0 ]) :* ((con (-[1+ 0 ]) :* a) :+ h))) := e) refl a b c d e f g h

centralBInverse5 : ∀ (a b c d e f g h : ℤ) → (((((-[1+ 0 ]) * a) + f) + h) + ((-[1+ 0 ]) * (((-[1+ 0 ]) * a) + h))) ≡ f
centralBInverse5 a b c d e f g h = solve 8 (λ a b c d e f g h → ((((con (-[1+ 0 ]) :* a) :+ f) :+ h) :+ (con (-[1+ 0 ]) :* ((con (-[1+ 0 ]) :* a) :+ h))) := f) refl a b c d e f g h

centralBInverse6 : ∀ (a b c d e f g h : ℤ) → (((((-[1+ 0 ]) * a) + g) + h) + ((-[1+ 0 ]) * (((-[1+ 0 ]) * a) + h))) ≡ g
centralBInverse6 a b c d e f g h = solve 8 (λ a b c d e f g h → ((((con (-[1+ 0 ]) :* a) :+ g) :+ h) :+ (con (-[1+ 0 ]) :* ((con (-[1+ 0 ]) :* a) :+ h))) := g) refl a b c d e f g h

centralBInverse7 : ∀ (a b c d e f g h : ℤ) → (((((-[1+ 0 ]) * a) + d) + h) + ((-[1+ 0 ]) * (((-[1+ 0 ]) * a) + d))) ≡ h
centralBInverse7 a b c d e f g h = solve 8 (λ a b c d e f g h → ((((con (-[1+ 0 ]) :* a) :+ d) :+ h) :+ (con (-[1+ 0 ]) :* ((con (-[1+ 0 ]) :* a) :+ d))) := h) refl a b c d e f g h
centralBInverse : (x : H.Lattice) → inverseBZ (centralBZ x) ≡ x
centralBInverse (v8 a b c d e f g h) = v8Cong
  (centralBInverse0 a b c d e f g h)
  (centralBInverse1 a b c d e f g h)
  (centralBInverse2 a b c d e f g h)
  (centralBInverse3 a b c d e f g h)
  (centralBInverse4 a b c d e f g h)
  (centralBInverse5 a b c d e f g h)
  (centralBInverse6 a b c d e f g h)
  (centralBInverse7 a b c d e f g h)
normalizerAdd0 : ∀ (a b c d e f g h i j k l m n o p : ℤ) → ((((-[1+ 0 ]) * (c + k)) + (d + l)) + (h + p)) ≡ (((((-[1+ 0 ]) * c) + d) + h) + ((((-[1+ 0 ]) * k) + l) + p))
normalizerAdd0 a b c d e f g h i j k l m n o p = solve 16 (λ a b c d e f g h i j k l m n o p → (((con (-[1+ 0 ]) :* (c :+ k)) :+ (d :+ l)) :+ (h :+ p)) := ((((con (-[1+ 0 ]) :* c) :+ d) :+ h) :+ (((con (-[1+ 0 ]) :* k) :+ l) :+ p))) refl a b c d e f g h i j k l m n o p

normalizerAdd1 : ∀ (a b c d e f g h i j k l m n o p : ℤ) → ((((-[1+ 0 ]) * (b + j)) + (d + l)) + (h + p)) ≡ (((((-[1+ 0 ]) * b) + d) + h) + ((((-[1+ 0 ]) * j) + l) + p))
normalizerAdd1 a b c d e f g h i j k l m n o p = solve 16 (λ a b c d e f g h i j k l m n o p → (((con (-[1+ 0 ]) :* (b :+ j)) :+ (d :+ l)) :+ (h :+ p)) := ((((con (-[1+ 0 ]) :* b) :+ d) :+ h) :+ (((con (-[1+ 0 ]) :* j) :+ l) :+ p))) refl a b c d e f g h i j k l m n o p

normalizerAdd2 : ∀ (a b c d e f g h i j k l m n o p : ℤ) → ((((-[1+ 0 ]) * (a + i)) + (d + l)) + (h + p)) ≡ (((((-[1+ 0 ]) * a) + d) + h) + ((((-[1+ 0 ]) * i) + l) + p))
normalizerAdd2 a b c d e f g h i j k l m n o p = solve 16 (λ a b c d e f g h i j k l m n o p → (((con (-[1+ 0 ]) :* (a :+ i)) :+ (d :+ l)) :+ (h :+ p)) := ((((con (-[1+ 0 ]) :* a) :+ d) :+ h) :+ (((con (-[1+ 0 ]) :* i) :+ l) :+ p))) refl a b c d e f g h i j k l m n o p

normalizerAdd3 : ∀ (a b c d e f g h i j k l m n o p : ℤ) → (d + l) ≡ (d + l)
normalizerAdd3 a b c d e f g h i j k l m n o p = solve 16 (λ a b c d e f g h i j k l m n o p → (d :+ l) := (d :+ l)) refl a b c d e f g h i j k l m n o p

normalizerAdd4 : ∀ (a b c d e f g h i j k l m n o p : ℤ) → ((d + l) + ((-[1+ 0 ]) * (g + o))) ≡ ((d + ((-[1+ 0 ]) * g)) + (l + ((-[1+ 0 ]) * o)))
normalizerAdd4 a b c d e f g h i j k l m n o p = solve 16 (λ a b c d e f g h i j k l m n o p → ((d :+ l) :+ (con (-[1+ 0 ]) :* (g :+ o))) := ((d :+ (con (-[1+ 0 ]) :* g)) :+ (l :+ (con (-[1+ 0 ]) :* o)))) refl a b c d e f g h i j k l m n o p

normalizerAdd5 : ∀ (a b c d e f g h i j k l m n o p : ℤ) → ((d + l) + ((-[1+ 0 ]) * (f + n))) ≡ ((d + ((-[1+ 0 ]) * f)) + (l + ((-[1+ 0 ]) * n)))
normalizerAdd5 a b c d e f g h i j k l m n o p = solve 16 (λ a b c d e f g h i j k l m n o p → ((d :+ l) :+ (con (-[1+ 0 ]) :* (f :+ n))) := ((d :+ (con (-[1+ 0 ]) :* f)) :+ (l :+ (con (-[1+ 0 ]) :* n)))) refl a b c d e f g h i j k l m n o p

normalizerAdd6 : ∀ (a b c d e f g h i j k l m n o p : ℤ) → ((d + l) + ((-[1+ 0 ]) * (e + m))) ≡ ((d + ((-[1+ 0 ]) * e)) + (l + ((-[1+ 0 ]) * m)))
normalizerAdd6 a b c d e f g h i j k l m n o p = solve 16 (λ a b c d e f g h i j k l m n o p → ((d :+ l) :+ (con (-[1+ 0 ]) :* (e :+ m))) := ((d :+ (con (-[1+ 0 ]) :* e)) :+ (l :+ (con (-[1+ 0 ]) :* m)))) refl a b c d e f g h i j k l m n o p

normalizerAdd7 : ∀ (a b c d e f g h i j k l m n o p : ℤ) → (h + p) ≡ (h + p)
normalizerAdd7 a b c d e f g h i j k l m n o p = solve 16 (λ a b c d e f g h i j k l m n o p → (h :+ p) := (h :+ p)) refl a b c d e f g h i j k l m n o p
normalizerAdd : (x y : H.Lattice) → normalizerZ (H.addZ x y) ≡ H.addZ (normalizerZ x) (normalizerZ y)
normalizerAdd (v8 a b c d e f g h) (v8 i j k l m n o p) = v8Cong
  (normalizerAdd0 a b c d e f g h i j k l m n o p)
  (normalizerAdd1 a b c d e f g h i j k l m n o p)
  (normalizerAdd2 a b c d e f g h i j k l m n o p)
  (normalizerAdd3 a b c d e f g h i j k l m n o p)
  (normalizerAdd4 a b c d e f g h i j k l m n o p)
  (normalizerAdd5 a b c d e f g h i j k l m n o p)
  (normalizerAdd6 a b c d e f g h i j k l m n o p)
  (normalizerAdd7 a b c d e f g h i j k l m n o p)
normalizerRefine0 : ∀ (a b c d e f g h : ℤ) → ((((-[1+ 0 ]) * (((((((((+ 2) * a) + ((+ 2) * b)) + ((+ 3) * c)) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 2 ]) * h))) + (((((((a + ((+ 2) * b)) + c) + d) + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h))) + ((((a + b) + c) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * f))) ≡ (((((+ 2) * ((((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h)) + (d + ((-[1+ 0 ]) * f))) + h)) + ((((((((-[1+ 0 ]) * ((((-[1+ 0 ]) * c) + d) + h)) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h))) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * a) + d) + h))) + d) + (d + ((-[1+ 0 ]) * f))) + (d + ((-[1+ 0 ]) * e))) + ((+ 2) * h))) + ((-[1+ 0 ]) * ((((((-[1+ 0 ]) * ((((-[1+ 0 ]) * c) + d) + h)) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h))) + (d + ((-[1+ 0 ]) * f))) + (d + ((-[1+ 0 ]) * e))) + h))) + ((-[1+ 0 ]) * (((((((-[1+ 0 ]) * ((((-[1+ 0 ]) * c) + d) + h)) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h))) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * a) + d) + h))) + d) + (d + ((-[1+ 0 ]) * f))) + ((+ 2) * h))))
normalizerRefine0 a b c d e f g h = solve 8 (λ a b c d e f g h → (((con (-[1+ 0 ]) :* ((((((((con (+ 2) :* a) :+ (con (+ 2) :* b)) :+ (con (+ 3) :* c)) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 2 ]) :* h))) :+ (((((((a :+ (con (+ 2) :* b)) :+ c) :+ d) :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h))) :+ ((((a :+ b) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* f))) := ((((con (+ 2) :* (((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h)) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ h)) :+ (((((((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* c) :+ d) :+ h)) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h))) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* a) :+ d) :+ h))) :+ d) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ (d :+ (con (-[1+ 0 ]) :* e))) :+ (con (+ 2) :* h))) :+ (con (-[1+ 0 ]) :* (((((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* c) :+ d) :+ h)) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h))) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ (d :+ (con (-[1+ 0 ]) :* e))) :+ h))) :+ (con (-[1+ 0 ]) :* ((((((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* c) :+ d) :+ h)) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h))) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* a) :+ d) :+ h))) :+ d) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ (con (+ 2) :* h))))) refl a b c d e f g h

normalizerRefine1 : ∀ (a b c d e f g h : ℤ) → ((((-[1+ 0 ]) * ((((((a + ((+ 3) * b)) + c) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h))) + (((((((a + ((+ 2) * b)) + c) + d) + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h))) + ((((a + b) + c) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * f))) ≡ ((((((((((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h)) + (d + ((-[1+ 0 ]) * f))) + h) + ((+ 3) * ((((((((-[1+ 0 ]) * ((((-[1+ 0 ]) * c) + d) + h)) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h))) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * a) + d) + h))) + d) + (d + ((-[1+ 0 ]) * f))) + (d + ((-[1+ 0 ]) * e))) + ((+ 2) * h)))) + (((((((((-[1+ 1 ]) * ((((-[1+ 0 ]) * c) + d) + h)) + ((-[1+ 1 ]) * ((((-[1+ 0 ]) * b) + d) + h))) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * a) + d) + h))) + d) + (d + ((-[1+ 0 ]) * g))) + (d + ((-[1+ 0 ]) * f))) + (d + ((-[1+ 0 ]) * e))) + ((+ 3) * h))) + ((-[1+ 0 ]) * (((((((((-[1+ 0 ]) * ((((-[1+ 0 ]) * c) + d) + h)) + ((-[1+ 1 ]) * ((((-[1+ 0 ]) * b) + d) + h))) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * a) + d) + h))) + d) + (d + ((-[1+ 0 ]) * g))) + (d + ((-[1+ 0 ]) * f))) + (d + ((-[1+ 0 ]) * e))) + ((+ 2) * h)))) + ((-[1+ 0 ]) * ((((((-[1+ 0 ]) * ((((-[1+ 0 ]) * c) + d) + h)) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h))) + (d + ((-[1+ 0 ]) * f))) + (d + ((-[1+ 0 ]) * e))) + h))) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h)) + (d + ((-[1+ 0 ]) * e))) + h))) + ((-[1+ 1 ]) * (((((((-[1+ 0 ]) * ((((-[1+ 0 ]) * c) + d) + h)) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h))) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * a) + d) + h))) + d) + (d + ((-[1+ 0 ]) * f))) + ((+ 2) * h))))
normalizerRefine1 a b c d e f g h = solve 8 (λ a b c d e f g h → (((con (-[1+ 0 ]) :* ((((((a :+ (con (+ 3) :* b)) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h))) :+ (((((((a :+ (con (+ 2) :* b)) :+ c) :+ d) :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h))) :+ ((((a :+ b) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* f))) := (((((((((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h)) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ h) :+ (con (+ 3) :* (((((((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* c) :+ d) :+ h)) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h))) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* a) :+ d) :+ h))) :+ d) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ (d :+ (con (-[1+ 0 ]) :* e))) :+ (con (+ 2) :* h)))) :+ ((((((((con (-[1+ 1 ]) :* (((con (-[1+ 0 ]) :* c) :+ d) :+ h)) :+ (con (-[1+ 1 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h))) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* a) :+ d) :+ h))) :+ d) :+ (d :+ (con (-[1+ 0 ]) :* g))) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ (d :+ (con (-[1+ 0 ]) :* e))) :+ (con (+ 3) :* h))) :+ (con (-[1+ 0 ]) :* ((((((((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* c) :+ d) :+ h)) :+ (con (-[1+ 1 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h))) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* a) :+ d) :+ h))) :+ d) :+ (d :+ (con (-[1+ 0 ]) :* g))) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ (d :+ (con (-[1+ 0 ]) :* e))) :+ (con (+ 2) :* h)))) :+ (con (-[1+ 0 ]) :* (((((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* c) :+ d) :+ h)) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h))) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ (d :+ (con (-[1+ 0 ]) :* e))) :+ h))) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h)) :+ (d :+ (con (-[1+ 0 ]) :* e))) :+ h))) :+ (con (-[1+ 1 ]) :* ((((((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* c) :+ d) :+ h)) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h))) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* a) :+ d) :+ h))) :+ d) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ (con (+ 2) :* h))))) refl a b c d e f g h

normalizerRefine2 : ∀ (a b c d e f g h : ℤ) → ((((-[1+ 0 ]) * (((((+ 2) * a) + b) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * h))) + (((((((a + ((+ 2) * b)) + c) + d) + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h))) + ((((a + b) + c) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * f))) ≡ (((((((((+ 2) * ((((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h)) + (d + ((-[1+ 0 ]) * f))) + h)) + ((+ 2) * ((((((((-[1+ 0 ]) * ((((-[1+ 0 ]) * c) + d) + h)) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h))) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * a) + d) + h))) + d) + (d + ((-[1+ 0 ]) * f))) + (d + ((-[1+ 0 ]) * e))) + ((+ 2) * h)))) + ((+ 3) * (((((((((-[1+ 1 ]) * ((((-[1+ 0 ]) * c) + d) + h)) + ((-[1+ 1 ]) * ((((-[1+ 0 ]) * b) + d) + h))) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * a) + d) + h))) + d) + (d + ((-[1+ 0 ]) * g))) + (d + ((-[1+ 0 ]) * f))) + (d + ((-[1+ 0 ]) * e))) + ((+ 3) * h)))) + ((-[1+ 0 ]) * (((((((((-[1+ 0 ]) * ((((-[1+ 0 ]) * c) + d) + h)) + ((-[1+ 1 ]) * ((((-[1+ 0 ]) * b) + d) + h))) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * a) + d) + h))) + d) + (d + ((-[1+ 0 ]) * g))) + (d + ((-[1+ 0 ]) * f))) + (d + ((-[1+ 0 ]) * e))) + ((+ 2) * h)))) + ((-[1+ 0 ]) * ((((((((-[1+ 0 ]) * ((((-[1+ 0 ]) * c) + d) + h)) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h))) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * a) + d) + h))) + (d + ((-[1+ 0 ]) * g))) + (d + ((-[1+ 0 ]) * f))) + (d + ((-[1+ 0 ]) * e))) + ((+ 2) * h)))) + ((-[1+ 0 ]) * ((((((-[1+ 0 ]) * ((((-[1+ 0 ]) * c) + d) + h)) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h))) + (d + ((-[1+ 0 ]) * f))) + (d + ((-[1+ 0 ]) * e))) + h))) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h)) + (d + ((-[1+ 0 ]) * e))) + h))) + ((-[1+ 2 ]) * (((((((-[1+ 0 ]) * ((((-[1+ 0 ]) * c) + d) + h)) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h))) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * a) + d) + h))) + d) + (d + ((-[1+ 0 ]) * f))) + ((+ 2) * h))))
normalizerRefine2 a b c d e f g h = solve 8 (λ a b c d e f g h → (((con (-[1+ 0 ]) :* ((((con (+ 2) :* a) :+ b) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* h))) :+ (((((((a :+ (con (+ 2) :* b)) :+ c) :+ d) :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h))) :+ ((((a :+ b) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* f))) := ((((((((con (+ 2) :* (((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h)) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ h)) :+ (con (+ 2) :* (((((((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* c) :+ d) :+ h)) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h))) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* a) :+ d) :+ h))) :+ d) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ (d :+ (con (-[1+ 0 ]) :* e))) :+ (con (+ 2) :* h)))) :+ (con (+ 3) :* ((((((((con (-[1+ 1 ]) :* (((con (-[1+ 0 ]) :* c) :+ d) :+ h)) :+ (con (-[1+ 1 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h))) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* a) :+ d) :+ h))) :+ d) :+ (d :+ (con (-[1+ 0 ]) :* g))) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ (d :+ (con (-[1+ 0 ]) :* e))) :+ (con (+ 3) :* h)))) :+ (con (-[1+ 0 ]) :* ((((((((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* c) :+ d) :+ h)) :+ (con (-[1+ 1 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h))) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* a) :+ d) :+ h))) :+ d) :+ (d :+ (con (-[1+ 0 ]) :* g))) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ (d :+ (con (-[1+ 0 ]) :* e))) :+ (con (+ 2) :* h)))) :+ (con (-[1+ 0 ]) :* (((((((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* c) :+ d) :+ h)) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h))) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* a) :+ d) :+ h))) :+ (d :+ (con (-[1+ 0 ]) :* g))) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ (d :+ (con (-[1+ 0 ]) :* e))) :+ (con (+ 2) :* h)))) :+ (con (-[1+ 0 ]) :* (((((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* c) :+ d) :+ h)) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h))) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ (d :+ (con (-[1+ 0 ]) :* e))) :+ h))) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h)) :+ (d :+ (con (-[1+ 0 ]) :* e))) :+ h))) :+ (con (-[1+ 2 ]) :* ((((((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* c) :+ d) :+ h)) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h))) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* a) :+ d) :+ h))) :+ d) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ (con (+ 2) :* h))))) refl a b c d e f g h

normalizerRefine3 : ∀ (a b c d e f g h : ℤ) → (((((((a + ((+ 2) * b)) + c) + d) + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h)) ≡ (((((((((((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h)) + (d + ((-[1+ 0 ]) * f))) + h) + ((+ 2) * ((((((((-[1+ 0 ]) * ((((-[1+ 0 ]) * c) + d) + h)) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h))) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * a) + d) + h))) + d) + (d + ((-[1+ 0 ]) * f))) + (d + ((-[1+ 0 ]) * e))) + ((+ 2) * h)))) + (((((((((-[1+ 1 ]) * ((((-[1+ 0 ]) * c) + d) + h)) + ((-[1+ 1 ]) * ((((-[1+ 0 ]) * b) + d) + h))) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * a) + d) + h))) + d) + (d + ((-[1+ 0 ]) * g))) + (d + ((-[1+ 0 ]) * f))) + (d + ((-[1+ 0 ]) * e))) + ((+ 3) * h))) + (((((((((-[1+ 0 ]) * ((((-[1+ 0 ]) * c) + d) + h)) + ((-[1+ 1 ]) * ((((-[1+ 0 ]) * b) + d) + h))) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * a) + d) + h))) + d) + (d + ((-[1+ 0 ]) * g))) + (d + ((-[1+ 0 ]) * f))) + (d + ((-[1+ 0 ]) * e))) + ((+ 2) * h))) + ((-[1+ 0 ]) * ((((((((-[1+ 0 ]) * ((((-[1+ 0 ]) * c) + d) + h)) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h))) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * a) + d) + h))) + (d + ((-[1+ 0 ]) * g))) + (d + ((-[1+ 0 ]) * f))) + (d + ((-[1+ 0 ]) * e))) + ((+ 2) * h)))) + ((-[1+ 0 ]) * ((((((-[1+ 0 ]) * ((((-[1+ 0 ]) * c) + d) + h)) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h))) + (d + ((-[1+ 0 ]) * f))) + (d + ((-[1+ 0 ]) * e))) + h))) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h)) + (d + ((-[1+ 0 ]) * e))) + h))) + ((-[1+ 1 ]) * (((((((-[1+ 0 ]) * ((((-[1+ 0 ]) * c) + d) + h)) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h))) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * a) + d) + h))) + d) + (d + ((-[1+ 0 ]) * f))) + ((+ 2) * h))))
normalizerRefine3 a b c d e f g h = solve 8 (λ a b c d e f g h → (((((((a :+ (con (+ 2) :* b)) :+ c) :+ d) :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h)) := ((((((((((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h)) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ h) :+ (con (+ 2) :* (((((((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* c) :+ d) :+ h)) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h))) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* a) :+ d) :+ h))) :+ d) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ (d :+ (con (-[1+ 0 ]) :* e))) :+ (con (+ 2) :* h)))) :+ ((((((((con (-[1+ 1 ]) :* (((con (-[1+ 0 ]) :* c) :+ d) :+ h)) :+ (con (-[1+ 1 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h))) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* a) :+ d) :+ h))) :+ d) :+ (d :+ (con (-[1+ 0 ]) :* g))) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ (d :+ (con (-[1+ 0 ]) :* e))) :+ (con (+ 3) :* h))) :+ ((((((((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* c) :+ d) :+ h)) :+ (con (-[1+ 1 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h))) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* a) :+ d) :+ h))) :+ d) :+ (d :+ (con (-[1+ 0 ]) :* g))) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ (d :+ (con (-[1+ 0 ]) :* e))) :+ (con (+ 2) :* h))) :+ (con (-[1+ 0 ]) :* (((((((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* c) :+ d) :+ h)) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h))) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* a) :+ d) :+ h))) :+ (d :+ (con (-[1+ 0 ]) :* g))) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ (d :+ (con (-[1+ 0 ]) :* e))) :+ (con (+ 2) :* h)))) :+ (con (-[1+ 0 ]) :* (((((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* c) :+ d) :+ h)) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h))) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ (d :+ (con (-[1+ 0 ]) :* e))) :+ h))) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h)) :+ (d :+ (con (-[1+ 0 ]) :* e))) :+ h))) :+ (con (-[1+ 1 ]) :* ((((((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* c) :+ d) :+ h)) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h))) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* a) :+ d) :+ h))) :+ d) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ (con (+ 2) :* h))))) refl a b c d e f g h

normalizerRefine4 : ∀ (a b c d e f g h : ℤ) → ((((((((a + ((+ 2) * b)) + c) + d) + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h)) + ((-[1+ 0 ]) * ((b + g) + ((-[1+ 0 ]) * h)))) ≡ ((((((((((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h)) + (d + ((-[1+ 0 ]) * f))) + h) + ((((((((-[1+ 0 ]) * ((((-[1+ 0 ]) * c) + d) + h)) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h))) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * a) + d) + h))) + d) + (d + ((-[1+ 0 ]) * f))) + (d + ((-[1+ 0 ]) * e))) + ((+ 2) * h))) + (((((((((-[1+ 1 ]) * ((((-[1+ 0 ]) * c) + d) + h)) + ((-[1+ 1 ]) * ((((-[1+ 0 ]) * b) + d) + h))) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * a) + d) + h))) + d) + (d + ((-[1+ 0 ]) * g))) + (d + ((-[1+ 0 ]) * f))) + (d + ((-[1+ 0 ]) * e))) + ((+ 3) * h))) + ((((((((-[1+ 0 ]) * ((((-[1+ 0 ]) * c) + d) + h)) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h))) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * a) + d) + h))) + (d + ((-[1+ 0 ]) * g))) + (d + ((-[1+ 0 ]) * f))) + (d + ((-[1+ 0 ]) * e))) + ((+ 2) * h))) + ((-[1+ 0 ]) * ((((((-[1+ 0 ]) * ((((-[1+ 0 ]) * c) + d) + h)) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h))) + (d + ((-[1+ 0 ]) * f))) + (d + ((-[1+ 0 ]) * e))) + h))) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h)) + (d + ((-[1+ 0 ]) * e))) + h))) + ((-[1+ 1 ]) * (((((((-[1+ 0 ]) * ((((-[1+ 0 ]) * c) + d) + h)) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h))) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * a) + d) + h))) + d) + (d + ((-[1+ 0 ]) * f))) + ((+ 2) * h))))
normalizerRefine4 a b c d e f g h = solve 8 (λ a b c d e f g h → ((((((((a :+ (con (+ 2) :* b)) :+ c) :+ d) :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h)) :+ (con (-[1+ 0 ]) :* ((b :+ g) :+ (con (-[1+ 0 ]) :* h)))) := (((((((((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h)) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ h) :+ (((((((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* c) :+ d) :+ h)) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h))) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* a) :+ d) :+ h))) :+ d) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ (d :+ (con (-[1+ 0 ]) :* e))) :+ (con (+ 2) :* h))) :+ ((((((((con (-[1+ 1 ]) :* (((con (-[1+ 0 ]) :* c) :+ d) :+ h)) :+ (con (-[1+ 1 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h))) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* a) :+ d) :+ h))) :+ d) :+ (d :+ (con (-[1+ 0 ]) :* g))) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ (d :+ (con (-[1+ 0 ]) :* e))) :+ (con (+ 3) :* h))) :+ (((((((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* c) :+ d) :+ h)) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h))) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* a) :+ d) :+ h))) :+ (d :+ (con (-[1+ 0 ]) :* g))) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ (d :+ (con (-[1+ 0 ]) :* e))) :+ (con (+ 2) :* h))) :+ (con (-[1+ 0 ]) :* (((((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* c) :+ d) :+ h)) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h))) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ (d :+ (con (-[1+ 0 ]) :* e))) :+ h))) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h)) :+ (d :+ (con (-[1+ 0 ]) :* e))) :+ h))) :+ (con (-[1+ 1 ]) :* ((((((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* c) :+ d) :+ h)) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h))) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* a) :+ d) :+ h))) :+ d) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ (con (+ 2) :* h))))) refl a b c d e f g h

normalizerRefine5 : ∀ (a b c d e f g h : ℤ) → ((((((((a + ((+ 2) * b)) + c) + d) + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h)) + ((-[1+ 0 ]) * ((((a + b) + f) + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h)))) ≡ ((((((((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h)) + (d + ((-[1+ 0 ]) * f))) + h) + ((((((((-[1+ 0 ]) * ((((-[1+ 0 ]) * c) + d) + h)) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h))) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * a) + d) + h))) + d) + (d + ((-[1+ 0 ]) * f))) + (d + ((-[1+ 0 ]) * e))) + ((+ 2) * h))) + ((((((-[1+ 0 ]) * ((((-[1+ 0 ]) * c) + d) + h)) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h))) + (d + ((-[1+ 0 ]) * f))) + (d + ((-[1+ 0 ]) * e))) + h)) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h)) + (d + ((-[1+ 0 ]) * e))) + h))) + ((-[1+ 0 ]) * (((((((-[1+ 0 ]) * ((((-[1+ 0 ]) * c) + d) + h)) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h))) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * a) + d) + h))) + d) + (d + ((-[1+ 0 ]) * f))) + ((+ 2) * h))))
normalizerRefine5 a b c d e f g h = solve 8 (λ a b c d e f g h → ((((((((a :+ (con (+ 2) :* b)) :+ c) :+ d) :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h)) :+ (con (-[1+ 0 ]) :* ((((a :+ b) :+ f) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h)))) := (((((((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h)) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ h) :+ (((((((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* c) :+ d) :+ h)) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h))) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* a) :+ d) :+ h))) :+ d) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ (d :+ (con (-[1+ 0 ]) :* e))) :+ (con (+ 2) :* h))) :+ (((((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* c) :+ d) :+ h)) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h))) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ (d :+ (con (-[1+ 0 ]) :* e))) :+ h)) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h)) :+ (d :+ (con (-[1+ 0 ]) :* e))) :+ h))) :+ (con (-[1+ 0 ]) :* ((((((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* c) :+ d) :+ h)) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h))) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* a) :+ d) :+ h))) :+ d) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ (con (+ 2) :* h))))) refl a b c d e f g h

normalizerRefine6 : ∀ (a b c d e f g h : ℤ) → ((((((((a + ((+ 2) * b)) + c) + d) + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h)) + ((-[1+ 0 ]) * ((((((a + b) + c) + e) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h)))) ≡ ((((((((((-[1+ 0 ]) * ((((-[1+ 0 ]) * c) + d) + h)) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h))) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * a) + d) + h))) + d) + (d + ((-[1+ 0 ]) * f))) + (d + ((-[1+ 0 ]) * e))) + ((+ 2) * h)) + ((((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h)) + (d + ((-[1+ 0 ]) * e))) + h)) + ((-[1+ 0 ]) * (((((((-[1+ 0 ]) * ((((-[1+ 0 ]) * c) + d) + h)) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h))) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * a) + d) + h))) + d) + (d + ((-[1+ 0 ]) * f))) + ((+ 2) * h))))
normalizerRefine6 a b c d e f g h = solve 8 (λ a b c d e f g h → ((((((((a :+ (con (+ 2) :* b)) :+ c) :+ d) :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h)) :+ (con (-[1+ 0 ]) :* ((((((a :+ b) :+ c) :+ e) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h)))) := (((((((((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* c) :+ d) :+ h)) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h))) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* a) :+ d) :+ h))) :+ d) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ (d :+ (con (-[1+ 0 ]) :* e))) :+ (con (+ 2) :* h)) :+ (((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h)) :+ (d :+ (con (-[1+ 0 ]) :* e))) :+ h)) :+ (con (-[1+ 0 ]) :* ((((((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* c) :+ d) :+ h)) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h))) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* a) :+ d) :+ h))) :+ d) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ (con (+ 2) :* h))))) refl a b c d e f g h

normalizerRefine7 : ∀ (a b c d e f g h : ℤ) → ((((a + b) + c) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * f)) ≡ ((((((((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h)) + (d + ((-[1+ 0 ]) * f))) + h) + ((((((((-[1+ 0 ]) * ((((-[1+ 0 ]) * c) + d) + h)) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h))) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * a) + d) + h))) + d) + (d + ((-[1+ 0 ]) * f))) + (d + ((-[1+ 0 ]) * e))) + ((+ 2) * h))) + (((((((((-[1+ 1 ]) * ((((-[1+ 0 ]) * c) + d) + h)) + ((-[1+ 1 ]) * ((((-[1+ 0 ]) * b) + d) + h))) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * a) + d) + h))) + d) + (d + ((-[1+ 0 ]) * g))) + (d + ((-[1+ 0 ]) * f))) + (d + ((-[1+ 0 ]) * e))) + ((+ 3) * h))) + ((-[1+ 0 ]) * (((((((((-[1+ 0 ]) * ((((-[1+ 0 ]) * c) + d) + h)) + ((-[1+ 1 ]) * ((((-[1+ 0 ]) * b) + d) + h))) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * a) + d) + h))) + d) + (d + ((-[1+ 0 ]) * g))) + (d + ((-[1+ 0 ]) * f))) + (d + ((-[1+ 0 ]) * e))) + ((+ 2) * h)))) + ((-[1+ 0 ]) * ((((((-[1+ 0 ]) * ((((-[1+ 0 ]) * c) + d) + h)) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h))) + (d + ((-[1+ 0 ]) * f))) + (d + ((-[1+ 0 ]) * e))) + h)))
normalizerRefine7 a b c d e f g h = solve 8 (λ a b c d e f g h → ((((a :+ b) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* f)) := (((((((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h)) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ h) :+ (((((((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* c) :+ d) :+ h)) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h))) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* a) :+ d) :+ h))) :+ d) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ (d :+ (con (-[1+ 0 ]) :* e))) :+ (con (+ 2) :* h))) :+ ((((((((con (-[1+ 1 ]) :* (((con (-[1+ 0 ]) :* c) :+ d) :+ h)) :+ (con (-[1+ 1 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h))) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* a) :+ d) :+ h))) :+ d) :+ (d :+ (con (-[1+ 0 ]) :* g))) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ (d :+ (con (-[1+ 0 ]) :* e))) :+ (con (+ 3) :* h))) :+ (con (-[1+ 0 ]) :* ((((((((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* c) :+ d) :+ h)) :+ (con (-[1+ 1 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h))) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* a) :+ d) :+ h))) :+ d) :+ (d :+ (con (-[1+ 0 ]) :* g))) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ (d :+ (con (-[1+ 0 ]) :* e))) :+ (con (+ 2) :* h)))) :+ (con (-[1+ 0 ]) :* (((((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* c) :+ d) :+ h)) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h))) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ (d :+ (con (-[1+ 0 ]) :* e))) :+ h)))) refl a b c d e f g h
normalizerRefine : (x : H.Lattice) → normalizerZ (E.refineZ x) ≡ E.refineZ (twistZ (normalizerZ x))
normalizerRefine (v8 a b c d e f g h) = v8Cong
  (normalizerRefine0 a b c d e f g h)
  (normalizerRefine1 a b c d e f g h)
  (normalizerRefine2 a b c d e f g h)
  (normalizerRefine3 a b c d e f g h)
  (normalizerRefine4 a b c d e f g h)
  (normalizerRefine5 a b c d e f g h)
  (normalizerRefine6 a b c d e f g h)
  (normalizerRefine7 a b c d e f g h)
normalizerInverse0 : ∀ (a b c d e f g h : ℤ) → ((((-[1+ 0 ]) * ((((-[1+ 0 ]) * a) + d) + h)) + d) + h) ≡ a
normalizerInverse0 a b c d e f g h = solve 8 (λ a b c d e f g h → (((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* a) :+ d) :+ h)) :+ d) :+ h) := a) refl a b c d e f g h

normalizerInverse1 : ∀ (a b c d e f g h : ℤ) → ((((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h)) + d) + h) ≡ b
normalizerInverse1 a b c d e f g h = solve 8 (λ a b c d e f g h → (((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h)) :+ d) :+ h) := b) refl a b c d e f g h

normalizerInverse2 : ∀ (a b c d e f g h : ℤ) → ((((-[1+ 0 ]) * ((((-[1+ 0 ]) * c) + d) + h)) + d) + h) ≡ c
normalizerInverse2 a b c d e f g h = solve 8 (λ a b c d e f g h → (((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* c) :+ d) :+ h)) :+ d) :+ h) := c) refl a b c d e f g h

normalizerInverse3 : ∀ (a b c d e f g h : ℤ) → d ≡ d
normalizerInverse3 a b c d e f g h = solve 8 (λ a b c d e f g h → d := d) refl a b c d e f g h

normalizerInverse4 : ∀ (a b c d e f g h : ℤ) → (d + ((-[1+ 0 ]) * (d + ((-[1+ 0 ]) * e)))) ≡ e
normalizerInverse4 a b c d e f g h = solve 8 (λ a b c d e f g h → (d :+ (con (-[1+ 0 ]) :* (d :+ (con (-[1+ 0 ]) :* e)))) := e) refl a b c d e f g h

normalizerInverse5 : ∀ (a b c d e f g h : ℤ) → (d + ((-[1+ 0 ]) * (d + ((-[1+ 0 ]) * f)))) ≡ f
normalizerInverse5 a b c d e f g h = solve 8 (λ a b c d e f g h → (d :+ (con (-[1+ 0 ]) :* (d :+ (con (-[1+ 0 ]) :* f)))) := f) refl a b c d e f g h

normalizerInverse6 : ∀ (a b c d e f g h : ℤ) → (d + ((-[1+ 0 ]) * (d + ((-[1+ 0 ]) * g)))) ≡ g
normalizerInverse6 a b c d e f g h = solve 8 (λ a b c d e f g h → (d :+ (con (-[1+ 0 ]) :* (d :+ (con (-[1+ 0 ]) :* g)))) := g) refl a b c d e f g h

normalizerInverse7 : ∀ (a b c d e f g h : ℤ) → h ≡ h
normalizerInverse7 a b c d e f g h = solve 8 (λ a b c d e f g h → h := h) refl a b c d e f g h
normalizerInverse : (x : H.Lattice) → inverseNZ (normalizerZ x) ≡ x
normalizerInverse (v8 a b c d e f g h) = v8Cong
  (normalizerInverse0 a b c d e f g h)
  (normalizerInverse1 a b c d e f g h)
  (normalizerInverse2 a b c d e f g h)
  (normalizerInverse3 a b c d e f g h)
  (normalizerInverse4 a b c d e f g h)
  (normalizerInverse5 a b c d e f g h)
  (normalizerInverse6 a b c d e f g h)
  (normalizerInverse7 a b c d e f g h)
inverseAAdd0 : ∀ (a b c d e f g h i j k l m n o p : ℤ) → (a + i) ≡ (a + i)
inverseAAdd0 a b c d e f g h i j k l m n o p = solve 16 (λ a b c d e f g h i j k l m n o p → (a :+ i) := (a :+ i)) refl a b c d e f g h i j k l m n o p

inverseAAdd1 : ∀ (a b c d e f g h i j k l m n o p : ℤ) → (((((a + i) + (c + k)) + ((-[1+ 0 ]) * (e + m))) + (f + n)) + ((-[1+ 0 ]) * (h + p))) ≡ (((((a + c) + ((-[1+ 0 ]) * e)) + f) + ((-[1+ 0 ]) * h)) + ((((i + k) + ((-[1+ 0 ]) * m)) + n) + ((-[1+ 0 ]) * p)))
inverseAAdd1 a b c d e f g h i j k l m n o p = solve 16 (λ a b c d e f g h i j k l m n o p → (((((a :+ i) :+ (c :+ k)) :+ (con (-[1+ 0 ]) :* (e :+ m))) :+ (f :+ n)) :+ (con (-[1+ 0 ]) :* (h :+ p))) := (((((a :+ c) :+ (con (-[1+ 0 ]) :* e)) :+ f) :+ (con (-[1+ 0 ]) :* h)) :+ ((((i :+ k) :+ (con (-[1+ 0 ]) :* m)) :+ n) :+ (con (-[1+ 0 ]) :* p)))) refl a b c d e f g h i j k l m n o p

inverseAAdd2 : ∀ (a b c d e f g h i j k l m n o p : ℤ) → ((((a + i) + (c + k)) + ((-[1+ 1 ]) * (e + m))) + ((+ 2) * (f + n))) ≡ ((((a + c) + ((-[1+ 1 ]) * e)) + ((+ 2) * f)) + (((i + k) + ((-[1+ 1 ]) * m)) + ((+ 2) * n)))
inverseAAdd2 a b c d e f g h i j k l m n o p = solve 16 (λ a b c d e f g h i j k l m n o p → ((((a :+ i) :+ (c :+ k)) :+ (con (-[1+ 1 ]) :* (e :+ m))) :+ (con (+ 2) :* (f :+ n))) := ((((a :+ c) :+ (con (-[1+ 1 ]) :* e)) :+ (con (+ 2) :* f)) :+ (((i :+ k) :+ (con (-[1+ 1 ]) :* m)) :+ (con (+ 2) :* n)))) refl a b c d e f g h i j k l m n o p

inverseAAdd3 : ∀ (a b c d e f g h i j k l m n o p : ℤ) → (((c + k) + ((-[1+ 0 ]) * (e + m))) + (f + n)) ≡ (((c + ((-[1+ 0 ]) * e)) + f) + ((k + ((-[1+ 0 ]) * m)) + n))
inverseAAdd3 a b c d e f g h i j k l m n o p = solve 16 (λ a b c d e f g h i j k l m n o p → (((c :+ k) :+ (con (-[1+ 0 ]) :* (e :+ m))) :+ (f :+ n)) := (((c :+ (con (-[1+ 0 ]) :* e)) :+ f) :+ ((k :+ (con (-[1+ 0 ]) :* m)) :+ n))) refl a b c d e f g h i j k l m n o p

inverseAAdd4 : ∀ (a b c d e f g h i j k l m n o p : ℤ) → (((d + l) + ((-[1+ 0 ]) * (e + m))) + (f + n)) ≡ (((d + ((-[1+ 0 ]) * e)) + f) + ((l + ((-[1+ 0 ]) * m)) + n))
inverseAAdd4 a b c d e f g h i j k l m n o p = solve 16 (λ a b c d e f g h i j k l m n o p → (((d :+ l) :+ (con (-[1+ 0 ]) :* (e :+ m))) :+ (f :+ n)) := (((d :+ (con (-[1+ 0 ]) :* e)) :+ f) :+ ((l :+ (con (-[1+ 0 ]) :* m)) :+ n))) refl a b c d e f g h i j k l m n o p

inverseAAdd5 : ∀ (a b c d e f g h i j k l m n o p : ℤ) → (f + n) ≡ (f + n)
inverseAAdd5 a b c d e f g h i j k l m n o p = solve 16 (λ a b c d e f g h i j k l m n o p → (f :+ n) := (f :+ n)) refl a b c d e f g h i j k l m n o p

inverseAAdd6 : ∀ (a b c d e f g h i j k l m n o p : ℤ) → (g + o) ≡ (g + o)
inverseAAdd6 a b c d e f g h i j k l m n o p = solve 16 (λ a b c d e f g h i j k l m n o p → (g :+ o) := (g :+ o)) refl a b c d e f g h i j k l m n o p

inverseAAdd7 : ∀ (a b c d e f g h i j k l m n o p : ℤ) → (((((a + i) + ((-[1+ 0 ]) * (b + j))) + (c + k)) + ((-[1+ 0 ]) * (e + m))) + (f + n)) ≡ (((((a + ((-[1+ 0 ]) * b)) + c) + ((-[1+ 0 ]) * e)) + f) + ((((i + ((-[1+ 0 ]) * j)) + k) + ((-[1+ 0 ]) * m)) + n))
inverseAAdd7 a b c d e f g h i j k l m n o p = solve 16 (λ a b c d e f g h i j k l m n o p → (((((a :+ i) :+ (con (-[1+ 0 ]) :* (b :+ j))) :+ (c :+ k)) :+ (con (-[1+ 0 ]) :* (e :+ m))) :+ (f :+ n)) := (((((a :+ (con (-[1+ 0 ]) :* b)) :+ c) :+ (con (-[1+ 0 ]) :* e)) :+ f) :+ ((((i :+ (con (-[1+ 0 ]) :* j)) :+ k) :+ (con (-[1+ 0 ]) :* m)) :+ n))) refl a b c d e f g h i j k l m n o p
inverseAAdd : (x y : H.Lattice) → inverseAZ (H.addZ x y) ≡ H.addZ (inverseAZ x) (inverseAZ y)
inverseAAdd (v8 a b c d e f g h) (v8 i j k l m n o p) = v8Cong
  (inverseAAdd0 a b c d e f g h i j k l m n o p)
  (inverseAAdd1 a b c d e f g h i j k l m n o p)
  (inverseAAdd2 a b c d e f g h i j k l m n o p)
  (inverseAAdd3 a b c d e f g h i j k l m n o p)
  (inverseAAdd4 a b c d e f g h i j k l m n o p)
  (inverseAAdd5 a b c d e f g h i j k l m n o p)
  (inverseAAdd6 a b c d e f g h i j k l m n o p)
  (inverseAAdd7 a b c d e f g h i j k l m n o p)
inverseARefine0 : ∀ (a b c d e f g h : ℤ) → (((((+ 2) * a) + b) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * h)) ≡ (((((+ 2) * a) + ((((a + c) + ((-[1+ 0 ]) * e)) + f) + ((-[1+ 0 ]) * h))) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * ((((a + ((-[1+ 0 ]) * b)) + c) + ((-[1+ 0 ]) * e)) + f)))
inverseARefine0 a b c d e f g h = solve 8 (λ a b c d e f g h → ((((con (+ 2) :* a) :+ b) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* h)) := ((((con (+ 2) :* a) :+ ((((a :+ c) :+ (con (-[1+ 0 ]) :* e)) :+ f) :+ (con (-[1+ 0 ]) :* h))) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* ((((a :+ (con (-[1+ 0 ]) :* b)) :+ c) :+ (con (-[1+ 0 ]) :* e)) :+ f)))) refl a b c d e f g h

inverseARefine1 : ∀ (a b c d e f g h : ℤ) → (((((((((+ 2) * a) + b) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * h)) + (((((((((+ 2) * a) + ((+ 2) * b)) + ((+ 3) * c)) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 2 ]) * h))) + ((-[1+ 0 ]) * ((((((a + b) + c) + e) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h)))) + ((((a + b) + f) + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h))) + ((-[1+ 0 ]) * ((((a + b) + c) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * f)))) ≡ ((((((a + ((+ 3) * ((((a + c) + ((-[1+ 0 ]) * e)) + f) + ((-[1+ 0 ]) * h)))) + (((a + c) + ((-[1+ 1 ]) * e)) + ((+ 2) * f))) + ((-[1+ 0 ]) * ((c + ((-[1+ 0 ]) * e)) + f))) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * ((((a + ((-[1+ 0 ]) * b)) + c) + ((-[1+ 0 ]) * e)) + f)))
inverseARefine1 a b c d e f g h = solve 8 (λ a b c d e f g h → ((((((((con (+ 2) :* a) :+ b) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* h)) :+ ((((((((con (+ 2) :* a) :+ (con (+ 2) :* b)) :+ (con (+ 3) :* c)) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 2 ]) :* h))) :+ (con (-[1+ 0 ]) :* ((((((a :+ b) :+ c) :+ e) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h)))) :+ ((((a :+ b) :+ f) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h))) :+ (con (-[1+ 0 ]) :* ((((a :+ b) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* f)))) := ((((((a :+ (con (+ 3) :* ((((a :+ c) :+ (con (-[1+ 0 ]) :* e)) :+ f) :+ (con (-[1+ 0 ]) :* h)))) :+ (((a :+ c) :+ (con (-[1+ 1 ]) :* e)) :+ (con (+ 2) :* f))) :+ (con (-[1+ 0 ]) :* ((c :+ (con (-[1+ 0 ]) :* e)) :+ f))) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* ((((a :+ (con (-[1+ 0 ]) :* b)) :+ c) :+ (con (-[1+ 0 ]) :* e)) :+ f)))) refl a b c d e f g h

inverseARefine2 : ∀ (a b c d e f g h : ℤ) → ((((((((+ 2) * a) + b) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * h)) + (((((((((+ 2) * a) + ((+ 2) * b)) + ((+ 3) * c)) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 2 ]) * h))) + ((-[1+ 1 ]) * ((((((a + b) + c) + e) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h)))) + ((+ 2) * ((((a + b) + f) + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h)))) ≡ (((((((((+ 2) * a) + ((+ 2) * ((((a + c) + ((-[1+ 0 ]) * e)) + f) + ((-[1+ 0 ]) * h)))) + ((+ 3) * (((a + c) + ((-[1+ 1 ]) * e)) + ((+ 2) * f)))) + ((-[1+ 0 ]) * ((c + ((-[1+ 0 ]) * e)) + f))) + ((-[1+ 0 ]) * ((d + ((-[1+ 0 ]) * e)) + f))) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 2 ]) * ((((a + ((-[1+ 0 ]) * b)) + c) + ((-[1+ 0 ]) * e)) + f)))
inverseARefine2 a b c d e f g h = solve 8 (λ a b c d e f g h → (((((((con (+ 2) :* a) :+ b) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* h)) :+ ((((((((con (+ 2) :* a) :+ (con (+ 2) :* b)) :+ (con (+ 3) :* c)) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 2 ]) :* h))) :+ (con (-[1+ 1 ]) :* ((((((a :+ b) :+ c) :+ e) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h)))) :+ (con (+ 2) :* ((((a :+ b) :+ f) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h)))) := ((((((((con (+ 2) :* a) :+ (con (+ 2) :* ((((a :+ c) :+ (con (-[1+ 0 ]) :* e)) :+ f) :+ (con (-[1+ 0 ]) :* h)))) :+ (con (+ 3) :* (((a :+ c) :+ (con (-[1+ 1 ]) :* e)) :+ (con (+ 2) :* f)))) :+ (con (-[1+ 0 ]) :* ((c :+ (con (-[1+ 0 ]) :* e)) :+ f))) :+ (con (-[1+ 0 ]) :* ((d :+ (con (-[1+ 0 ]) :* e)) :+ f))) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 2 ]) :* ((((a :+ (con (-[1+ 0 ]) :* b)) :+ c) :+ (con (-[1+ 0 ]) :* e)) :+ f)))) refl a b c d e f g h

inverseARefine3 : ∀ (a b c d e f g h : ℤ) → (((((((((((+ 2) * a) + ((+ 2) * b)) + ((+ 3) * c)) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 2 ]) * h)) + ((-[1+ 0 ]) * ((((((a + b) + c) + e) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h)))) + ((((a + b) + f) + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h))) ≡ (((((((a + ((+ 2) * ((((a + c) + ((-[1+ 0 ]) * e)) + f) + ((-[1+ 0 ]) * h)))) + (((a + c) + ((-[1+ 1 ]) * e)) + ((+ 2) * f))) + ((c + ((-[1+ 0 ]) * e)) + f)) + ((-[1+ 0 ]) * ((d + ((-[1+ 0 ]) * e)) + f))) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * ((((a + ((-[1+ 0 ]) * b)) + c) + ((-[1+ 0 ]) * e)) + f)))
inverseARefine3 a b c d e f g h = solve 8 (λ a b c d e f g h → ((((((((((con (+ 2) :* a) :+ (con (+ 2) :* b)) :+ (con (+ 3) :* c)) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 2 ]) :* h)) :+ (con (-[1+ 0 ]) :* ((((((a :+ b) :+ c) :+ e) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h)))) :+ ((((a :+ b) :+ f) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h))) := (((((((a :+ (con (+ 2) :* ((((a :+ c) :+ (con (-[1+ 0 ]) :* e)) :+ f) :+ (con (-[1+ 0 ]) :* h)))) :+ (((a :+ c) :+ (con (-[1+ 1 ]) :* e)) :+ (con (+ 2) :* f))) :+ ((c :+ (con (-[1+ 0 ]) :* e)) :+ f)) :+ (con (-[1+ 0 ]) :* ((d :+ (con (-[1+ 0 ]) :* e)) :+ f))) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* ((((a :+ (con (-[1+ 0 ]) :* b)) :+ c) :+ (con (-[1+ 0 ]) :* e)) :+ f)))) refl a b c d e f g h

inverseARefine4 : ∀ (a b c d e f g h : ℤ) → (((((((((a + ((+ 2) * b)) + c) + d) + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h)) + ((-[1+ 0 ]) * ((((((a + b) + c) + e) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h)))) + ((((a + b) + f) + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h))) ≡ ((((((a + ((((a + c) + ((-[1+ 0 ]) * e)) + f) + ((-[1+ 0 ]) * h))) + (((a + c) + ((-[1+ 1 ]) * e)) + ((+ 2) * f))) + ((d + ((-[1+ 0 ]) * e)) + f)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * ((((a + ((-[1+ 0 ]) * b)) + c) + ((-[1+ 0 ]) * e)) + f)))
inverseARefine4 a b c d e f g h = solve 8 (λ a b c d e f g h → (((((((((a :+ (con (+ 2) :* b)) :+ c) :+ d) :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h)) :+ (con (-[1+ 0 ]) :* ((((((a :+ b) :+ c) :+ e) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h)))) :+ ((((a :+ b) :+ f) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h))) := ((((((a :+ ((((a :+ c) :+ (con (-[1+ 0 ]) :* e)) :+ f) :+ (con (-[1+ 0 ]) :* h))) :+ (((a :+ c) :+ (con (-[1+ 1 ]) :* e)) :+ (con (+ 2) :* f))) :+ ((d :+ (con (-[1+ 0 ]) :* e)) :+ f)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* ((((a :+ (con (-[1+ 0 ]) :* b)) :+ c) :+ (con (-[1+ 0 ]) :* e)) :+ f)))) refl a b c d e f g h

inverseARefine5 : ∀ (a b c d e f g h : ℤ) → ((((a + b) + f) + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h)) ≡ ((((a + ((((a + c) + ((-[1+ 0 ]) * e)) + f) + ((-[1+ 0 ]) * h))) + f) + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * ((((a + ((-[1+ 0 ]) * b)) + c) + ((-[1+ 0 ]) * e)) + f)))
inverseARefine5 a b c d e f g h = solve 8 (λ a b c d e f g h → ((((a :+ b) :+ f) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h)) := ((((a :+ ((((a :+ c) :+ (con (-[1+ 0 ]) :* e)) :+ f) :+ (con (-[1+ 0 ]) :* h))) :+ f) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* ((((a :+ (con (-[1+ 0 ]) :* b)) :+ c) :+ (con (-[1+ 0 ]) :* e)) :+ f)))) refl a b c d e f g h

inverseARefine6 : ∀ (a b c d e f g h : ℤ) → ((b + g) + ((-[1+ 0 ]) * h)) ≡ ((((((a + c) + ((-[1+ 0 ]) * e)) + f) + ((-[1+ 0 ]) * h)) + g) + ((-[1+ 0 ]) * ((((a + ((-[1+ 0 ]) * b)) + c) + ((-[1+ 0 ]) * e)) + f)))
inverseARefine6 a b c d e f g h = solve 8 (λ a b c d e f g h → ((b :+ g) :+ (con (-[1+ 0 ]) :* h)) := ((((((a :+ c) :+ (con (-[1+ 0 ]) :* e)) :+ f) :+ (con (-[1+ 0 ]) :* h)) :+ g) :+ (con (-[1+ 0 ]) :* ((((a :+ (con (-[1+ 0 ]) :* b)) :+ c) :+ (con (-[1+ 0 ]) :* e)) :+ f)))) refl a b c d e f g h

inverseARefine7 : ∀ (a b c d e f g h : ℤ) → (((((((((+ 2) * a) + b) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * h)) + ((-[1+ 0 ]) * ((((((a + ((+ 3) * b)) + c) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h)))) + (((((((((+ 2) * a) + ((+ 2) * b)) + ((+ 3) * c)) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 2 ]) * h))) + ((-[1+ 0 ]) * ((((((a + b) + c) + e) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h)))) + ((((a + b) + f) + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h))) ≡ ((((a + ((((a + c) + ((-[1+ 0 ]) * e)) + f) + ((-[1+ 0 ]) * h))) + (((a + c) + ((-[1+ 1 ]) * e)) + ((+ 2) * f))) + ((-[1+ 0 ]) * ((c + ((-[1+ 0 ]) * e)) + f))) + ((-[1+ 0 ]) * f))
inverseARefine7 a b c d e f g h = solve 8 (λ a b c d e f g h → ((((((((con (+ 2) :* a) :+ b) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* h)) :+ (con (-[1+ 0 ]) :* ((((((a :+ (con (+ 3) :* b)) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h)))) :+ ((((((((con (+ 2) :* a) :+ (con (+ 2) :* b)) :+ (con (+ 3) :* c)) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 2 ]) :* h))) :+ (con (-[1+ 0 ]) :* ((((((a :+ b) :+ c) :+ e) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h)))) :+ ((((a :+ b) :+ f) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h))) := ((((a :+ ((((a :+ c) :+ (con (-[1+ 0 ]) :* e)) :+ f) :+ (con (-[1+ 0 ]) :* h))) :+ (((a :+ c) :+ (con (-[1+ 1 ]) :* e)) :+ (con (+ 2) :* f))) :+ (con (-[1+ 0 ]) :* ((c :+ (con (-[1+ 0 ]) :* e)) :+ f))) :+ (con (-[1+ 0 ]) :* f))) refl a b c d e f g h
inverseARefine : (x : H.Lattice) → inverseAZ (E.refineZ x) ≡ E.refineZ (inverseAZ x)
inverseARefine (v8 a b c d e f g h) = v8Cong
  (inverseARefine0 a b c d e f g h)
  (inverseARefine1 a b c d e f g h)
  (inverseARefine2 a b c d e f g h)
  (inverseARefine3 a b c d e f g h)
  (inverseARefine4 a b c d e f g h)
  (inverseARefine5 a b c d e f g h)
  (inverseARefine6 a b c d e f g h)
  (inverseARefine7 a b c d e f g h)
inverseAInverse0 : ∀ (a b c d e f g h : ℤ) → a ≡ a
inverseAInverse0 a b c d e f g h = solve 8 (λ a b c d e f g h → a := a) refl a b c d e f g h

inverseAInverse1 : ∀ (a b c d e f g h : ℤ) → ((a + ((c + ((-[1+ 0 ]) * e)) + f)) + ((-[1+ 0 ]) * ((((a + ((-[1+ 0 ]) * b)) + c) + ((-[1+ 0 ]) * e)) + f))) ≡ b
inverseAInverse1 a b c d e f g h = solve 8 (λ a b c d e f g h → ((a :+ ((c :+ (con (-[1+ 0 ]) :* e)) :+ f)) :+ (con (-[1+ 0 ]) :* ((((a :+ (con (-[1+ 0 ]) :* b)) :+ c) :+ (con (-[1+ 0 ]) :* e)) :+ f))) := b) refl a b c d e f g h

inverseAInverse2 : ∀ (a b c d e f g h : ℤ) → ((a + ((-[1+ 0 ]) * (((a + c) + ((-[1+ 1 ]) * e)) + ((+ 2) * f)))) + ((+ 2) * ((c + ((-[1+ 0 ]) * e)) + f))) ≡ c
inverseAInverse2 a b c d e f g h = solve 8 (λ a b c d e f g h → ((a :+ (con (-[1+ 0 ]) :* (((a :+ c) :+ (con (-[1+ 1 ]) :* e)) :+ (con (+ 2) :* f)))) :+ (con (+ 2) :* ((c :+ (con (-[1+ 0 ]) :* e)) :+ f))) := c) refl a b c d e f g h

inverseAInverse3 : ∀ (a b c d e f g h : ℤ) → (((a + ((-[1+ 0 ]) * (((a + c) + ((-[1+ 1 ]) * e)) + ((+ 2) * f)))) + ((c + ((-[1+ 0 ]) * e)) + f)) + ((d + ((-[1+ 0 ]) * e)) + f)) ≡ d
inverseAInverse3 a b c d e f g h = solve 8 (λ a b c d e f g h → (((a :+ (con (-[1+ 0 ]) :* (((a :+ c) :+ (con (-[1+ 1 ]) :* e)) :+ (con (+ 2) :* f)))) :+ ((c :+ (con (-[1+ 0 ]) :* e)) :+ f)) :+ ((d :+ (con (-[1+ 0 ]) :* e)) :+ f)) := d) refl a b c d e f g h

inverseAInverse4 : ∀ (a b c d e f g h : ℤ) → (((a + ((-[1+ 0 ]) * (((a + c) + ((-[1+ 1 ]) * e)) + ((+ 2) * f)))) + ((c + ((-[1+ 0 ]) * e)) + f)) + f) ≡ e
inverseAInverse4 a b c d e f g h = solve 8 (λ a b c d e f g h → (((a :+ (con (-[1+ 0 ]) :* (((a :+ c) :+ (con (-[1+ 1 ]) :* e)) :+ (con (+ 2) :* f)))) :+ ((c :+ (con (-[1+ 0 ]) :* e)) :+ f)) :+ f) := e) refl a b c d e f g h

inverseAInverse5 : ∀ (a b c d e f g h : ℤ) → f ≡ f
inverseAInverse5 a b c d e f g h = solve 8 (λ a b c d e f g h → f := f) refl a b c d e f g h

inverseAInverse6 : ∀ (a b c d e f g h : ℤ) → g ≡ g
inverseAInverse6 a b c d e f g h = solve 8 (λ a b c d e f g h → g := g) refl a b c d e f g h

inverseAInverse7 : ∀ (a b c d e f g h : ℤ) → ((a + ((-[1+ 0 ]) * ((((a + c) + ((-[1+ 0 ]) * e)) + f) + ((-[1+ 0 ]) * h)))) + ((c + ((-[1+ 0 ]) * e)) + f)) ≡ h
inverseAInverse7 a b c d e f g h = solve 8 (λ a b c d e f g h → ((a :+ (con (-[1+ 0 ]) :* ((((a :+ c) :+ (con (-[1+ 0 ]) :* e)) :+ f) :+ (con (-[1+ 0 ]) :* h)))) :+ ((c :+ (con (-[1+ 0 ]) :* e)) :+ f)) := h) refl a b c d e f g h
inverseAInverse : (x : H.Lattice) → centralAZ (inverseAZ x) ≡ x
inverseAInverse (v8 a b c d e f g h) = v8Cong
  (inverseAInverse0 a b c d e f g h)
  (inverseAInverse1 a b c d e f g h)
  (inverseAInverse2 a b c d e f g h)
  (inverseAInverse3 a b c d e f g h)
  (inverseAInverse4 a b c d e f g h)
  (inverseAInverse5 a b c d e f g h)
  (inverseAInverse6 a b c d e f g h)
  (inverseAInverse7 a b c d e f g h)
inverseBAdd0 : ∀ (a b c d e f g h i j k l m n o p : ℤ) → (((c + k) + ((-[1+ 0 ]) * (g + o))) + ((-[1+ 0 ]) * (h + p))) ≡ (((c + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h)) + ((k + ((-[1+ 0 ]) * o)) + ((-[1+ 0 ]) * p)))
inverseBAdd0 a b c d e f g h i j k l m n o p = solve 16 (λ a b c d e f g h i j k l m n o p → (((c :+ k) :+ (con (-[1+ 0 ]) :* (g :+ o))) :+ (con (-[1+ 0 ]) :* (h :+ p))) := (((c :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h)) :+ ((k :+ (con (-[1+ 0 ]) :* o)) :+ (con (-[1+ 0 ]) :* p)))) refl a b c d e f g h i j k l m n o p

inverseBAdd1 : ∀ (a b c d e f g h i j k l m n o p : ℤ) → ((((a + i) + (c + k)) + ((-[1+ 0 ]) * (g + o))) + ((-[1+ 0 ]) * (h + p))) ≡ ((((a + c) + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h)) + (((i + k) + ((-[1+ 0 ]) * o)) + ((-[1+ 0 ]) * p)))
inverseBAdd1 a b c d e f g h i j k l m n o p = solve 16 (λ a b c d e f g h i j k l m n o p → ((((a :+ i) :+ (c :+ k)) :+ (con (-[1+ 0 ]) :* (g :+ o))) :+ (con (-[1+ 0 ]) :* (h :+ p))) := ((((a :+ c) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h)) :+ (((i :+ k) :+ (con (-[1+ 0 ]) :* o)) :+ (con (-[1+ 0 ]) :* p)))) refl a b c d e f g h i j k l m n o p

inverseBAdd2 : ∀ (a b c d e f g h i j k l m n o p : ℤ) → ((((b + j) + (c + k)) + ((-[1+ 0 ]) * (g + o))) + ((-[1+ 0 ]) * (h + p))) ≡ ((((b + c) + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h)) + (((j + k) + ((-[1+ 0 ]) * o)) + ((-[1+ 0 ]) * p)))
inverseBAdd2 a b c d e f g h i j k l m n o p = solve 16 (λ a b c d e f g h i j k l m n o p → ((((b :+ j) :+ (c :+ k)) :+ (con (-[1+ 0 ]) :* (g :+ o))) :+ (con (-[1+ 0 ]) :* (h :+ p))) := ((((b :+ c) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h)) :+ (((j :+ k) :+ (con (-[1+ 0 ]) :* o)) :+ (con (-[1+ 0 ]) :* p)))) refl a b c d e f g h i j k l m n o p

inverseBAdd3 : ∀ (a b c d e f g h i j k l m n o p : ℤ) → ((c + k) + ((-[1+ 0 ]) * (g + o))) ≡ ((c + ((-[1+ 0 ]) * g)) + (k + ((-[1+ 0 ]) * o)))
inverseBAdd3 a b c d e f g h i j k l m n o p = solve 16 (λ a b c d e f g h i j k l m n o p → ((c :+ k) :+ (con (-[1+ 0 ]) :* (g :+ o))) := ((c :+ (con (-[1+ 0 ]) :* g)) :+ (k :+ (con (-[1+ 0 ]) :* o)))) refl a b c d e f g h i j k l m n o p

inverseBAdd4 : ∀ (a b c d e f g h i j k l m n o p : ℤ) → ((d + l) + ((-[1+ 0 ]) * (g + o))) ≡ ((d + ((-[1+ 0 ]) * g)) + (l + ((-[1+ 0 ]) * o)))
inverseBAdd4 a b c d e f g h i j k l m n o p = solve 16 (λ a b c d e f g h i j k l m n o p → ((d :+ l) :+ (con (-[1+ 0 ]) :* (g :+ o))) := ((d :+ (con (-[1+ 0 ]) :* g)) :+ (l :+ (con (-[1+ 0 ]) :* o)))) refl a b c d e f g h i j k l m n o p

inverseBAdd5 : ∀ (a b c d e f g h i j k l m n o p : ℤ) → ((e + m) + ((-[1+ 0 ]) * (g + o))) ≡ ((e + ((-[1+ 0 ]) * g)) + (m + ((-[1+ 0 ]) * o)))
inverseBAdd5 a b c d e f g h i j k l m n o p = solve 16 (λ a b c d e f g h i j k l m n o p → ((e :+ m) :+ (con (-[1+ 0 ]) :* (g :+ o))) := ((e :+ (con (-[1+ 0 ]) :* g)) :+ (m :+ (con (-[1+ 0 ]) :* o)))) refl a b c d e f g h i j k l m n o p

inverseBAdd6 : ∀ (a b c d e f g h i j k l m n o p : ℤ) → ((f + n) + ((-[1+ 0 ]) * (g + o))) ≡ ((f + ((-[1+ 0 ]) * g)) + (n + ((-[1+ 0 ]) * o)))
inverseBAdd6 a b c d e f g h i j k l m n o p = solve 16 (λ a b c d e f g h i j k l m n o p → ((f :+ n) :+ (con (-[1+ 0 ]) :* (g :+ o))) := ((f :+ (con (-[1+ 0 ]) :* g)) :+ (n :+ (con (-[1+ 0 ]) :* o)))) refl a b c d e f g h i j k l m n o p

inverseBAdd7 : ∀ (a b c d e f g h i j k l m n o p : ℤ) → ((c + k) + ((-[1+ 0 ]) * (h + p))) ≡ ((c + ((-[1+ 0 ]) * h)) + (k + ((-[1+ 0 ]) * p)))
inverseBAdd7 a b c d e f g h i j k l m n o p = solve 16 (λ a b c d e f g h i j k l m n o p → ((c :+ k) :+ (con (-[1+ 0 ]) :* (h :+ p))) := ((c :+ (con (-[1+ 0 ]) :* h)) :+ (k :+ (con (-[1+ 0 ]) :* p)))) refl a b c d e f g h i j k l m n o p
inverseBAdd : (x y : H.Lattice) → inverseBZ (H.addZ x y) ≡ H.addZ (inverseBZ x) (inverseBZ y)
inverseBAdd (v8 a b c d e f g h) (v8 i j k l m n o p) = v8Cong
  (inverseBAdd0 a b c d e f g h i j k l m n o p)
  (inverseBAdd1 a b c d e f g h i j k l m n o p)
  (inverseBAdd2 a b c d e f g h i j k l m n o p)
  (inverseBAdd3 a b c d e f g h i j k l m n o p)
  (inverseBAdd4 a b c d e f g h i j k l m n o p)
  (inverseBAdd5 a b c d e f g h i j k l m n o p)
  (inverseBAdd6 a b c d e f g h i j k l m n o p)
  (inverseBAdd7 a b c d e f g h i j k l m n o p)
inverseBRefine0 : ∀ (a b c d e f g h : ℤ) → (((((((((((+ 2) * a) + ((+ 2) * b)) + ((+ 3) * c)) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 2 ]) * h)) + ((-[1+ 0 ]) * ((b + g) + ((-[1+ 0 ]) * h)))) + ((-[1+ 0 ]) * ((((a + b) + c) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * f)))) ≡ (((((+ 2) * ((c + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h))) + (((a + c) + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h))) + ((-[1+ 0 ]) * (e + ((-[1+ 0 ]) * g)))) + ((-[1+ 0 ]) * (c + ((-[1+ 0 ]) * h))))
inverseBRefine0 a b c d e f g h = solve 8 (λ a b c d e f g h → ((((((((((con (+ 2) :* a) :+ (con (+ 2) :* b)) :+ (con (+ 3) :* c)) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 2 ]) :* h)) :+ (con (-[1+ 0 ]) :* ((b :+ g) :+ (con (-[1+ 0 ]) :* h)))) :+ (con (-[1+ 0 ]) :* ((((a :+ b) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* f)))) := ((((con (+ 2) :* ((c :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h))) :+ (((a :+ c) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h))) :+ (con (-[1+ 0 ]) :* (e :+ (con (-[1+ 0 ]) :* g)))) :+ (con (-[1+ 0 ]) :* (c :+ (con (-[1+ 0 ]) :* h))))) refl a b c d e f g h

inverseBRefine1 : ∀ (a b c d e f g h : ℤ) → ((((((((+ 2) * a) + b) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * h)) + (((((((((+ 2) * a) + ((+ 2) * b)) + ((+ 3) * c)) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 2 ]) * h))) + ((-[1+ 0 ]) * ((b + g) + ((-[1+ 0 ]) * h)))) + ((-[1+ 0 ]) * ((((a + b) + c) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * f)))) ≡ ((((((((c + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h)) + ((+ 3) * (((a + c) + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h)))) + (((b + c) + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h))) + ((-[1+ 0 ]) * (c + ((-[1+ 0 ]) * g)))) + ((-[1+ 0 ]) * (e + ((-[1+ 0 ]) * g)))) + ((-[1+ 0 ]) * (f + ((-[1+ 0 ]) * g)))) + ((-[1+ 1 ]) * (c + ((-[1+ 0 ]) * h))))
inverseBRefine1 a b c d e f g h = solve 8 (λ a b c d e f g h → (((((((con (+ 2) :* a) :+ b) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* h)) :+ ((((((((con (+ 2) :* a) :+ (con (+ 2) :* b)) :+ (con (+ 3) :* c)) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 2 ]) :* h))) :+ (con (-[1+ 0 ]) :* ((b :+ g) :+ (con (-[1+ 0 ]) :* h)))) :+ (con (-[1+ 0 ]) :* ((((a :+ b) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* f)))) := ((((((((c :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h)) :+ (con (+ 3) :* (((a :+ c) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h)))) :+ (((b :+ c) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h))) :+ (con (-[1+ 0 ]) :* (c :+ (con (-[1+ 0 ]) :* g)))) :+ (con (-[1+ 0 ]) :* (e :+ (con (-[1+ 0 ]) :* g)))) :+ (con (-[1+ 0 ]) :* (f :+ (con (-[1+ 0 ]) :* g)))) :+ (con (-[1+ 1 ]) :* (c :+ (con (-[1+ 0 ]) :* h))))) refl a b c d e f g h

inverseBRefine2 : ∀ (a b c d e f g h : ℤ) → (((((((((a + ((+ 3) * b)) + c) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h)) + (((((((((+ 2) * a) + ((+ 2) * b)) + ((+ 3) * c)) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 2 ]) * h))) + ((-[1+ 0 ]) * ((b + g) + ((-[1+ 0 ]) * h)))) + ((-[1+ 0 ]) * ((((a + b) + c) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * f)))) ≡ (((((((((+ 2) * ((c + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h))) + ((+ 2) * (((a + c) + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h)))) + ((+ 3) * (((b + c) + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h)))) + ((-[1+ 0 ]) * (c + ((-[1+ 0 ]) * g)))) + ((-[1+ 0 ]) * (d + ((-[1+ 0 ]) * g)))) + ((-[1+ 0 ]) * (e + ((-[1+ 0 ]) * g)))) + ((-[1+ 0 ]) * (f + ((-[1+ 0 ]) * g)))) + ((-[1+ 2 ]) * (c + ((-[1+ 0 ]) * h))))
inverseBRefine2 a b c d e f g h = solve 8 (λ a b c d e f g h → (((((((((a :+ (con (+ 3) :* b)) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h)) :+ ((((((((con (+ 2) :* a) :+ (con (+ 2) :* b)) :+ (con (+ 3) :* c)) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 2 ]) :* h))) :+ (con (-[1+ 0 ]) :* ((b :+ g) :+ (con (-[1+ 0 ]) :* h)))) :+ (con (-[1+ 0 ]) :* ((((a :+ b) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* f)))) := ((((((((con (+ 2) :* ((c :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h))) :+ (con (+ 2) :* (((a :+ c) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h)))) :+ (con (+ 3) :* (((b :+ c) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h)))) :+ (con (-[1+ 0 ]) :* (c :+ (con (-[1+ 0 ]) :* g)))) :+ (con (-[1+ 0 ]) :* (d :+ (con (-[1+ 0 ]) :* g)))) :+ (con (-[1+ 0 ]) :* (e :+ (con (-[1+ 0 ]) :* g)))) :+ (con (-[1+ 0 ]) :* (f :+ (con (-[1+ 0 ]) :* g)))) :+ (con (-[1+ 2 ]) :* (c :+ (con (-[1+ 0 ]) :* h))))) refl a b c d e f g h

inverseBRefine3 : ∀ (a b c d e f g h : ℤ) → ((((((((((+ 2) * a) + ((+ 2) * b)) + ((+ 3) * c)) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 2 ]) * h)) + ((-[1+ 0 ]) * ((b + g) + ((-[1+ 0 ]) * h)))) ≡ (((((((((c + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h)) + ((+ 2) * (((a + c) + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h)))) + (((b + c) + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h))) + (c + ((-[1+ 0 ]) * g))) + ((-[1+ 0 ]) * (d + ((-[1+ 0 ]) * g)))) + ((-[1+ 0 ]) * (e + ((-[1+ 0 ]) * g)))) + ((-[1+ 0 ]) * (f + ((-[1+ 0 ]) * g)))) + ((-[1+ 1 ]) * (c + ((-[1+ 0 ]) * h))))
inverseBRefine3 a b c d e f g h = solve 8 (λ a b c d e f g h → (((((((((con (+ 2) :* a) :+ (con (+ 2) :* b)) :+ (con (+ 3) :* c)) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 2 ]) :* h)) :+ (con (-[1+ 0 ]) :* ((b :+ g) :+ (con (-[1+ 0 ]) :* h)))) := (((((((((c :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h)) :+ (con (+ 2) :* (((a :+ c) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h)))) :+ (((b :+ c) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h))) :+ (c :+ (con (-[1+ 0 ]) :* g))) :+ (con (-[1+ 0 ]) :* (d :+ (con (-[1+ 0 ]) :* g)))) :+ (con (-[1+ 0 ]) :* (e :+ (con (-[1+ 0 ]) :* g)))) :+ (con (-[1+ 0 ]) :* (f :+ (con (-[1+ 0 ]) :* g)))) :+ (con (-[1+ 1 ]) :* (c :+ (con (-[1+ 0 ]) :* h))))) refl a b c d e f g h

inverseBRefine4 : ∀ (a b c d e f g h : ℤ) → ((((((((a + ((+ 2) * b)) + c) + d) + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h)) + ((-[1+ 0 ]) * ((b + g) + ((-[1+ 0 ]) * h)))) ≡ ((((((((c + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h)) + (((a + c) + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h))) + (((b + c) + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h))) + (d + ((-[1+ 0 ]) * g))) + ((-[1+ 0 ]) * (e + ((-[1+ 0 ]) * g)))) + ((-[1+ 0 ]) * (f + ((-[1+ 0 ]) * g)))) + ((-[1+ 1 ]) * (c + ((-[1+ 0 ]) * h))))
inverseBRefine4 a b c d e f g h = solve 8 (λ a b c d e f g h → ((((((((a :+ (con (+ 2) :* b)) :+ c) :+ d) :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h)) :+ (con (-[1+ 0 ]) :* ((b :+ g) :+ (con (-[1+ 0 ]) :* h)))) := ((((((((c :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h)) :+ (((a :+ c) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h))) :+ (((b :+ c) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h))) :+ (d :+ (con (-[1+ 0 ]) :* g))) :+ (con (-[1+ 0 ]) :* (e :+ (con (-[1+ 0 ]) :* g)))) :+ (con (-[1+ 0 ]) :* (f :+ (con (-[1+ 0 ]) :* g)))) :+ (con (-[1+ 1 ]) :* (c :+ (con (-[1+ 0 ]) :* h))))) refl a b c d e f g h

inverseBRefine5 : ∀ (a b c d e f g h : ℤ) → (((((((a + b) + c) + e) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h)) + ((-[1+ 0 ]) * ((b + g) + ((-[1+ 0 ]) * h)))) ≡ ((((((c + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h)) + (((a + c) + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h))) + (e + ((-[1+ 0 ]) * g))) + ((-[1+ 0 ]) * (f + ((-[1+ 0 ]) * g)))) + ((-[1+ 0 ]) * (c + ((-[1+ 0 ]) * h))))
inverseBRefine5 a b c d e f g h = solve 8 (λ a b c d e f g h → (((((((a :+ b) :+ c) :+ e) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h)) :+ (con (-[1+ 0 ]) :* ((b :+ g) :+ (con (-[1+ 0 ]) :* h)))) := ((((((c :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h)) :+ (((a :+ c) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h))) :+ (e :+ (con (-[1+ 0 ]) :* g))) :+ (con (-[1+ 0 ]) :* (f :+ (con (-[1+ 0 ]) :* g)))) :+ (con (-[1+ 0 ]) :* (c :+ (con (-[1+ 0 ]) :* h))))) refl a b c d e f g h

inverseBRefine6 : ∀ (a b c d e f g h : ℤ) → (((((a + b) + f) + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h)) + ((-[1+ 0 ]) * ((b + g) + ((-[1+ 0 ]) * h)))) ≡ (((((a + c) + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h)) + (f + ((-[1+ 0 ]) * g))) + ((-[1+ 0 ]) * (c + ((-[1+ 0 ]) * h))))
inverseBRefine6 a b c d e f g h = solve 8 (λ a b c d e f g h → (((((a :+ b) :+ f) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h)) :+ (con (-[1+ 0 ]) :* ((b :+ g) :+ (con (-[1+ 0 ]) :* h)))) := (((((a :+ c) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h)) :+ (f :+ (con (-[1+ 0 ]) :* g))) :+ (con (-[1+ 0 ]) :* (c :+ (con (-[1+ 0 ]) :* h))))) refl a b c d e f g h

inverseBRefine7 : ∀ (a b c d e f g h : ℤ) → ((((((((((+ 2) * a) + ((+ 2) * b)) + ((+ 3) * c)) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 2 ]) * h)) + ((-[1+ 0 ]) * ((((a + b) + c) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * f)))) ≡ ((((((c + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h)) + (((a + c) + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h))) + (((b + c) + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h))) + ((-[1+ 0 ]) * (c + ((-[1+ 0 ]) * g)))) + ((-[1+ 0 ]) * (e + ((-[1+ 0 ]) * g))))
inverseBRefine7 a b c d e f g h = solve 8 (λ a b c d e f g h → (((((((((con (+ 2) :* a) :+ (con (+ 2) :* b)) :+ (con (+ 3) :* c)) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 2 ]) :* h)) :+ (con (-[1+ 0 ]) :* ((((a :+ b) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* f)))) := ((((((c :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h)) :+ (((a :+ c) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h))) :+ (((b :+ c) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h))) :+ (con (-[1+ 0 ]) :* (c :+ (con (-[1+ 0 ]) :* g)))) :+ (con (-[1+ 0 ]) :* (e :+ (con (-[1+ 0 ]) :* g))))) refl a b c d e f g h
inverseBRefine : (x : H.Lattice) → inverseBZ (E.refineZ x) ≡ E.refineZ (inverseBZ x)
inverseBRefine (v8 a b c d e f g h) = v8Cong
  (inverseBRefine0 a b c d e f g h)
  (inverseBRefine1 a b c d e f g h)
  (inverseBRefine2 a b c d e f g h)
  (inverseBRefine3 a b c d e f g h)
  (inverseBRefine4 a b c d e f g h)
  (inverseBRefine5 a b c d e f g h)
  (inverseBRefine6 a b c d e f g h)
  (inverseBRefine7 a b c d e f g h)
inverseBInverse0 : ∀ (a b c d e f g h : ℤ) → (((-[1+ 0 ]) * ((c + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h))) + (((a + c) + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h))) ≡ a
inverseBInverse0 a b c d e f g h = solve 8 (λ a b c d e f g h → ((con (-[1+ 0 ]) :* ((c :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h))) :+ (((a :+ c) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h))) := a) refl a b c d e f g h

inverseBInverse1 : ∀ (a b c d e f g h : ℤ) → (((-[1+ 0 ]) * ((c + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h))) + (((b + c) + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h))) ≡ b
inverseBInverse1 a b c d e f g h = solve 8 (λ a b c d e f g h → ((con (-[1+ 0 ]) :* ((c :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h))) :+ (((b :+ c) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h))) := b) refl a b c d e f g h

inverseBInverse2 : ∀ (a b c d e f g h : ℤ) → ((((-[1+ 0 ]) * ((c + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h))) + (c + ((-[1+ 0 ]) * g))) + (c + ((-[1+ 0 ]) * h))) ≡ c
inverseBInverse2 a b c d e f g h = solve 8 (λ a b c d e f g h → (((con (-[1+ 0 ]) :* ((c :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h))) :+ (c :+ (con (-[1+ 0 ]) :* g))) :+ (c :+ (con (-[1+ 0 ]) :* h))) := c) refl a b c d e f g h

inverseBInverse3 : ∀ (a b c d e f g h : ℤ) → ((((-[1+ 0 ]) * ((c + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h))) + (d + ((-[1+ 0 ]) * g))) + (c + ((-[1+ 0 ]) * h))) ≡ d
inverseBInverse3 a b c d e f g h = solve 8 (λ a b c d e f g h → (((con (-[1+ 0 ]) :* ((c :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h))) :+ (d :+ (con (-[1+ 0 ]) :* g))) :+ (c :+ (con (-[1+ 0 ]) :* h))) := d) refl a b c d e f g h

inverseBInverse4 : ∀ (a b c d e f g h : ℤ) → ((((-[1+ 0 ]) * ((c + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h))) + (e + ((-[1+ 0 ]) * g))) + (c + ((-[1+ 0 ]) * h))) ≡ e
inverseBInverse4 a b c d e f g h = solve 8 (λ a b c d e f g h → (((con (-[1+ 0 ]) :* ((c :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h))) :+ (e :+ (con (-[1+ 0 ]) :* g))) :+ (c :+ (con (-[1+ 0 ]) :* h))) := e) refl a b c d e f g h

inverseBInverse5 : ∀ (a b c d e f g h : ℤ) → ((((-[1+ 0 ]) * ((c + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h))) + (f + ((-[1+ 0 ]) * g))) + (c + ((-[1+ 0 ]) * h))) ≡ f
inverseBInverse5 a b c d e f g h = solve 8 (λ a b c d e f g h → (((con (-[1+ 0 ]) :* ((c :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h))) :+ (f :+ (con (-[1+ 0 ]) :* g))) :+ (c :+ (con (-[1+ 0 ]) :* h))) := f) refl a b c d e f g h

inverseBInverse6 : ∀ (a b c d e f g h : ℤ) → (((-[1+ 0 ]) * ((c + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h))) + (c + ((-[1+ 0 ]) * h))) ≡ g
inverseBInverse6 a b c d e f g h = solve 8 (λ a b c d e f g h → ((con (-[1+ 0 ]) :* ((c :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h))) :+ (c :+ (con (-[1+ 0 ]) :* h))) := g) refl a b c d e f g h

inverseBInverse7 : ∀ (a b c d e f g h : ℤ) → (((-[1+ 0 ]) * ((c + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h))) + (c + ((-[1+ 0 ]) * g))) ≡ h
inverseBInverse7 a b c d e f g h = solve 8 (λ a b c d e f g h → ((con (-[1+ 0 ]) :* ((c :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h))) :+ (c :+ (con (-[1+ 0 ]) :* g))) := h) refl a b c d e f g h
inverseBInverse : (x : H.Lattice) → centralBZ (inverseBZ x) ≡ x
inverseBInverse (v8 a b c d e f g h) = v8Cong
  (inverseBInverse0 a b c d e f g h)
  (inverseBInverse1 a b c d e f g h)
  (inverseBInverse2 a b c d e f g h)
  (inverseBInverse3 a b c d e f g h)
  (inverseBInverse4 a b c d e f g h)
  (inverseBInverse5 a b c d e f g h)
  (inverseBInverse6 a b c d e f g h)
  (inverseBInverse7 a b c d e f g h)
inverseNAdd0 : ∀ (a b c d e f g h i j k l m n o p : ℤ) → ((((-[1+ 0 ]) * (c + k)) + (d + l)) + (h + p)) ≡ (((((-[1+ 0 ]) * c) + d) + h) + ((((-[1+ 0 ]) * k) + l) + p))
inverseNAdd0 a b c d e f g h i j k l m n o p = solve 16 (λ a b c d e f g h i j k l m n o p → (((con (-[1+ 0 ]) :* (c :+ k)) :+ (d :+ l)) :+ (h :+ p)) := ((((con (-[1+ 0 ]) :* c) :+ d) :+ h) :+ (((con (-[1+ 0 ]) :* k) :+ l) :+ p))) refl a b c d e f g h i j k l m n o p

inverseNAdd1 : ∀ (a b c d e f g h i j k l m n o p : ℤ) → ((((-[1+ 0 ]) * (b + j)) + (d + l)) + (h + p)) ≡ (((((-[1+ 0 ]) * b) + d) + h) + ((((-[1+ 0 ]) * j) + l) + p))
inverseNAdd1 a b c d e f g h i j k l m n o p = solve 16 (λ a b c d e f g h i j k l m n o p → (((con (-[1+ 0 ]) :* (b :+ j)) :+ (d :+ l)) :+ (h :+ p)) := ((((con (-[1+ 0 ]) :* b) :+ d) :+ h) :+ (((con (-[1+ 0 ]) :* j) :+ l) :+ p))) refl a b c d e f g h i j k l m n o p

inverseNAdd2 : ∀ (a b c d e f g h i j k l m n o p : ℤ) → ((((-[1+ 0 ]) * (a + i)) + (d + l)) + (h + p)) ≡ (((((-[1+ 0 ]) * a) + d) + h) + ((((-[1+ 0 ]) * i) + l) + p))
inverseNAdd2 a b c d e f g h i j k l m n o p = solve 16 (λ a b c d e f g h i j k l m n o p → (((con (-[1+ 0 ]) :* (a :+ i)) :+ (d :+ l)) :+ (h :+ p)) := ((((con (-[1+ 0 ]) :* a) :+ d) :+ h) :+ (((con (-[1+ 0 ]) :* i) :+ l) :+ p))) refl a b c d e f g h i j k l m n o p

inverseNAdd3 : ∀ (a b c d e f g h i j k l m n o p : ℤ) → (d + l) ≡ (d + l)
inverseNAdd3 a b c d e f g h i j k l m n o p = solve 16 (λ a b c d e f g h i j k l m n o p → (d :+ l) := (d :+ l)) refl a b c d e f g h i j k l m n o p

inverseNAdd4 : ∀ (a b c d e f g h i j k l m n o p : ℤ) → ((d + l) + ((-[1+ 0 ]) * (g + o))) ≡ ((d + ((-[1+ 0 ]) * g)) + (l + ((-[1+ 0 ]) * o)))
inverseNAdd4 a b c d e f g h i j k l m n o p = solve 16 (λ a b c d e f g h i j k l m n o p → ((d :+ l) :+ (con (-[1+ 0 ]) :* (g :+ o))) := ((d :+ (con (-[1+ 0 ]) :* g)) :+ (l :+ (con (-[1+ 0 ]) :* o)))) refl a b c d e f g h i j k l m n o p

inverseNAdd5 : ∀ (a b c d e f g h i j k l m n o p : ℤ) → ((d + l) + ((-[1+ 0 ]) * (f + n))) ≡ ((d + ((-[1+ 0 ]) * f)) + (l + ((-[1+ 0 ]) * n)))
inverseNAdd5 a b c d e f g h i j k l m n o p = solve 16 (λ a b c d e f g h i j k l m n o p → ((d :+ l) :+ (con (-[1+ 0 ]) :* (f :+ n))) := ((d :+ (con (-[1+ 0 ]) :* f)) :+ (l :+ (con (-[1+ 0 ]) :* n)))) refl a b c d e f g h i j k l m n o p

inverseNAdd6 : ∀ (a b c d e f g h i j k l m n o p : ℤ) → ((d + l) + ((-[1+ 0 ]) * (e + m))) ≡ ((d + ((-[1+ 0 ]) * e)) + (l + ((-[1+ 0 ]) * m)))
inverseNAdd6 a b c d e f g h i j k l m n o p = solve 16 (λ a b c d e f g h i j k l m n o p → ((d :+ l) :+ (con (-[1+ 0 ]) :* (e :+ m))) := ((d :+ (con (-[1+ 0 ]) :* e)) :+ (l :+ (con (-[1+ 0 ]) :* m)))) refl a b c d e f g h i j k l m n o p

inverseNAdd7 : ∀ (a b c d e f g h i j k l m n o p : ℤ) → (h + p) ≡ (h + p)
inverseNAdd7 a b c d e f g h i j k l m n o p = solve 16 (λ a b c d e f g h i j k l m n o p → (h :+ p) := (h :+ p)) refl a b c d e f g h i j k l m n o p
inverseNAdd : (x y : H.Lattice) → inverseNZ (H.addZ x y) ≡ H.addZ (inverseNZ x) (inverseNZ y)
inverseNAdd (v8 a b c d e f g h) (v8 i j k l m n o p) = v8Cong
  (inverseNAdd0 a b c d e f g h i j k l m n o p)
  (inverseNAdd1 a b c d e f g h i j k l m n o p)
  (inverseNAdd2 a b c d e f g h i j k l m n o p)
  (inverseNAdd3 a b c d e f g h i j k l m n o p)
  (inverseNAdd4 a b c d e f g h i j k l m n o p)
  (inverseNAdd5 a b c d e f g h i j k l m n o p)
  (inverseNAdd6 a b c d e f g h i j k l m n o p)
  (inverseNAdd7 a b c d e f g h i j k l m n o p)
inverseNRefine0 : ∀ (a b c d e f g h : ℤ) → ((((-[1+ 0 ]) * (((((((((+ 2) * a) + ((+ 2) * b)) + ((+ 3) * c)) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 2 ]) * h))) + (((((((a + ((+ 2) * b)) + c) + d) + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h))) + ((((a + b) + c) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * f))) ≡ (((((+ 2) * ((((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h)) + (d + ((-[1+ 0 ]) * f))) + h)) + ((((((((-[1+ 0 ]) * ((((-[1+ 0 ]) * c) + d) + h)) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h))) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * a) + d) + h))) + d) + (d + ((-[1+ 0 ]) * f))) + (d + ((-[1+ 0 ]) * e))) + ((+ 2) * h))) + ((-[1+ 0 ]) * ((((((-[1+ 0 ]) * ((((-[1+ 0 ]) * c) + d) + h)) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h))) + (d + ((-[1+ 0 ]) * f))) + (d + ((-[1+ 0 ]) * e))) + h))) + ((-[1+ 0 ]) * (((((((-[1+ 0 ]) * ((((-[1+ 0 ]) * c) + d) + h)) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h))) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * a) + d) + h))) + d) + (d + ((-[1+ 0 ]) * f))) + ((+ 2) * h))))
inverseNRefine0 a b c d e f g h = solve 8 (λ a b c d e f g h → (((con (-[1+ 0 ]) :* ((((((((con (+ 2) :* a) :+ (con (+ 2) :* b)) :+ (con (+ 3) :* c)) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 2 ]) :* h))) :+ (((((((a :+ (con (+ 2) :* b)) :+ c) :+ d) :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h))) :+ ((((a :+ b) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* f))) := ((((con (+ 2) :* (((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h)) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ h)) :+ (((((((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* c) :+ d) :+ h)) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h))) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* a) :+ d) :+ h))) :+ d) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ (d :+ (con (-[1+ 0 ]) :* e))) :+ (con (+ 2) :* h))) :+ (con (-[1+ 0 ]) :* (((((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* c) :+ d) :+ h)) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h))) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ (d :+ (con (-[1+ 0 ]) :* e))) :+ h))) :+ (con (-[1+ 0 ]) :* ((((((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* c) :+ d) :+ h)) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h))) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* a) :+ d) :+ h))) :+ d) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ (con (+ 2) :* h))))) refl a b c d e f g h

inverseNRefine1 : ∀ (a b c d e f g h : ℤ) → ((((-[1+ 0 ]) * ((((((a + ((+ 3) * b)) + c) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h))) + (((((((a + ((+ 2) * b)) + c) + d) + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h))) + ((((a + b) + c) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * f))) ≡ ((((((((((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h)) + (d + ((-[1+ 0 ]) * f))) + h) + ((+ 3) * ((((((((-[1+ 0 ]) * ((((-[1+ 0 ]) * c) + d) + h)) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h))) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * a) + d) + h))) + d) + (d + ((-[1+ 0 ]) * f))) + (d + ((-[1+ 0 ]) * e))) + ((+ 2) * h)))) + (((((((((-[1+ 1 ]) * ((((-[1+ 0 ]) * c) + d) + h)) + ((-[1+ 1 ]) * ((((-[1+ 0 ]) * b) + d) + h))) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * a) + d) + h))) + d) + (d + ((-[1+ 0 ]) * g))) + (d + ((-[1+ 0 ]) * f))) + (d + ((-[1+ 0 ]) * e))) + ((+ 3) * h))) + ((-[1+ 0 ]) * (((((((((-[1+ 0 ]) * ((((-[1+ 0 ]) * c) + d) + h)) + ((-[1+ 1 ]) * ((((-[1+ 0 ]) * b) + d) + h))) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * a) + d) + h))) + d) + (d + ((-[1+ 0 ]) * g))) + (d + ((-[1+ 0 ]) * f))) + (d + ((-[1+ 0 ]) * e))) + ((+ 2) * h)))) + ((-[1+ 0 ]) * ((((((-[1+ 0 ]) * ((((-[1+ 0 ]) * c) + d) + h)) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h))) + (d + ((-[1+ 0 ]) * f))) + (d + ((-[1+ 0 ]) * e))) + h))) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h)) + (d + ((-[1+ 0 ]) * e))) + h))) + ((-[1+ 1 ]) * (((((((-[1+ 0 ]) * ((((-[1+ 0 ]) * c) + d) + h)) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h))) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * a) + d) + h))) + d) + (d + ((-[1+ 0 ]) * f))) + ((+ 2) * h))))
inverseNRefine1 a b c d e f g h = solve 8 (λ a b c d e f g h → (((con (-[1+ 0 ]) :* ((((((a :+ (con (+ 3) :* b)) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h))) :+ (((((((a :+ (con (+ 2) :* b)) :+ c) :+ d) :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h))) :+ ((((a :+ b) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* f))) := (((((((((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h)) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ h) :+ (con (+ 3) :* (((((((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* c) :+ d) :+ h)) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h))) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* a) :+ d) :+ h))) :+ d) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ (d :+ (con (-[1+ 0 ]) :* e))) :+ (con (+ 2) :* h)))) :+ ((((((((con (-[1+ 1 ]) :* (((con (-[1+ 0 ]) :* c) :+ d) :+ h)) :+ (con (-[1+ 1 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h))) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* a) :+ d) :+ h))) :+ d) :+ (d :+ (con (-[1+ 0 ]) :* g))) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ (d :+ (con (-[1+ 0 ]) :* e))) :+ (con (+ 3) :* h))) :+ (con (-[1+ 0 ]) :* ((((((((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* c) :+ d) :+ h)) :+ (con (-[1+ 1 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h))) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* a) :+ d) :+ h))) :+ d) :+ (d :+ (con (-[1+ 0 ]) :* g))) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ (d :+ (con (-[1+ 0 ]) :* e))) :+ (con (+ 2) :* h)))) :+ (con (-[1+ 0 ]) :* (((((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* c) :+ d) :+ h)) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h))) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ (d :+ (con (-[1+ 0 ]) :* e))) :+ h))) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h)) :+ (d :+ (con (-[1+ 0 ]) :* e))) :+ h))) :+ (con (-[1+ 1 ]) :* ((((((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* c) :+ d) :+ h)) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h))) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* a) :+ d) :+ h))) :+ d) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ (con (+ 2) :* h))))) refl a b c d e f g h

inverseNRefine2 : ∀ (a b c d e f g h : ℤ) → ((((-[1+ 0 ]) * (((((+ 2) * a) + b) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * h))) + (((((((a + ((+ 2) * b)) + c) + d) + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h))) + ((((a + b) + c) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * f))) ≡ (((((((((+ 2) * ((((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h)) + (d + ((-[1+ 0 ]) * f))) + h)) + ((+ 2) * ((((((((-[1+ 0 ]) * ((((-[1+ 0 ]) * c) + d) + h)) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h))) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * a) + d) + h))) + d) + (d + ((-[1+ 0 ]) * f))) + (d + ((-[1+ 0 ]) * e))) + ((+ 2) * h)))) + ((+ 3) * (((((((((-[1+ 1 ]) * ((((-[1+ 0 ]) * c) + d) + h)) + ((-[1+ 1 ]) * ((((-[1+ 0 ]) * b) + d) + h))) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * a) + d) + h))) + d) + (d + ((-[1+ 0 ]) * g))) + (d + ((-[1+ 0 ]) * f))) + (d + ((-[1+ 0 ]) * e))) + ((+ 3) * h)))) + ((-[1+ 0 ]) * (((((((((-[1+ 0 ]) * ((((-[1+ 0 ]) * c) + d) + h)) + ((-[1+ 1 ]) * ((((-[1+ 0 ]) * b) + d) + h))) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * a) + d) + h))) + d) + (d + ((-[1+ 0 ]) * g))) + (d + ((-[1+ 0 ]) * f))) + (d + ((-[1+ 0 ]) * e))) + ((+ 2) * h)))) + ((-[1+ 0 ]) * ((((((((-[1+ 0 ]) * ((((-[1+ 0 ]) * c) + d) + h)) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h))) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * a) + d) + h))) + (d + ((-[1+ 0 ]) * g))) + (d + ((-[1+ 0 ]) * f))) + (d + ((-[1+ 0 ]) * e))) + ((+ 2) * h)))) + ((-[1+ 0 ]) * ((((((-[1+ 0 ]) * ((((-[1+ 0 ]) * c) + d) + h)) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h))) + (d + ((-[1+ 0 ]) * f))) + (d + ((-[1+ 0 ]) * e))) + h))) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h)) + (d + ((-[1+ 0 ]) * e))) + h))) + ((-[1+ 2 ]) * (((((((-[1+ 0 ]) * ((((-[1+ 0 ]) * c) + d) + h)) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h))) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * a) + d) + h))) + d) + (d + ((-[1+ 0 ]) * f))) + ((+ 2) * h))))
inverseNRefine2 a b c d e f g h = solve 8 (λ a b c d e f g h → (((con (-[1+ 0 ]) :* ((((con (+ 2) :* a) :+ b) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* h))) :+ (((((((a :+ (con (+ 2) :* b)) :+ c) :+ d) :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h))) :+ ((((a :+ b) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* f))) := ((((((((con (+ 2) :* (((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h)) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ h)) :+ (con (+ 2) :* (((((((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* c) :+ d) :+ h)) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h))) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* a) :+ d) :+ h))) :+ d) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ (d :+ (con (-[1+ 0 ]) :* e))) :+ (con (+ 2) :* h)))) :+ (con (+ 3) :* ((((((((con (-[1+ 1 ]) :* (((con (-[1+ 0 ]) :* c) :+ d) :+ h)) :+ (con (-[1+ 1 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h))) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* a) :+ d) :+ h))) :+ d) :+ (d :+ (con (-[1+ 0 ]) :* g))) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ (d :+ (con (-[1+ 0 ]) :* e))) :+ (con (+ 3) :* h)))) :+ (con (-[1+ 0 ]) :* ((((((((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* c) :+ d) :+ h)) :+ (con (-[1+ 1 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h))) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* a) :+ d) :+ h))) :+ d) :+ (d :+ (con (-[1+ 0 ]) :* g))) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ (d :+ (con (-[1+ 0 ]) :* e))) :+ (con (+ 2) :* h)))) :+ (con (-[1+ 0 ]) :* (((((((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* c) :+ d) :+ h)) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h))) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* a) :+ d) :+ h))) :+ (d :+ (con (-[1+ 0 ]) :* g))) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ (d :+ (con (-[1+ 0 ]) :* e))) :+ (con (+ 2) :* h)))) :+ (con (-[1+ 0 ]) :* (((((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* c) :+ d) :+ h)) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h))) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ (d :+ (con (-[1+ 0 ]) :* e))) :+ h))) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h)) :+ (d :+ (con (-[1+ 0 ]) :* e))) :+ h))) :+ (con (-[1+ 2 ]) :* ((((((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* c) :+ d) :+ h)) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h))) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* a) :+ d) :+ h))) :+ d) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ (con (+ 2) :* h))))) refl a b c d e f g h

inverseNRefine3 : ∀ (a b c d e f g h : ℤ) → (((((((a + ((+ 2) * b)) + c) + d) + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h)) ≡ (((((((((((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h)) + (d + ((-[1+ 0 ]) * f))) + h) + ((+ 2) * ((((((((-[1+ 0 ]) * ((((-[1+ 0 ]) * c) + d) + h)) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h))) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * a) + d) + h))) + d) + (d + ((-[1+ 0 ]) * f))) + (d + ((-[1+ 0 ]) * e))) + ((+ 2) * h)))) + (((((((((-[1+ 1 ]) * ((((-[1+ 0 ]) * c) + d) + h)) + ((-[1+ 1 ]) * ((((-[1+ 0 ]) * b) + d) + h))) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * a) + d) + h))) + d) + (d + ((-[1+ 0 ]) * g))) + (d + ((-[1+ 0 ]) * f))) + (d + ((-[1+ 0 ]) * e))) + ((+ 3) * h))) + (((((((((-[1+ 0 ]) * ((((-[1+ 0 ]) * c) + d) + h)) + ((-[1+ 1 ]) * ((((-[1+ 0 ]) * b) + d) + h))) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * a) + d) + h))) + d) + (d + ((-[1+ 0 ]) * g))) + (d + ((-[1+ 0 ]) * f))) + (d + ((-[1+ 0 ]) * e))) + ((+ 2) * h))) + ((-[1+ 0 ]) * ((((((((-[1+ 0 ]) * ((((-[1+ 0 ]) * c) + d) + h)) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h))) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * a) + d) + h))) + (d + ((-[1+ 0 ]) * g))) + (d + ((-[1+ 0 ]) * f))) + (d + ((-[1+ 0 ]) * e))) + ((+ 2) * h)))) + ((-[1+ 0 ]) * ((((((-[1+ 0 ]) * ((((-[1+ 0 ]) * c) + d) + h)) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h))) + (d + ((-[1+ 0 ]) * f))) + (d + ((-[1+ 0 ]) * e))) + h))) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h)) + (d + ((-[1+ 0 ]) * e))) + h))) + ((-[1+ 1 ]) * (((((((-[1+ 0 ]) * ((((-[1+ 0 ]) * c) + d) + h)) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h))) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * a) + d) + h))) + d) + (d + ((-[1+ 0 ]) * f))) + ((+ 2) * h))))
inverseNRefine3 a b c d e f g h = solve 8 (λ a b c d e f g h → (((((((a :+ (con (+ 2) :* b)) :+ c) :+ d) :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h)) := ((((((((((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h)) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ h) :+ (con (+ 2) :* (((((((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* c) :+ d) :+ h)) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h))) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* a) :+ d) :+ h))) :+ d) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ (d :+ (con (-[1+ 0 ]) :* e))) :+ (con (+ 2) :* h)))) :+ ((((((((con (-[1+ 1 ]) :* (((con (-[1+ 0 ]) :* c) :+ d) :+ h)) :+ (con (-[1+ 1 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h))) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* a) :+ d) :+ h))) :+ d) :+ (d :+ (con (-[1+ 0 ]) :* g))) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ (d :+ (con (-[1+ 0 ]) :* e))) :+ (con (+ 3) :* h))) :+ ((((((((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* c) :+ d) :+ h)) :+ (con (-[1+ 1 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h))) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* a) :+ d) :+ h))) :+ d) :+ (d :+ (con (-[1+ 0 ]) :* g))) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ (d :+ (con (-[1+ 0 ]) :* e))) :+ (con (+ 2) :* h))) :+ (con (-[1+ 0 ]) :* (((((((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* c) :+ d) :+ h)) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h))) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* a) :+ d) :+ h))) :+ (d :+ (con (-[1+ 0 ]) :* g))) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ (d :+ (con (-[1+ 0 ]) :* e))) :+ (con (+ 2) :* h)))) :+ (con (-[1+ 0 ]) :* (((((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* c) :+ d) :+ h)) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h))) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ (d :+ (con (-[1+ 0 ]) :* e))) :+ h))) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h)) :+ (d :+ (con (-[1+ 0 ]) :* e))) :+ h))) :+ (con (-[1+ 1 ]) :* ((((((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* c) :+ d) :+ h)) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h))) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* a) :+ d) :+ h))) :+ d) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ (con (+ 2) :* h))))) refl a b c d e f g h

inverseNRefine4 : ∀ (a b c d e f g h : ℤ) → ((((((((a + ((+ 2) * b)) + c) + d) + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h)) + ((-[1+ 0 ]) * ((b + g) + ((-[1+ 0 ]) * h)))) ≡ ((((((((((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h)) + (d + ((-[1+ 0 ]) * f))) + h) + ((((((((-[1+ 0 ]) * ((((-[1+ 0 ]) * c) + d) + h)) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h))) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * a) + d) + h))) + d) + (d + ((-[1+ 0 ]) * f))) + (d + ((-[1+ 0 ]) * e))) + ((+ 2) * h))) + (((((((((-[1+ 1 ]) * ((((-[1+ 0 ]) * c) + d) + h)) + ((-[1+ 1 ]) * ((((-[1+ 0 ]) * b) + d) + h))) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * a) + d) + h))) + d) + (d + ((-[1+ 0 ]) * g))) + (d + ((-[1+ 0 ]) * f))) + (d + ((-[1+ 0 ]) * e))) + ((+ 3) * h))) + ((((((((-[1+ 0 ]) * ((((-[1+ 0 ]) * c) + d) + h)) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h))) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * a) + d) + h))) + (d + ((-[1+ 0 ]) * g))) + (d + ((-[1+ 0 ]) * f))) + (d + ((-[1+ 0 ]) * e))) + ((+ 2) * h))) + ((-[1+ 0 ]) * ((((((-[1+ 0 ]) * ((((-[1+ 0 ]) * c) + d) + h)) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h))) + (d + ((-[1+ 0 ]) * f))) + (d + ((-[1+ 0 ]) * e))) + h))) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h)) + (d + ((-[1+ 0 ]) * e))) + h))) + ((-[1+ 1 ]) * (((((((-[1+ 0 ]) * ((((-[1+ 0 ]) * c) + d) + h)) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h))) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * a) + d) + h))) + d) + (d + ((-[1+ 0 ]) * f))) + ((+ 2) * h))))
inverseNRefine4 a b c d e f g h = solve 8 (λ a b c d e f g h → ((((((((a :+ (con (+ 2) :* b)) :+ c) :+ d) :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h)) :+ (con (-[1+ 0 ]) :* ((b :+ g) :+ (con (-[1+ 0 ]) :* h)))) := (((((((((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h)) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ h) :+ (((((((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* c) :+ d) :+ h)) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h))) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* a) :+ d) :+ h))) :+ d) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ (d :+ (con (-[1+ 0 ]) :* e))) :+ (con (+ 2) :* h))) :+ ((((((((con (-[1+ 1 ]) :* (((con (-[1+ 0 ]) :* c) :+ d) :+ h)) :+ (con (-[1+ 1 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h))) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* a) :+ d) :+ h))) :+ d) :+ (d :+ (con (-[1+ 0 ]) :* g))) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ (d :+ (con (-[1+ 0 ]) :* e))) :+ (con (+ 3) :* h))) :+ (((((((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* c) :+ d) :+ h)) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h))) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* a) :+ d) :+ h))) :+ (d :+ (con (-[1+ 0 ]) :* g))) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ (d :+ (con (-[1+ 0 ]) :* e))) :+ (con (+ 2) :* h))) :+ (con (-[1+ 0 ]) :* (((((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* c) :+ d) :+ h)) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h))) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ (d :+ (con (-[1+ 0 ]) :* e))) :+ h))) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h)) :+ (d :+ (con (-[1+ 0 ]) :* e))) :+ h))) :+ (con (-[1+ 1 ]) :* ((((((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* c) :+ d) :+ h)) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h))) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* a) :+ d) :+ h))) :+ d) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ (con (+ 2) :* h))))) refl a b c d e f g h

inverseNRefine5 : ∀ (a b c d e f g h : ℤ) → ((((((((a + ((+ 2) * b)) + c) + d) + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h)) + ((-[1+ 0 ]) * ((((a + b) + f) + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h)))) ≡ ((((((((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h)) + (d + ((-[1+ 0 ]) * f))) + h) + ((((((((-[1+ 0 ]) * ((((-[1+ 0 ]) * c) + d) + h)) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h))) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * a) + d) + h))) + d) + (d + ((-[1+ 0 ]) * f))) + (d + ((-[1+ 0 ]) * e))) + ((+ 2) * h))) + ((((((-[1+ 0 ]) * ((((-[1+ 0 ]) * c) + d) + h)) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h))) + (d + ((-[1+ 0 ]) * f))) + (d + ((-[1+ 0 ]) * e))) + h)) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h)) + (d + ((-[1+ 0 ]) * e))) + h))) + ((-[1+ 0 ]) * (((((((-[1+ 0 ]) * ((((-[1+ 0 ]) * c) + d) + h)) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h))) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * a) + d) + h))) + d) + (d + ((-[1+ 0 ]) * f))) + ((+ 2) * h))))
inverseNRefine5 a b c d e f g h = solve 8 (λ a b c d e f g h → ((((((((a :+ (con (+ 2) :* b)) :+ c) :+ d) :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h)) :+ (con (-[1+ 0 ]) :* ((((a :+ b) :+ f) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h)))) := (((((((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h)) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ h) :+ (((((((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* c) :+ d) :+ h)) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h))) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* a) :+ d) :+ h))) :+ d) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ (d :+ (con (-[1+ 0 ]) :* e))) :+ (con (+ 2) :* h))) :+ (((((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* c) :+ d) :+ h)) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h))) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ (d :+ (con (-[1+ 0 ]) :* e))) :+ h)) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h)) :+ (d :+ (con (-[1+ 0 ]) :* e))) :+ h))) :+ (con (-[1+ 0 ]) :* ((((((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* c) :+ d) :+ h)) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h))) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* a) :+ d) :+ h))) :+ d) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ (con (+ 2) :* h))))) refl a b c d e f g h

inverseNRefine6 : ∀ (a b c d e f g h : ℤ) → ((((((((a + ((+ 2) * b)) + c) + d) + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h)) + ((-[1+ 0 ]) * ((((((a + b) + c) + e) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h)))) ≡ ((((((((((-[1+ 0 ]) * ((((-[1+ 0 ]) * c) + d) + h)) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h))) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * a) + d) + h))) + d) + (d + ((-[1+ 0 ]) * f))) + (d + ((-[1+ 0 ]) * e))) + ((+ 2) * h)) + ((((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h)) + (d + ((-[1+ 0 ]) * e))) + h)) + ((-[1+ 0 ]) * (((((((-[1+ 0 ]) * ((((-[1+ 0 ]) * c) + d) + h)) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h))) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * a) + d) + h))) + d) + (d + ((-[1+ 0 ]) * f))) + ((+ 2) * h))))
inverseNRefine6 a b c d e f g h = solve 8 (λ a b c d e f g h → ((((((((a :+ (con (+ 2) :* b)) :+ c) :+ d) :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h)) :+ (con (-[1+ 0 ]) :* ((((((a :+ b) :+ c) :+ e) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h)))) := (((((((((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* c) :+ d) :+ h)) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h))) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* a) :+ d) :+ h))) :+ d) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ (d :+ (con (-[1+ 0 ]) :* e))) :+ (con (+ 2) :* h)) :+ (((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h)) :+ (d :+ (con (-[1+ 0 ]) :* e))) :+ h)) :+ (con (-[1+ 0 ]) :* ((((((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* c) :+ d) :+ h)) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h))) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* a) :+ d) :+ h))) :+ d) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ (con (+ 2) :* h))))) refl a b c d e f g h

inverseNRefine7 : ∀ (a b c d e f g h : ℤ) → ((((a + b) + c) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * f)) ≡ ((((((((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h)) + (d + ((-[1+ 0 ]) * f))) + h) + ((((((((-[1+ 0 ]) * ((((-[1+ 0 ]) * c) + d) + h)) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h))) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * a) + d) + h))) + d) + (d + ((-[1+ 0 ]) * f))) + (d + ((-[1+ 0 ]) * e))) + ((+ 2) * h))) + (((((((((-[1+ 1 ]) * ((((-[1+ 0 ]) * c) + d) + h)) + ((-[1+ 1 ]) * ((((-[1+ 0 ]) * b) + d) + h))) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * a) + d) + h))) + d) + (d + ((-[1+ 0 ]) * g))) + (d + ((-[1+ 0 ]) * f))) + (d + ((-[1+ 0 ]) * e))) + ((+ 3) * h))) + ((-[1+ 0 ]) * (((((((((-[1+ 0 ]) * ((((-[1+ 0 ]) * c) + d) + h)) + ((-[1+ 1 ]) * ((((-[1+ 0 ]) * b) + d) + h))) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * a) + d) + h))) + d) + (d + ((-[1+ 0 ]) * g))) + (d + ((-[1+ 0 ]) * f))) + (d + ((-[1+ 0 ]) * e))) + ((+ 2) * h)))) + ((-[1+ 0 ]) * ((((((-[1+ 0 ]) * ((((-[1+ 0 ]) * c) + d) + h)) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h))) + (d + ((-[1+ 0 ]) * f))) + (d + ((-[1+ 0 ]) * e))) + h)))
inverseNRefine7 a b c d e f g h = solve 8 (λ a b c d e f g h → ((((a :+ b) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* f)) := (((((((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h)) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ h) :+ (((((((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* c) :+ d) :+ h)) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h))) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* a) :+ d) :+ h))) :+ d) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ (d :+ (con (-[1+ 0 ]) :* e))) :+ (con (+ 2) :* h))) :+ ((((((((con (-[1+ 1 ]) :* (((con (-[1+ 0 ]) :* c) :+ d) :+ h)) :+ (con (-[1+ 1 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h))) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* a) :+ d) :+ h))) :+ d) :+ (d :+ (con (-[1+ 0 ]) :* g))) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ (d :+ (con (-[1+ 0 ]) :* e))) :+ (con (+ 3) :* h))) :+ (con (-[1+ 0 ]) :* ((((((((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* c) :+ d) :+ h)) :+ (con (-[1+ 1 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h))) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* a) :+ d) :+ h))) :+ d) :+ (d :+ (con (-[1+ 0 ]) :* g))) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ (d :+ (con (-[1+ 0 ]) :* e))) :+ (con (+ 2) :* h)))) :+ (con (-[1+ 0 ]) :* (((((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* c) :+ d) :+ h)) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h))) :+ (d :+ (con (-[1+ 0 ]) :* f))) :+ (d :+ (con (-[1+ 0 ]) :* e))) :+ h)))) refl a b c d e f g h
inverseNRefine : (x : H.Lattice) → inverseNZ (E.refineZ x) ≡ E.refineZ (twistZ (inverseNZ x))
inverseNRefine (v8 a b c d e f g h) = v8Cong
  (inverseNRefine0 a b c d e f g h)
  (inverseNRefine1 a b c d e f g h)
  (inverseNRefine2 a b c d e f g h)
  (inverseNRefine3 a b c d e f g h)
  (inverseNRefine4 a b c d e f g h)
  (inverseNRefine5 a b c d e f g h)
  (inverseNRefine6 a b c d e f g h)
  (inverseNRefine7 a b c d e f g h)
inverseNInverse0 : ∀ (a b c d e f g h : ℤ) → ((((-[1+ 0 ]) * ((((-[1+ 0 ]) * a) + d) + h)) + d) + h) ≡ a
inverseNInverse0 a b c d e f g h = solve 8 (λ a b c d e f g h → (((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* a) :+ d) :+ h)) :+ d) :+ h) := a) refl a b c d e f g h

inverseNInverse1 : ∀ (a b c d e f g h : ℤ) → ((((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + d) + h)) + d) + h) ≡ b
inverseNInverse1 a b c d e f g h = solve 8 (λ a b c d e f g h → (((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ d) :+ h)) :+ d) :+ h) := b) refl a b c d e f g h

inverseNInverse2 : ∀ (a b c d e f g h : ℤ) → ((((-[1+ 0 ]) * ((((-[1+ 0 ]) * c) + d) + h)) + d) + h) ≡ c
inverseNInverse2 a b c d e f g h = solve 8 (λ a b c d e f g h → (((con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* c) :+ d) :+ h)) :+ d) :+ h) := c) refl a b c d e f g h

inverseNInverse3 : ∀ (a b c d e f g h : ℤ) → d ≡ d
inverseNInverse3 a b c d e f g h = solve 8 (λ a b c d e f g h → d := d) refl a b c d e f g h

inverseNInverse4 : ∀ (a b c d e f g h : ℤ) → (d + ((-[1+ 0 ]) * (d + ((-[1+ 0 ]) * e)))) ≡ e
inverseNInverse4 a b c d e f g h = solve 8 (λ a b c d e f g h → (d :+ (con (-[1+ 0 ]) :* (d :+ (con (-[1+ 0 ]) :* e)))) := e) refl a b c d e f g h

inverseNInverse5 : ∀ (a b c d e f g h : ℤ) → (d + ((-[1+ 0 ]) * (d + ((-[1+ 0 ]) * f)))) ≡ f
inverseNInverse5 a b c d e f g h = solve 8 (λ a b c d e f g h → (d :+ (con (-[1+ 0 ]) :* (d :+ (con (-[1+ 0 ]) :* f)))) := f) refl a b c d e f g h

inverseNInverse6 : ∀ (a b c d e f g h : ℤ) → (d + ((-[1+ 0 ]) * (d + ((-[1+ 0 ]) * g)))) ≡ g
inverseNInverse6 a b c d e f g h = solve 8 (λ a b c d e f g h → (d :+ (con (-[1+ 0 ]) :* (d :+ (con (-[1+ 0 ]) :* g)))) := g) refl a b c d e f g h

inverseNInverse7 : ∀ (a b c d e f g h : ℤ) → h ≡ h
inverseNInverse7 a b c d e f g h = solve 8 (λ a b c d e f g h → h := h) refl a b c d e f g h
inverseNInverse : (x : H.Lattice) → normalizerZ (inverseNZ x) ≡ x
inverseNInverse (v8 a b c d e f g h) = v8Cong
  (inverseNInverse0 a b c d e f g h)
  (inverseNInverse1 a b c d e f g h)
  (inverseNInverse2 a b c d e f g h)
  (inverseNInverse3 a b c d e f g h)
  (inverseNInverse4 a b c d e f g h)
  (inverseNInverse5 a b c d e f g h)
  (inverseNInverse6 a b c d e f g h)
  (inverseNInverse7 a b c d e f g h)
twistRefine0 : ∀ (a b c d e f g h : ℤ) → ((((-[1+ 0 ]) * ((((((a + ((+ 3) * b)) + c) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h))) + ((((a + b) + f) + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h))) + ((((a + b) + c) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * f))) ≡ (((((+ 2) * ((((-[1+ 0 ]) * b) + f) + h)) + ((((((((-[1+ 0 ]) * a) + ((-[1+ 0 ]) * b)) + ((-[1+ 0 ]) * c)) + d) + f) + g) + ((+ 2) * h))) + ((-[1+ 0 ]) * ((((((-[1+ 0 ]) * a) + ((-[1+ 0 ]) * b)) + f) + g) + h))) + ((-[1+ 0 ]) * (((((((-[1+ 0 ]) * a) + ((-[1+ 0 ]) * b)) + ((-[1+ 0 ]) * c)) + d) + f) + ((+ 2) * h))))
twistRefine0 a b c d e f g h = solve 8 (λ a b c d e f g h → (((con (-[1+ 0 ]) :* ((((((a :+ (con (+ 3) :* b)) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h))) :+ ((((a :+ b) :+ f) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h))) :+ ((((a :+ b) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* f))) := ((((con (+ 2) :* (((con (-[1+ 0 ]) :* b) :+ f) :+ h)) :+ (((((((con (-[1+ 0 ]) :* a) :+ (con (-[1+ 0 ]) :* b)) :+ (con (-[1+ 0 ]) :* c)) :+ d) :+ f) :+ g) :+ (con (+ 2) :* h))) :+ (con (-[1+ 0 ]) :* (((((con (-[1+ 0 ]) :* a) :+ (con (-[1+ 0 ]) :* b)) :+ f) :+ g) :+ h))) :+ (con (-[1+ 0 ]) :* ((((((con (-[1+ 0 ]) :* a) :+ (con (-[1+ 0 ]) :* b)) :+ (con (-[1+ 0 ]) :* c)) :+ d) :+ f) :+ (con (+ 2) :* h))))) refl a b c d e f g h

twistRefine1 : ∀ (a b c d e f g h : ℤ) → ((((((((-[1+ 0 ]) * (((((+ 2) * a) + b) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * h))) + ((-[1+ 0 ]) * ((((((a + ((+ 3) * b)) + c) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h)))) + ((-[1+ 0 ]) * (((((((((+ 2) * a) + ((+ 2) * b)) + ((+ 3) * c)) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 2 ]) * h)))) + (((((((a + ((+ 2) * b)) + c) + d) + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h))) + ((((a + b) + f) + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h))) + ((b + g) + ((-[1+ 0 ]) * h))) + ((+ 2) * ((((a + b) + c) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * f)))) ≡ ((((((((((-[1+ 0 ]) * b) + f) + h) + ((+ 3) * ((((((((-[1+ 0 ]) * a) + ((-[1+ 0 ]) * b)) + ((-[1+ 0 ]) * c)) + d) + f) + g) + ((+ 2) * h)))) + (((((((((-[1+ 1 ]) * a) + ((-[1+ 1 ]) * b)) + ((-[1+ 0 ]) * c)) + d) + e) + f) + g) + ((+ 3) * h))) + ((-[1+ 0 ]) * (((((((((-[1+ 0 ]) * a) + ((-[1+ 1 ]) * b)) + ((-[1+ 0 ]) * c)) + d) + e) + f) + g) + ((+ 2) * h)))) + ((-[1+ 0 ]) * ((((((-[1+ 0 ]) * a) + ((-[1+ 0 ]) * b)) + f) + g) + h))) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + g) + h))) + ((-[1+ 1 ]) * (((((((-[1+ 0 ]) * a) + ((-[1+ 0 ]) * b)) + ((-[1+ 0 ]) * c)) + d) + f) + ((+ 2) * h))))
twistRefine1 a b c d e f g h = solve 8 (λ a b c d e f g h → (((((((con (-[1+ 0 ]) :* ((((con (+ 2) :* a) :+ b) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* h))) :+ (con (-[1+ 0 ]) :* ((((((a :+ (con (+ 3) :* b)) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h)))) :+ (con (-[1+ 0 ]) :* ((((((((con (+ 2) :* a) :+ (con (+ 2) :* b)) :+ (con (+ 3) :* c)) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 2 ]) :* h)))) :+ (((((((a :+ (con (+ 2) :* b)) :+ c) :+ d) :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h))) :+ ((((a :+ b) :+ f) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h))) :+ ((b :+ g) :+ (con (-[1+ 0 ]) :* h))) :+ (con (+ 2) :* ((((a :+ b) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* f)))) := (((((((((con (-[1+ 0 ]) :* b) :+ f) :+ h) :+ (con (+ 3) :* (((((((con (-[1+ 0 ]) :* a) :+ (con (-[1+ 0 ]) :* b)) :+ (con (-[1+ 0 ]) :* c)) :+ d) :+ f) :+ g) :+ (con (+ 2) :* h)))) :+ ((((((((con (-[1+ 1 ]) :* a) :+ (con (-[1+ 1 ]) :* b)) :+ (con (-[1+ 0 ]) :* c)) :+ d) :+ e) :+ f) :+ g) :+ (con (+ 3) :* h))) :+ (con (-[1+ 0 ]) :* ((((((((con (-[1+ 0 ]) :* a) :+ (con (-[1+ 1 ]) :* b)) :+ (con (-[1+ 0 ]) :* c)) :+ d) :+ e) :+ f) :+ g) :+ (con (+ 2) :* h)))) :+ (con (-[1+ 0 ]) :* (((((con (-[1+ 0 ]) :* a) :+ (con (-[1+ 0 ]) :* b)) :+ f) :+ g) :+ h))) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ g) :+ h))) :+ (con (-[1+ 1 ]) :* ((((((con (-[1+ 0 ]) :* a) :+ (con (-[1+ 0 ]) :* b)) :+ (con (-[1+ 0 ]) :* c)) :+ d) :+ f) :+ (con (+ 2) :* h))))) refl a b c d e f g h

twistRefine2 : ∀ (a b c d e f g h : ℤ) → (((((((((-[1+ 1 ]) * (((((+ 2) * a) + b) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * h))) + ((-[1+ 1 ]) * ((((((a + ((+ 3) * b)) + c) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h)))) + ((-[1+ 0 ]) * (((((((((+ 2) * a) + ((+ 2) * b)) + ((+ 3) * c)) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 2 ]) * h)))) + (((((((a + ((+ 2) * b)) + c) + d) + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h))) + ((((((a + b) + c) + e) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h))) + ((((a + b) + f) + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h))) + ((b + g) + ((-[1+ 0 ]) * h))) + ((+ 3) * ((((a + b) + c) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * f)))) ≡ (((((((((+ 2) * ((((-[1+ 0 ]) * b) + f) + h)) + ((+ 2) * ((((((((-[1+ 0 ]) * a) + ((-[1+ 0 ]) * b)) + ((-[1+ 0 ]) * c)) + d) + f) + g) + ((+ 2) * h)))) + ((+ 3) * (((((((((-[1+ 1 ]) * a) + ((-[1+ 1 ]) * b)) + ((-[1+ 0 ]) * c)) + d) + e) + f) + g) + ((+ 3) * h)))) + ((-[1+ 0 ]) * (((((((((-[1+ 0 ]) * a) + ((-[1+ 1 ]) * b)) + ((-[1+ 0 ]) * c)) + d) + e) + f) + g) + ((+ 2) * h)))) + ((-[1+ 0 ]) * ((((((((-[1+ 0 ]) * a) + ((-[1+ 0 ]) * b)) + ((-[1+ 0 ]) * c)) + e) + f) + g) + ((+ 2) * h)))) + ((-[1+ 0 ]) * ((((((-[1+ 0 ]) * a) + ((-[1+ 0 ]) * b)) + f) + g) + h))) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + g) + h))) + ((-[1+ 2 ]) * (((((((-[1+ 0 ]) * a) + ((-[1+ 0 ]) * b)) + ((-[1+ 0 ]) * c)) + d) + f) + ((+ 2) * h))))
twistRefine2 a b c d e f g h = solve 8 (λ a b c d e f g h → ((((((((con (-[1+ 1 ]) :* ((((con (+ 2) :* a) :+ b) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* h))) :+ (con (-[1+ 1 ]) :* ((((((a :+ (con (+ 3) :* b)) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h)))) :+ (con (-[1+ 0 ]) :* ((((((((con (+ 2) :* a) :+ (con (+ 2) :* b)) :+ (con (+ 3) :* c)) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 2 ]) :* h)))) :+ (((((((a :+ (con (+ 2) :* b)) :+ c) :+ d) :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h))) :+ ((((((a :+ b) :+ c) :+ e) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h))) :+ ((((a :+ b) :+ f) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h))) :+ ((b :+ g) :+ (con (-[1+ 0 ]) :* h))) :+ (con (+ 3) :* ((((a :+ b) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* f)))) := ((((((((con (+ 2) :* (((con (-[1+ 0 ]) :* b) :+ f) :+ h)) :+ (con (+ 2) :* (((((((con (-[1+ 0 ]) :* a) :+ (con (-[1+ 0 ]) :* b)) :+ (con (-[1+ 0 ]) :* c)) :+ d) :+ f) :+ g) :+ (con (+ 2) :* h)))) :+ (con (+ 3) :* ((((((((con (-[1+ 1 ]) :* a) :+ (con (-[1+ 1 ]) :* b)) :+ (con (-[1+ 0 ]) :* c)) :+ d) :+ e) :+ f) :+ g) :+ (con (+ 3) :* h)))) :+ (con (-[1+ 0 ]) :* ((((((((con (-[1+ 0 ]) :* a) :+ (con (-[1+ 1 ]) :* b)) :+ (con (-[1+ 0 ]) :* c)) :+ d) :+ e) :+ f) :+ g) :+ (con (+ 2) :* h)))) :+ (con (-[1+ 0 ]) :* (((((((con (-[1+ 0 ]) :* a) :+ (con (-[1+ 0 ]) :* b)) :+ (con (-[1+ 0 ]) :* c)) :+ e) :+ f) :+ g) :+ (con (+ 2) :* h)))) :+ (con (-[1+ 0 ]) :* (((((con (-[1+ 0 ]) :* a) :+ (con (-[1+ 0 ]) :* b)) :+ f) :+ g) :+ h))) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ g) :+ h))) :+ (con (-[1+ 2 ]) :* ((((((con (-[1+ 0 ]) :* a) :+ (con (-[1+ 0 ]) :* b)) :+ (con (-[1+ 0 ]) :* c)) :+ d) :+ f) :+ (con (+ 2) :* h))))) refl a b c d e f g h

twistRefine3 : ∀ (a b c d e f g h : ℤ) → (((((((((-[1+ 0 ]) * (((((+ 2) * a) + b) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * h))) + ((-[1+ 1 ]) * ((((((a + ((+ 3) * b)) + c) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h)))) + ((-[1+ 0 ]) * (((((((((+ 2) * a) + ((+ 2) * b)) + ((+ 3) * c)) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 2 ]) * h)))) + (((((((a + ((+ 2) * b)) + c) + d) + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h))) + ((((((a + b) + c) + e) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h))) + ((((a + b) + f) + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h))) + ((b + g) + ((-[1+ 0 ]) * h))) + ((+ 2) * ((((a + b) + c) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * f)))) ≡ (((((((((((-[1+ 0 ]) * b) + f) + h) + ((+ 2) * ((((((((-[1+ 0 ]) * a) + ((-[1+ 0 ]) * b)) + ((-[1+ 0 ]) * c)) + d) + f) + g) + ((+ 2) * h)))) + (((((((((-[1+ 1 ]) * a) + ((-[1+ 1 ]) * b)) + ((-[1+ 0 ]) * c)) + d) + e) + f) + g) + ((+ 3) * h))) + (((((((((-[1+ 0 ]) * a) + ((-[1+ 1 ]) * b)) + ((-[1+ 0 ]) * c)) + d) + e) + f) + g) + ((+ 2) * h))) + ((-[1+ 0 ]) * ((((((((-[1+ 0 ]) * a) + ((-[1+ 0 ]) * b)) + ((-[1+ 0 ]) * c)) + e) + f) + g) + ((+ 2) * h)))) + ((-[1+ 0 ]) * ((((((-[1+ 0 ]) * a) + ((-[1+ 0 ]) * b)) + f) + g) + h))) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + g) + h))) + ((-[1+ 1 ]) * (((((((-[1+ 0 ]) * a) + ((-[1+ 0 ]) * b)) + ((-[1+ 0 ]) * c)) + d) + f) + ((+ 2) * h))))
twistRefine3 a b c d e f g h = solve 8 (λ a b c d e f g h → ((((((((con (-[1+ 0 ]) :* ((((con (+ 2) :* a) :+ b) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* h))) :+ (con (-[1+ 1 ]) :* ((((((a :+ (con (+ 3) :* b)) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h)))) :+ (con (-[1+ 0 ]) :* ((((((((con (+ 2) :* a) :+ (con (+ 2) :* b)) :+ (con (+ 3) :* c)) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 2 ]) :* h)))) :+ (((((((a :+ (con (+ 2) :* b)) :+ c) :+ d) :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h))) :+ ((((((a :+ b) :+ c) :+ e) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h))) :+ ((((a :+ b) :+ f) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h))) :+ ((b :+ g) :+ (con (-[1+ 0 ]) :* h))) :+ (con (+ 2) :* ((((a :+ b) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* f)))) := ((((((((((con (-[1+ 0 ]) :* b) :+ f) :+ h) :+ (con (+ 2) :* (((((((con (-[1+ 0 ]) :* a) :+ (con (-[1+ 0 ]) :* b)) :+ (con (-[1+ 0 ]) :* c)) :+ d) :+ f) :+ g) :+ (con (+ 2) :* h)))) :+ ((((((((con (-[1+ 1 ]) :* a) :+ (con (-[1+ 1 ]) :* b)) :+ (con (-[1+ 0 ]) :* c)) :+ d) :+ e) :+ f) :+ g) :+ (con (+ 3) :* h))) :+ ((((((((con (-[1+ 0 ]) :* a) :+ (con (-[1+ 1 ]) :* b)) :+ (con (-[1+ 0 ]) :* c)) :+ d) :+ e) :+ f) :+ g) :+ (con (+ 2) :* h))) :+ (con (-[1+ 0 ]) :* (((((((con (-[1+ 0 ]) :* a) :+ (con (-[1+ 0 ]) :* b)) :+ (con (-[1+ 0 ]) :* c)) :+ e) :+ f) :+ g) :+ (con (+ 2) :* h)))) :+ (con (-[1+ 0 ]) :* (((((con (-[1+ 0 ]) :* a) :+ (con (-[1+ 0 ]) :* b)) :+ f) :+ g) :+ h))) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ g) :+ h))) :+ (con (-[1+ 1 ]) :* ((((((con (-[1+ 0 ]) :* a) :+ (con (-[1+ 0 ]) :* b)) :+ (con (-[1+ 0 ]) :* c)) :+ d) :+ f) :+ (con (+ 2) :* h))))) refl a b c d e f g h

twistRefine4 : ∀ (a b c d e f g h : ℤ) → ((((((((-[1+ 0 ]) * (((((+ 2) * a) + b) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * h))) + ((-[1+ 0 ]) * ((((((a + ((+ 3) * b)) + c) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h)))) + ((-[1+ 0 ]) * (((((((((+ 2) * a) + ((+ 2) * b)) + ((+ 3) * c)) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 2 ]) * h)))) + ((((((a + b) + c) + e) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h))) + ((((a + b) + f) + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h))) + ((b + g) + ((-[1+ 0 ]) * h))) + ((+ 2) * ((((a + b) + c) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * f)))) ≡ ((((((((((-[1+ 0 ]) * b) + f) + h) + ((((((((-[1+ 0 ]) * a) + ((-[1+ 0 ]) * b)) + ((-[1+ 0 ]) * c)) + d) + f) + g) + ((+ 2) * h))) + (((((((((-[1+ 1 ]) * a) + ((-[1+ 1 ]) * b)) + ((-[1+ 0 ]) * c)) + d) + e) + f) + g) + ((+ 3) * h))) + ((((((((-[1+ 0 ]) * a) + ((-[1+ 0 ]) * b)) + ((-[1+ 0 ]) * c)) + e) + f) + g) + ((+ 2) * h))) + ((-[1+ 0 ]) * ((((((-[1+ 0 ]) * a) + ((-[1+ 0 ]) * b)) + f) + g) + h))) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + g) + h))) + ((-[1+ 1 ]) * (((((((-[1+ 0 ]) * a) + ((-[1+ 0 ]) * b)) + ((-[1+ 0 ]) * c)) + d) + f) + ((+ 2) * h))))
twistRefine4 a b c d e f g h = solve 8 (λ a b c d e f g h → (((((((con (-[1+ 0 ]) :* ((((con (+ 2) :* a) :+ b) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* h))) :+ (con (-[1+ 0 ]) :* ((((((a :+ (con (+ 3) :* b)) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h)))) :+ (con (-[1+ 0 ]) :* ((((((((con (+ 2) :* a) :+ (con (+ 2) :* b)) :+ (con (+ 3) :* c)) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 2 ]) :* h)))) :+ ((((((a :+ b) :+ c) :+ e) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h))) :+ ((((a :+ b) :+ f) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h))) :+ ((b :+ g) :+ (con (-[1+ 0 ]) :* h))) :+ (con (+ 2) :* ((((a :+ b) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* f)))) := (((((((((con (-[1+ 0 ]) :* b) :+ f) :+ h) :+ (((((((con (-[1+ 0 ]) :* a) :+ (con (-[1+ 0 ]) :* b)) :+ (con (-[1+ 0 ]) :* c)) :+ d) :+ f) :+ g) :+ (con (+ 2) :* h))) :+ ((((((((con (-[1+ 1 ]) :* a) :+ (con (-[1+ 1 ]) :* b)) :+ (con (-[1+ 0 ]) :* c)) :+ d) :+ e) :+ f) :+ g) :+ (con (+ 3) :* h))) :+ (((((((con (-[1+ 0 ]) :* a) :+ (con (-[1+ 0 ]) :* b)) :+ (con (-[1+ 0 ]) :* c)) :+ e) :+ f) :+ g) :+ (con (+ 2) :* h))) :+ (con (-[1+ 0 ]) :* (((((con (-[1+ 0 ]) :* a) :+ (con (-[1+ 0 ]) :* b)) :+ f) :+ g) :+ h))) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ g) :+ h))) :+ (con (-[1+ 1 ]) :* ((((((con (-[1+ 0 ]) :* a) :+ (con (-[1+ 0 ]) :* b)) :+ (con (-[1+ 0 ]) :* c)) :+ d) :+ f) :+ (con (+ 2) :* h))))) refl a b c d e f g h

twistRefine5 : ∀ (a b c d e f g h : ℤ) → ((((((-[1+ 0 ]) * (((((+ 2) * a) + b) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * h))) + ((-[1+ 0 ]) * ((((((a + ((+ 3) * b)) + c) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h)))) + ((((a + b) + f) + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h))) + ((b + g) + ((-[1+ 0 ]) * h))) + ((((a + b) + c) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * f))) ≡ ((((((((-[1+ 0 ]) * b) + f) + h) + ((((((((-[1+ 0 ]) * a) + ((-[1+ 0 ]) * b)) + ((-[1+ 0 ]) * c)) + d) + f) + g) + ((+ 2) * h))) + ((((((-[1+ 0 ]) * a) + ((-[1+ 0 ]) * b)) + f) + g) + h)) + ((-[1+ 0 ]) * ((((-[1+ 0 ]) * b) + g) + h))) + ((-[1+ 0 ]) * (((((((-[1+ 0 ]) * a) + ((-[1+ 0 ]) * b)) + ((-[1+ 0 ]) * c)) + d) + f) + ((+ 2) * h))))
twistRefine5 a b c d e f g h = solve 8 (λ a b c d e f g h → (((((con (-[1+ 0 ]) :* ((((con (+ 2) :* a) :+ b) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* h))) :+ (con (-[1+ 0 ]) :* ((((((a :+ (con (+ 3) :* b)) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h)))) :+ ((((a :+ b) :+ f) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h))) :+ ((b :+ g) :+ (con (-[1+ 0 ]) :* h))) :+ ((((a :+ b) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* f))) := (((((((con (-[1+ 0 ]) :* b) :+ f) :+ h) :+ (((((((con (-[1+ 0 ]) :* a) :+ (con (-[1+ 0 ]) :* b)) :+ (con (-[1+ 0 ]) :* c)) :+ d) :+ f) :+ g) :+ (con (+ 2) :* h))) :+ (((((con (-[1+ 0 ]) :* a) :+ (con (-[1+ 0 ]) :* b)) :+ f) :+ g) :+ h)) :+ (con (-[1+ 0 ]) :* (((con (-[1+ 0 ]) :* b) :+ g) :+ h))) :+ (con (-[1+ 0 ]) :* ((((((con (-[1+ 0 ]) :* a) :+ (con (-[1+ 0 ]) :* b)) :+ (con (-[1+ 0 ]) :* c)) :+ d) :+ f) :+ (con (+ 2) :* h))))) refl a b c d e f g h

twistRefine6 : ∀ (a b c d e f g h : ℤ) → ((((-[1+ 0 ]) * ((((((a + ((+ 3) * b)) + c) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h))) + ((b + g) + ((-[1+ 0 ]) * h))) + ((((a + b) + c) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * f))) ≡ ((((((((((-[1+ 0 ]) * a) + ((-[1+ 0 ]) * b)) + ((-[1+ 0 ]) * c)) + d) + f) + g) + ((+ 2) * h)) + ((((-[1+ 0 ]) * b) + g) + h)) + ((-[1+ 0 ]) * (((((((-[1+ 0 ]) * a) + ((-[1+ 0 ]) * b)) + ((-[1+ 0 ]) * c)) + d) + f) + ((+ 2) * h))))
twistRefine6 a b c d e f g h = solve 8 (λ a b c d e f g h → (((con (-[1+ 0 ]) :* ((((((a :+ (con (+ 3) :* b)) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h))) :+ ((b :+ g) :+ (con (-[1+ 0 ]) :* h))) :+ ((((a :+ b) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* f))) := (((((((((con (-[1+ 0 ]) :* a) :+ (con (-[1+ 0 ]) :* b)) :+ (con (-[1+ 0 ]) :* c)) :+ d) :+ f) :+ g) :+ (con (+ 2) :* h)) :+ (((con (-[1+ 0 ]) :* b) :+ g) :+ h)) :+ (con (-[1+ 0 ]) :* ((((((con (-[1+ 0 ]) :* a) :+ (con (-[1+ 0 ]) :* b)) :+ (con (-[1+ 0 ]) :* c)) :+ d) :+ f) :+ (con (+ 2) :* h))))) refl a b c d e f g h

twistRefine7 : ∀ (a b c d e f g h : ℤ) → (((((((-[1+ 0 ]) * (((((+ 2) * a) + b) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * h))) + ((-[1+ 0 ]) * ((((((a + ((+ 3) * b)) + c) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h)))) + ((-[1+ 0 ]) * (((((((((+ 2) * a) + ((+ 2) * b)) + ((+ 3) * c)) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 2 ]) * h)))) + (((((((a + ((+ 2) * b)) + c) + d) + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h))) + ((((a + b) + f) + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h))) + ((+ 2) * ((((a + b) + c) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * f)))) ≡ ((((((((-[1+ 0 ]) * b) + f) + h) + ((((((((-[1+ 0 ]) * a) + ((-[1+ 0 ]) * b)) + ((-[1+ 0 ]) * c)) + d) + f) + g) + ((+ 2) * h))) + (((((((((-[1+ 1 ]) * a) + ((-[1+ 1 ]) * b)) + ((-[1+ 0 ]) * c)) + d) + e) + f) + g) + ((+ 3) * h))) + ((-[1+ 0 ]) * (((((((((-[1+ 0 ]) * a) + ((-[1+ 1 ]) * b)) + ((-[1+ 0 ]) * c)) + d) + e) + f) + g) + ((+ 2) * h)))) + ((-[1+ 0 ]) * ((((((-[1+ 0 ]) * a) + ((-[1+ 0 ]) * b)) + f) + g) + h)))
twistRefine7 a b c d e f g h = solve 8 (λ a b c d e f g h → ((((((con (-[1+ 0 ]) :* ((((con (+ 2) :* a) :+ b) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* h))) :+ (con (-[1+ 0 ]) :* ((((((a :+ (con (+ 3) :* b)) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h)))) :+ (con (-[1+ 0 ]) :* ((((((((con (+ 2) :* a) :+ (con (+ 2) :* b)) :+ (con (+ 3) :* c)) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 2 ]) :* h)))) :+ (((((((a :+ (con (+ 2) :* b)) :+ c) :+ d) :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h))) :+ ((((a :+ b) :+ f) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h))) :+ (con (+ 2) :* ((((a :+ b) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* f)))) := (((((((con (-[1+ 0 ]) :* b) :+ f) :+ h) :+ (((((((con (-[1+ 0 ]) :* a) :+ (con (-[1+ 0 ]) :* b)) :+ (con (-[1+ 0 ]) :* c)) :+ d) :+ f) :+ g) :+ (con (+ 2) :* h))) :+ ((((((((con (-[1+ 1 ]) :* a) :+ (con (-[1+ 1 ]) :* b)) :+ (con (-[1+ 0 ]) :* c)) :+ d) :+ e) :+ f) :+ g) :+ (con (+ 3) :* h))) :+ (con (-[1+ 0 ]) :* ((((((((con (-[1+ 0 ]) :* a) :+ (con (-[1+ 1 ]) :* b)) :+ (con (-[1+ 0 ]) :* c)) :+ d) :+ e) :+ f) :+ g) :+ (con (+ 2) :* h)))) :+ (con (-[1+ 0 ]) :* (((((con (-[1+ 0 ]) :* a) :+ (con (-[1+ 0 ]) :* b)) :+ f) :+ g) :+ h)))) refl a b c d e f g h
twistRefine : (x : H.Lattice) → twistZ (E.refineZ x) ≡ E.refineZ (twistZ x)
twistRefine (v8 a b c d e f g h) = v8Cong
  (twistRefine0 a b c d e f g h)
  (twistRefine1 a b c d e f g h)
  (twistRefine2 a b c d e f g h)
  (twistRefine3 a b c d e f g h)
  (twistRefine4 a b c d e f g h)
  (twistRefine5 a b c d e f g h)
  (twistRefine6 a b c d e f g h)
  (twistRefine7 a b c d e f g h)
scaleZ : ℤ → H.Lattice → H.Lattice
scaleZ k (v8 a b c d e f g h) = v8 (k * a) (k * b) (k * c) (k * d) (k * e) (k * f) (k * g) (k * h)

refineSquare0 : ∀ (a b c d e f g h : ℤ) → (((((+ 2) * (((((+ 2) * a) + b) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * h))) + ((((((a + ((+ 3) * b)) + c) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h))) + ((-[1+ 0 ]) * ((((a + b) + f) + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h)))) + ((-[1+ 0 ]) * ((((a + b) + c) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * f)))) ≡ ((-[1+ 2 ]) * (((((-[1+ 0 ]) * a) + ((-[1+ 0 ]) * b)) + f) + h))
refineSquare0 a b c d e f g h = solve 8 (λ a b c d e f g h → ((((con (+ 2) :* ((((con (+ 2) :* a) :+ b) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* h))) :+ ((((((a :+ (con (+ 3) :* b)) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h))) :+ (con (-[1+ 0 ]) :* ((((a :+ b) :+ f) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h)))) :+ (con (-[1+ 0 ]) :* ((((a :+ b) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* f)))) := (con (-[1+ 2 ]) :* ((((con (-[1+ 0 ]) :* a) :+ (con (-[1+ 0 ]) :* b)) :+ f) :+ h))) refl a b c d e f g h

refineSquare1 : ∀ (a b c d e f g h : ℤ) → (((((((((((+ 2) * a) + b) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * h)) + ((+ 3) * ((((((a + ((+ 3) * b)) + c) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h)))) + (((((((((+ 2) * a) + ((+ 2) * b)) + ((+ 3) * c)) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 2 ]) * h))) + ((-[1+ 0 ]) * (((((((a + ((+ 2) * b)) + c) + d) + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h)))) + ((-[1+ 0 ]) * ((((a + b) + f) + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h)))) + ((-[1+ 0 ]) * ((b + g) + ((-[1+ 0 ]) * h)))) + ((-[1+ 1 ]) * ((((a + b) + c) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * f)))) ≡ ((-[1+ 2 ]) * ((((((((-[1+ 0 ]) * a) + ((-[1+ 1 ]) * b)) + ((-[1+ 0 ]) * c)) + d) + f) + g) + ((+ 2) * h)))
refineSquare1 a b c d e f g h = solve 8 (λ a b c d e f g h → ((((((((((con (+ 2) :* a) :+ b) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* h)) :+ (con (+ 3) :* ((((((a :+ (con (+ 3) :* b)) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h)))) :+ ((((((((con (+ 2) :* a) :+ (con (+ 2) :* b)) :+ (con (+ 3) :* c)) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 2 ]) :* h))) :+ (con (-[1+ 0 ]) :* (((((((a :+ (con (+ 2) :* b)) :+ c) :+ d) :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h)))) :+ (con (-[1+ 0 ]) :* ((((a :+ b) :+ f) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h)))) :+ (con (-[1+ 0 ]) :* ((b :+ g) :+ (con (-[1+ 0 ]) :* h)))) :+ (con (-[1+ 1 ]) :* ((((a :+ b) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* f)))) := (con (-[1+ 2 ]) :* (((((((con (-[1+ 0 ]) :* a) :+ (con (-[1+ 1 ]) :* b)) :+ (con (-[1+ 0 ]) :* c)) :+ d) :+ f) :+ g) :+ (con (+ 2) :* h)))) refl a b c d e f g h

refineSquare2 : ∀ (a b c d e f g h : ℤ) → (((((((((+ 2) * (((((+ 2) * a) + b) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * h))) + ((+ 2) * ((((((a + ((+ 3) * b)) + c) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h)))) + ((+ 3) * (((((((((+ 2) * a) + ((+ 2) * b)) + ((+ 3) * c)) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 2 ]) * h)))) + ((-[1+ 0 ]) * (((((((a + ((+ 2) * b)) + c) + d) + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h)))) + ((-[1+ 0 ]) * ((((((a + b) + c) + e) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h)))) + ((-[1+ 0 ]) * ((((a + b) + f) + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h)))) + ((-[1+ 0 ]) * ((b + g) + ((-[1+ 0 ]) * h)))) + ((-[1+ 2 ]) * ((((a + b) + c) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * f)))) ≡ ((-[1+ 2 ]) * (((((((((-[1+ 1 ]) * a) + ((-[1+ 1 ]) * b)) + ((-[1+ 1 ]) * c)) + d) + e) + f) + g) + ((+ 3) * h)))
refineSquare2 a b c d e f g h = solve 8 (λ a b c d e f g h → ((((((((con (+ 2) :* ((((con (+ 2) :* a) :+ b) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* h))) :+ (con (+ 2) :* ((((((a :+ (con (+ 3) :* b)) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h)))) :+ (con (+ 3) :* ((((((((con (+ 2) :* a) :+ (con (+ 2) :* b)) :+ (con (+ 3) :* c)) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 2 ]) :* h)))) :+ (con (-[1+ 0 ]) :* (((((((a :+ (con (+ 2) :* b)) :+ c) :+ d) :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h)))) :+ (con (-[1+ 0 ]) :* ((((((a :+ b) :+ c) :+ e) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h)))) :+ (con (-[1+ 0 ]) :* ((((a :+ b) :+ f) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h)))) :+ (con (-[1+ 0 ]) :* ((b :+ g) :+ (con (-[1+ 0 ]) :* h)))) :+ (con (-[1+ 2 ]) :* ((((a :+ b) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* f)))) := (con (-[1+ 2 ]) :* ((((((((con (-[1+ 1 ]) :* a) :+ (con (-[1+ 1 ]) :* b)) :+ (con (-[1+ 1 ]) :* c)) :+ d) :+ e) :+ f) :+ g) :+ (con (+ 3) :* h)))) refl a b c d e f g h

refineSquare3 : ∀ (a b c d e f g h : ℤ) → ((((((((((((+ 2) * a) + b) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * h)) + ((+ 2) * ((((((a + ((+ 3) * b)) + c) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h)))) + (((((((((+ 2) * a) + ((+ 2) * b)) + ((+ 3) * c)) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 2 ]) * h))) + (((((((a + ((+ 2) * b)) + c) + d) + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h))) + ((-[1+ 0 ]) * ((((((a + b) + c) + e) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h)))) + ((-[1+ 0 ]) * ((((a + b) + f) + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h)))) + ((-[1+ 0 ]) * ((b + g) + ((-[1+ 0 ]) * h)))) + ((-[1+ 1 ]) * ((((a + b) + c) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * f)))) ≡ ((-[1+ 2 ]) * ((((((((-[1+ 0 ]) * a) + ((-[1+ 1 ]) * b)) + ((-[1+ 0 ]) * c)) + e) + f) + g) + ((+ 2) * h)))
refineSquare3 a b c d e f g h = solve 8 (λ a b c d e f g h → (((((((((((con (+ 2) :* a) :+ b) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* h)) :+ (con (+ 2) :* ((((((a :+ (con (+ 3) :* b)) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h)))) :+ ((((((((con (+ 2) :* a) :+ (con (+ 2) :* b)) :+ (con (+ 3) :* c)) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 2 ]) :* h))) :+ (((((((a :+ (con (+ 2) :* b)) :+ c) :+ d) :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h))) :+ (con (-[1+ 0 ]) :* ((((((a :+ b) :+ c) :+ e) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h)))) :+ (con (-[1+ 0 ]) :* ((((a :+ b) :+ f) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h)))) :+ (con (-[1+ 0 ]) :* ((b :+ g) :+ (con (-[1+ 0 ]) :* h)))) :+ (con (-[1+ 1 ]) :* ((((a :+ b) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* f)))) := (con (-[1+ 2 ]) :* (((((((con (-[1+ 0 ]) :* a) :+ (con (-[1+ 1 ]) :* b)) :+ (con (-[1+ 0 ]) :* c)) :+ e) :+ f) :+ g) :+ (con (+ 2) :* h)))) refl a b c d e f g h

refineSquare4 : ∀ (a b c d e f g h : ℤ) → (((((((((((+ 2) * a) + b) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * h)) + ((((((a + ((+ 3) * b)) + c) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h))) + (((((((((+ 2) * a) + ((+ 2) * b)) + ((+ 3) * c)) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 2 ]) * h))) + ((((((a + b) + c) + e) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h))) + ((-[1+ 0 ]) * ((((a + b) + f) + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h)))) + ((-[1+ 0 ]) * ((b + g) + ((-[1+ 0 ]) * h)))) + ((-[1+ 1 ]) * ((((a + b) + c) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * f)))) ≡ ((-[1+ 2 ]) * (((((((-[1+ 0 ]) * a) + ((-[1+ 0 ]) * b)) + ((-[1+ 0 ]) * c)) + f) + g) + ((+ 2) * h)))
refineSquare4 a b c d e f g h = solve 8 (λ a b c d e f g h → ((((((((((con (+ 2) :* a) :+ b) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* h)) :+ ((((((a :+ (con (+ 3) :* b)) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h))) :+ ((((((((con (+ 2) :* a) :+ (con (+ 2) :* b)) :+ (con (+ 3) :* c)) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 2 ]) :* h))) :+ ((((((a :+ b) :+ c) :+ e) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h))) :+ (con (-[1+ 0 ]) :* ((((a :+ b) :+ f) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h)))) :+ (con (-[1+ 0 ]) :* ((b :+ g) :+ (con (-[1+ 0 ]) :* h)))) :+ (con (-[1+ 1 ]) :* ((((a :+ b) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* f)))) := (con (-[1+ 2 ]) :* ((((((con (-[1+ 0 ]) :* a) :+ (con (-[1+ 0 ]) :* b)) :+ (con (-[1+ 0 ]) :* c)) :+ f) :+ g) :+ (con (+ 2) :* h)))) refl a b c d e f g h

refineSquare5 : ∀ (a b c d e f g h : ℤ) → (((((((((+ 2) * a) + b) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * h)) + ((((((a + ((+ 3) * b)) + c) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h))) + ((((a + b) + f) + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h))) + ((-[1+ 0 ]) * ((b + g) + ((-[1+ 0 ]) * h)))) + ((-[1+ 0 ]) * ((((a + b) + c) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * f)))) ≡ ((-[1+ 2 ]) * (((((-[1+ 0 ]) * a) + ((-[1+ 0 ]) * b)) + g) + h))
refineSquare5 a b c d e f g h = solve 8 (λ a b c d e f g h → ((((((((con (+ 2) :* a) :+ b) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* h)) :+ ((((((a :+ (con (+ 3) :* b)) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h))) :+ ((((a :+ b) :+ f) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h))) :+ (con (-[1+ 0 ]) :* ((b :+ g) :+ (con (-[1+ 0 ]) :* h)))) :+ (con (-[1+ 0 ]) :* ((((a :+ b) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* f)))) := (con (-[1+ 2 ]) :* ((((con (-[1+ 0 ]) :* a) :+ (con (-[1+ 0 ]) :* b)) :+ g) :+ h))) refl a b c d e f g h

refineSquare6 : ∀ (a b c d e f g h : ℤ) → ((((((((a + ((+ 3) * b)) + c) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h)) + ((b + g) + ((-[1+ 0 ]) * h))) + ((-[1+ 0 ]) * ((((a + b) + c) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * f)))) ≡ ((-[1+ 2 ]) * (((-[1+ 0 ]) * b) + h))
refineSquare6 a b c d e f g h = solve 8 (λ a b c d e f g h → ((((((((a :+ (con (+ 3) :* b)) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h)) :+ ((b :+ g) :+ (con (-[1+ 0 ]) :* h))) :+ (con (-[1+ 0 ]) :* ((((a :+ b) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* f)))) := (con (-[1+ 2 ]) :* ((con (-[1+ 0 ]) :* b) :+ h))) refl a b c d e f g h

refineSquare7 : ∀ (a b c d e f g h : ℤ) → (((((((((+ 2) * a) + b) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * h)) + ((((((a + ((+ 3) * b)) + c) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h))) + (((((((((+ 2) * a) + ((+ 2) * b)) + ((+ 3) * c)) + ((-[1+ 0 ]) * d)) + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 2 ]) * h))) + ((-[1+ 0 ]) * (((((((a + ((+ 2) * b)) + c) + d) + ((-[1+ 0 ]) * e)) + ((-[1+ 0 ]) * f)) + ((-[1+ 0 ]) * g)) + ((-[1+ 1 ]) * h)))) + ((-[1+ 0 ]) * ((((a + b) + f) + ((-[1+ 0 ]) * g)) + ((-[1+ 0 ]) * h)))) ≡ ((-[1+ 2 ]) * (((((((-[1+ 0 ]) * a) + ((-[1+ 0 ]) * b)) + ((-[1+ 0 ]) * c)) + d) + f) + h))
refineSquare7 a b c d e f g h = solve 8 (λ a b c d e f g h → ((((((((con (+ 2) :* a) :+ b) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* h)) :+ ((((((a :+ (con (+ 3) :* b)) :+ c) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h))) :+ ((((((((con (+ 2) :* a) :+ (con (+ 2) :* b)) :+ (con (+ 3) :* c)) :+ (con (-[1+ 0 ]) :* d)) :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 2 ]) :* h))) :+ (con (-[1+ 0 ]) :* (((((((a :+ (con (+ 2) :* b)) :+ c) :+ d) :+ (con (-[1+ 0 ]) :* e)) :+ (con (-[1+ 0 ]) :* f)) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 1 ]) :* h)))) :+ (con (-[1+ 0 ]) :* ((((a :+ b) :+ f) :+ (con (-[1+ 0 ]) :* g)) :+ (con (-[1+ 0 ]) :* h)))) := (con (-[1+ 2 ]) :* ((((((con (-[1+ 0 ]) :* a) :+ (con (-[1+ 0 ]) :* b)) :+ (con (-[1+ 0 ]) :* c)) :+ d) :+ f) :+ h))) refl a b c d e f g h
refineSquare : (x : H.Lattice) → E.refineZ (E.refineZ x) ≡ scaleZ (-[1+ 2 ]) (E.phaseZ x)
refineSquare (v8 a b c d e f g h) = v8Cong
  (refineSquare0 a b c d e f g h)
  (refineSquare1 a b c d e f g h)
  (refineSquare2 a b c d e f g h)
  (refineSquare3 a b c d e f g h)
  (refineSquare4 a b c d e f g h)
  (refineSquare5 a b c d e f g h)
  (refineSquare6 a b c d e f g h)
  (refineSquare7 a b c d e f g h)

actAdd : (a : Actor) (x y : H.Lattice) → act a (H.addZ x y) ≡ H.addZ (act a x) (act a y)
actAdd centralA = centralAAdd
actAdd centralB = centralBAdd
actAdd normalizer = normalizerAdd
actAdd inverseA = inverseAAdd
actAdd inverseB = inverseBAdd
actAdd inverseN = inverseNAdd

actRefine : (a : Actor) (x : H.Lattice) → act a (E.refineZ x) ≡ E.refineZ (twist a (act a x))
actRefine centralA = centralARefine
actRefine centralB = centralBRefine
actRefine normalizer = normalizerRefine
actRefine inverseA = inverseARefine
actRefine inverseB = inverseBRefine
actRefine inverseN = inverseNRefine

actInverse : (a : Actor) (x : H.Lattice) → act (inverse a) (act a x) ≡ x
actInverse centralA = centralAInverse
actInverse centralB = centralBInverse
actInverse normalizer = normalizerInverse
actInverse inverseA = inverseAInverse
actInverse inverseB = inverseBInverse
actInverse inverseN = inverseNInverse

twistCommute : (a : Actor) (x : H.Lattice) → twist a (E.refineZ x) ≡ E.refineZ (twist a x)
twistCommute centralA x = refl
twistCommute centralB x = refl
twistCommute normalizer x = twistRefine x
twistCommute inverseA x = refl
twistCommute inverseB x = refl
twistCommute inverseN x = twistRefine x

twistPower : Actor → Nat → H.Lattice → H.Lattice
twistPower a zero x = x
twistPower a (suc n) x = twist a (twistPower a n x)

twistPowerD : (a : Actor) (n : Nat) (x : H.Lattice) →
  twist a (H.powerD n x) ≡ H.powerD n (twist a x)
twistPowerD a zero x = refl
twistPowerD a (suc n) x = trans (twistCommute a (H.powerD n x))
  (cong E.refineZ (twistPowerD a n x))

-- Centralizers commute with D; normalizers have the indispensable unit twist.
actPowerD : (a : Actor) (n : Nat) (x : H.Lattice) →
  act a (H.powerD n x) ≡ H.powerD n (twistPower a n (act a x))
actPowerD a zero x = refl
actPowerD a (suc n) x = trans (actRefine a (H.powerD n x))
  (cong E.refineZ (trans (cong (twist a) (actPowerD a n x))
    (twistPowerD a n (twistPower a n (act a x)))))

-- This consumes the existing exact ideal witness rather than assuming descent.
descends : (a : Actor) (n : Nat) (x y : H.Lattice) →
  H.digits4 n x ≡ H.digits4 n y →
  H.digits4 n (act a x) ≡ H.digits4 n (act a y)
descends a n x y p = sym (trans
  (cong (H.digits4 n) (cong (act a) (sym (H.originalIdealWitness n x y p))))
  (trans (cong (H.digits4 n) (actAdd a x (H.powerD n z)))
    (trans (cong (λ q → H.digits4 n (H.addZ (act a x) q)) (actPowerD a n z))
      (H.originalIdealInvariant n (act a x) (twistPower a n (act a z))))))
  where
  z = H.fromPairs (H.tailWitness n x y)

reflects : (a : Actor) (n : Nat) (x y : H.Lattice) →
  H.digits4 n (act a x) ≡ H.digits4 n (act a y) →
  H.digits4 n x ≡ H.digits4 n y
reflects a n x y p = trans (cong (H.digits4 n) (sym (actInverse a x)))
  (trans (descends (inverse a) n (act a x) (act a y) p)
    (cong (H.digits4 n) (actInverse a y)))

-- Concrete section and action on the actual finite digit inventory.
zeroSection : ∀ {n} → H.Digits n → H.Lattice
zeroSection ds = H.encode4 (H.map4 (λ d → d , ((+ 0) , (+ 0))) ds)

digitsDecode : (n : Nat) (x : H.Lattice) →
  H.digits4 n x ≡ H.map4 proj₁ (H.decode4 n x)
digitsDecode n x with H.toPairs x
... | H.four a b c d = refl

sectionDigits : ∀ {n} (ds : H.Digits n) → H.digits4 n (zeroSection ds) ≡ ds
sectionDigits {n} ds = trans (digitsDecode n (zeroSection ds))
  (trans (cong (H.map4 proj₁) (H.decodeEncode4 (H.map4 (λ d → d , ((+ 0) , (+ 0))) ds)))
    (readWrite ds))
  where
  readWrite : ∀ (q : H.Digits n) → H.map4 proj₁ (H.map4 (λ d → d , ((+ 0) , (+ 0))) q) ≡ q
  readWrite (H.four a b c d) = refl

actDigits : (a : Actor) (n : Nat) → H.Digits n → H.Digits n
actDigits a n ds = H.digits4 n (act a (zeroSection ds))

actionSquare : (a : Actor) (n : Nat) (x : H.Lattice) →
  actDigits a n (H.digits4 n x) ≡ H.digits4 n (act a x)
actionSquare a n x = descends a n (zeroSection (H.digits4 n x)) x (sectionDigits (H.digits4 n x))

actionInverse : (a : Actor) (n : Nat) (ds : H.Digits n) →
  actDigits (inverse a) n (actDigits a n ds) ≡ ds
actionInverse a n ds = trans (actionSquare (inverse a) n (act a (zeroSection ds)))
  (trans (cong (H.digits4 n) (actInverse a (zeroSection ds))) (sectionDigits ds))
