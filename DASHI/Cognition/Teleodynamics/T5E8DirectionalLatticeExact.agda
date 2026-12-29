module DASHI.Cognition.Teleodynamics.T5E8DirectionalLatticeExact where

-- Johl Brown / DASHI: actual E8 Eisenstein module, residual reopening and
-- common arithmetic cube. Classical E8/Eisenstein/Fibonacci mathematics,
-- Basrak, Golden/von Eitzen and Aliaga-Rojas et al. retain source credit.
-- Generated from the original Coxeter donor, not a second root lattice.
-- Original directional proof owners are carried verbatim from PR #1567
-- 23f1febc3417751724c1a31cc2aa3d072459de8a. Source-written; not kernel run.

open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Product using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (cong; trans; sym)
import Data.Integer as Z
import Data.Integer.Tactic.RingSolver as ZRS
import Tactic.RingSolver.NonReflective as NR
import Data.Rational.Base as Q
import Data.Rational.Tactic.RingSolver as QRS
import DASHI.Biology.EisensteinNineRingInterferenceExact as E
import DASHI.Mathematics.CrossPollination.DirectionalMultisignResidualExact as Direction
import DASHI.Mathematics.CrossPollination.BasrakPolySignThreeExact as Source
import DASHI.Cognition.Teleodynamics.T5Antipodal5E8NativePhaseCubeExact as Cube

record V8 (A : Set) : Set where
  constructor v8
  field
    a₀ : A
    b₀ : A
    c₀ : A
    d₀ : A
    e₀ : A
    f₀ : A
    g₀ : A
    h₀ : A
open V8

v8Cong : ∀ {A : Set} {x y : V8 A} →
  a₀ x ≡ a₀ y →
  b₀ x ≡ b₀ y →
  c₀ x ≡ c₀ y →
  d₀ x ≡ d₀ y →
  e₀ x ≡ e₀ y →
  f₀ x ≡ f₀ y →
  g₀ x ≡ g₀ y →
  h₀ x ≡ h₀ y →
  x ≡ y
v8Cong {x = v8 a b c d e f g h} {y = v8 .a .b .c .d .e .f .g .h} refl refl refl refl refl refl refl refl = refl

module RingZ = NR ZRS.ring

encodeZ : V8 Z.ℤ → V8 Z.ℤ
encodeZ (v8 a b c d e f g h) = v8
  (Z._+_ a (Z._*_ (Z.- (Z.+ 1)) f))
  (Z._+_ (Z._*_ (Z.- (Z.+ 1)) f) g)
  (Z._+_ (Z._+_ b (Z._*_ (Z.- (Z.+ 1)) g)) (Z._*_ (Z.- (Z.+ 1)) h))
  (Z._*_ (Z.- (Z.+ 1)) g)
  (Z._+_ (Z._+_ c (Z._*_ (Z.- (Z.+ 1)) e)) (Z._*_ (Z.- (Z.+ 1)) h))
  (Z._+_ (Z._*_ (Z.- (Z.+ 1)) e) f)
  (Z._+_ (Z._+_ d (Z._*_ (Z.- (Z.+ 1)) e)) (Z._*_ (Z.- (Z.+ 1)) g))
  (Z._+_ (Z._*_ (Z.- (Z.+ 1)) e) h)

encodeQ : V8 Q.ℚ → V8 Q.ℚ
encodeQ (v8 a b c d e f g h) = v8
  (Q._+_ a (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) f))
  (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) f) g)
  (Q._+_ (Q._+_ b (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) g)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) h))
  (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) g)
  (Q._+_ (Q._+_ c (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) e)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) h))
  (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) e) f)
  (Q._+_ (Q._+_ d (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) e)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) g))
  (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) e) h)

decodeZ : V8 Z.ℤ → V8 Z.ℤ
decodeZ (v8 a b c d e f g h) = v8
  (Z._+_ (Z._+_ a (Z._*_ (Z.- (Z.+ 1)) b)) (Z._*_ (Z.- (Z.+ 1)) d))
  (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) b) c) (Z._*_ (Z.- (Z.+ 2)) d)) (Z._*_ (Z.- (Z.+ 1)) f)) h)
  (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 2)) b) (Z._*_ (Z.- (Z.+ 2)) d)) e) (Z._*_ (Z.- (Z.+ 2)) f)) h)
  (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) b) (Z._*_ (Z.- (Z.+ 2)) d)) (Z._*_ (Z.- (Z.+ 1)) f)) g)
  (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) b) (Z._*_ (Z.- (Z.+ 1)) d)) (Z._*_ (Z.- (Z.+ 1)) f))
  (Z._+_ (Z._*_ (Z.- (Z.+ 1)) b) (Z._*_ (Z.- (Z.+ 1)) d))
  (Z._*_ (Z.- (Z.+ 1)) d)
  (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) b) (Z._*_ (Z.- (Z.+ 1)) d)) (Z._*_ (Z.- (Z.+ 1)) f)) h)

decodeQ : V8 Q.ℚ → V8 Q.ℚ
decodeQ (v8 a b c d e f g h) = v8
  (Q._+_ (Q._+_ a (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) b)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) d))
  (Q._+_ (Q._+_ (Q._+_ (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) b) c) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 2) 1)) d)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) f)) h)
  (Q._+_ (Q._+_ (Q._+_ (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 2) 1)) b) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 2) 1)) d)) e) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 2) 1)) f)) h)
  (Q._+_ (Q._+_ (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) b) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 2) 1)) d)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) f)) g)
  (Q._+_ (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) b) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) d)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) f))
  (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) b) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) d))
  (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) d)
  (Q._+_ (Q._+_ (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) b) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) d)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) f)) h)

phaseZ : V8 Z.ℤ → V8 Z.ℤ
phaseZ (v8 a b c d e f g h) = v8
  (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 1)) b)) f) h)
  (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 2)) b)) (Z._*_ (Z.- (Z.+ 1)) c)) d) f) g) (Z._*_ (Z.+ 2) h))
  (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 2)) a) (Z._*_ (Z.- (Z.+ 2)) b)) (Z._*_ (Z.- (Z.+ 2)) c)) d) e) f) g) (Z._*_ (Z.+ 3) h))
  (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 2)) b)) (Z._*_ (Z.- (Z.+ 1)) c)) e) f) g) (Z._*_ (Z.+ 2) h))
  (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 1)) b)) (Z._*_ (Z.- (Z.+ 1)) c)) f) g) (Z._*_ (Z.+ 2) h))
  (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 1)) b)) g) h)
  (Z._+_ (Z._*_ (Z.- (Z.+ 1)) b) h)
  (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 1)) b)) (Z._*_ (Z.- (Z.+ 1)) c)) d) f) h)

phaseQ : V8 Q.ℚ → V8 Q.ℚ
phaseQ (v8 a b c d e f g h) = v8
  (Q._+_ (Q._+_ (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) a) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) b)) f) h)
  (Q._+_ (Q._+_ (Q._+_ (Q._+_ (Q._+_ (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) a) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 2) 1)) b)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) c)) d) f) g) (Q._*_ (Q._/_ (Z.+ 2) 1) h))
  (Q._+_ (Q._+_ (Q._+_ (Q._+_ (Q._+_ (Q._+_ (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 2) 1)) a) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 2) 1)) b)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 2) 1)) c)) d) e) f) g) (Q._*_ (Q._/_ (Z.+ 3) 1) h))
  (Q._+_ (Q._+_ (Q._+_ (Q._+_ (Q._+_ (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) a) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 2) 1)) b)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) c)) e) f) g) (Q._*_ (Q._/_ (Z.+ 2) 1) h))
  (Q._+_ (Q._+_ (Q._+_ (Q._+_ (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) a) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) b)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) c)) f) g) (Q._*_ (Q._/_ (Z.+ 2) 1) h))
  (Q._+_ (Q._+_ (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) a) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) b)) g) h)
  (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) b) h)
  (Q._+_ (Q._+_ (Q._+_ (Q._+_ (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) a) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) b)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) c)) d) f) h)

refineZ : V8 Z.ℤ → V8 Z.ℤ
refineZ (v8 a b c d e f g h) = v8
  (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.+ 2) a) b) (Z._*_ (Z.- (Z.+ 1)) f)) (Z._*_ (Z.- (Z.+ 1)) h))
  (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ a (Z._*_ (Z.+ 3) b)) c) (Z._*_ (Z.- (Z.+ 1)) d)) (Z._*_ (Z.- (Z.+ 1)) f)) (Z._*_ (Z.- (Z.+ 1)) g)) (Z._*_ (Z.- (Z.+ 2)) h))
  (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.+ 2) a) (Z._*_ (Z.+ 2) b)) (Z._*_ (Z.+ 3) c)) (Z._*_ (Z.- (Z.+ 1)) d)) (Z._*_ (Z.- (Z.+ 1)) e)) (Z._*_ (Z.- (Z.+ 1)) f)) (Z._*_ (Z.- (Z.+ 1)) g)) (Z._*_ (Z.- (Z.+ 3)) h))
  (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ a (Z._*_ (Z.+ 2) b)) c) d) (Z._*_ (Z.- (Z.+ 1)) e)) (Z._*_ (Z.- (Z.+ 1)) f)) (Z._*_ (Z.- (Z.+ 1)) g)) (Z._*_ (Z.- (Z.+ 2)) h))
  (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ a b) c) e) (Z._*_ (Z.- (Z.+ 1)) f)) (Z._*_ (Z.- (Z.+ 1)) g)) (Z._*_ (Z.- (Z.+ 2)) h))
  (Z._+_ (Z._+_ (Z._+_ (Z._+_ a b) f) (Z._*_ (Z.- (Z.+ 1)) g)) (Z._*_ (Z.- (Z.+ 1)) h))
  (Z._+_ (Z._+_ b g) (Z._*_ (Z.- (Z.+ 1)) h))
  (Z._+_ (Z._+_ (Z._+_ (Z._+_ a b) c) (Z._*_ (Z.- (Z.+ 1)) d)) (Z._*_ (Z.- (Z.+ 1)) f))

refineQ : V8 Q.ℚ → V8 Q.ℚ
refineQ (v8 a b c d e f g h) = v8
  (Q._+_ (Q._+_ (Q._+_ (Q._*_ (Q._/_ (Z.+ 2) 1) a) b) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) f)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) h))
  (Q._+_ (Q._+_ (Q._+_ (Q._+_ (Q._+_ (Q._+_ a (Q._*_ (Q._/_ (Z.+ 3) 1) b)) c) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) d)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) f)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) g)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 2) 1)) h))
  (Q._+_ (Q._+_ (Q._+_ (Q._+_ (Q._+_ (Q._+_ (Q._+_ (Q._*_ (Q._/_ (Z.+ 2) 1) a) (Q._*_ (Q._/_ (Z.+ 2) 1) b)) (Q._*_ (Q._/_ (Z.+ 3) 1) c)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) d)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) e)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) f)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) g)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 3) 1)) h))
  (Q._+_ (Q._+_ (Q._+_ (Q._+_ (Q._+_ (Q._+_ (Q._+_ a (Q._*_ (Q._/_ (Z.+ 2) 1) b)) c) d) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) e)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) f)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) g)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 2) 1)) h))
  (Q._+_ (Q._+_ (Q._+_ (Q._+_ (Q._+_ (Q._+_ a b) c) e) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) f)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) g)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 2) 1)) h))
  (Q._+_ (Q._+_ (Q._+_ (Q._+_ a b) f) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) g)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) h))
  (Q._+_ (Q._+_ b g) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) h))
  (Q._+_ (Q._+_ (Q._+_ (Q._+_ a b) c) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) d)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) f))

inflateZ : V8 Z.ℤ → V8 Z.ℤ
inflateZ (v8 a b c d e f g h) = v8
  (Z._+_ (Z._+_ a d) (Z._*_ (Z.- (Z.+ 1)) e))
  (Z._+_ (Z._+_ b d) (Z._*_ (Z.- (Z.+ 1)) f))
  (Z._+_ (Z._+_ c d) (Z._*_ (Z.- (Z.+ 1)) g))
  (Z._+_ d h)
  (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) d) h)
  (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) b) d) h)
  (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) c) d) h)
  d

inflateQ : V8 Q.ℚ → V8 Q.ℚ
inflateQ (v8 a b c d e f g h) = v8
  (Q._+_ (Q._+_ a d) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) e))
  (Q._+_ (Q._+_ b d) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) f))
  (Q._+_ (Q._+_ c d) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) g))
  (Q._+_ d h)
  (Q._+_ (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) a) d) h)
  (Q._+_ (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) b) d) h)
  (Q._+_ (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) c) d) h)
  d

phasePairsZ : V8 Z.ℤ → V8 Z.ℤ
phasePairsZ (v8 a b c d e f g h) = v8
  (Z._*_ (Z.- (Z.+ 1)) b)
  (Z._+_ a (Z._*_ (Z.- (Z.+ 1)) b))
  (Z._*_ (Z.- (Z.+ 1)) d)
  (Z._+_ c (Z._*_ (Z.- (Z.+ 1)) d))
  (Z._*_ (Z.- (Z.+ 1)) f)
  (Z._+_ e (Z._*_ (Z.- (Z.+ 1)) f))
  (Z._*_ (Z.- (Z.+ 1)) h)
  (Z._+_ g (Z._*_ (Z.- (Z.+ 1)) h))

phasePairsQ : V8 Q.ℚ → V8 Q.ℚ
phasePairsQ (v8 a b c d e f g h) = v8
  (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) b)
  (Q._+_ a (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) b))
  (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) d)
  (Q._+_ c (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) d))
  (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) f)
  (Q._+_ e (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) f))
  (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) h)
  (Q._+_ g (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) h))

decodeEncodeZ0 : ∀ (a b c d e f g h : Z.ℤ) → (Z._+_ (Z._+_ (Z._+_ a (Z._*_ (Z.- (Z.+ 1)) f)) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._*_ (Z.- (Z.+ 1)) f) g))) (Z._*_ (Z.- (Z.+ 1)) (Z._*_ (Z.- (Z.+ 1)) g))) ≡ a
decodeEncodeZ0 a b c d e f g h = let open RingZ using (Κ; _⊕_; _⊗_; solve) in
  solve 8 (λ a b c d e f g h → (((a ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ (((Κ (Z.- (Z.+ 1))) ⊗ f) ⊕ g))) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ ((Κ (Z.- (Z.+ 1))) ⊗ g))) , a) refl a b c d e f g h

decodeEncodeZ1 : ∀ (a b c d e f g h : Z.ℤ) → (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._*_ (Z.- (Z.+ 1)) f) g)) (Z._+_ (Z._+_ b (Z._*_ (Z.- (Z.+ 1)) g)) (Z._*_ (Z.- (Z.+ 1)) h))) (Z._*_ (Z.- (Z.+ 2)) (Z._*_ (Z.- (Z.+ 1)) g))) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._*_ (Z.- (Z.+ 1)) e) f))) (Z._+_ (Z._*_ (Z.- (Z.+ 1)) e) h)) ≡ b
decodeEncodeZ1 a b c d e f g h = let open RingZ using (Κ; _⊕_; _⊗_; solve) in
  solve 8 (λ a b c d e f g h → ((((((Κ (Z.- (Z.+ 1))) ⊗ (((Κ (Z.- (Z.+ 1))) ⊗ f) ⊕ g)) ⊕ ((b ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ g)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ h))) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ ((Κ (Z.- (Z.+ 1))) ⊗ g))) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ (((Κ (Z.- (Z.+ 1))) ⊗ e) ⊕ f))) ⊕ (((Κ (Z.- (Z.+ 1))) ⊗ e) ⊕ h)) , b) refl a b c d e f g h

decodeEncodeZ2 : ∀ (a b c d e f g h : Z.ℤ) → (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 2)) (Z._+_ (Z._*_ (Z.- (Z.+ 1)) f) g)) (Z._*_ (Z.- (Z.+ 2)) (Z._*_ (Z.- (Z.+ 1)) g))) (Z._+_ (Z._+_ c (Z._*_ (Z.- (Z.+ 1)) e)) (Z._*_ (Z.- (Z.+ 1)) h))) (Z._*_ (Z.- (Z.+ 2)) (Z._+_ (Z._*_ (Z.- (Z.+ 1)) e) f))) (Z._+_ (Z._*_ (Z.- (Z.+ 1)) e) h)) ≡ c
decodeEncodeZ2 a b c d e f g h = let open RingZ using (Κ; _⊕_; _⊗_; solve) in
  solve 8 (λ a b c d e f g h → ((((((Κ (Z.- (Z.+ 2))) ⊗ (((Κ (Z.- (Z.+ 1))) ⊗ f) ⊕ g)) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ ((Κ (Z.- (Z.+ 1))) ⊗ g))) ⊕ ((c ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ e)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ h))) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ (((Κ (Z.- (Z.+ 1))) ⊗ e) ⊕ f))) ⊕ (((Κ (Z.- (Z.+ 1))) ⊗ e) ⊕ h)) , c) refl a b c d e f g h

decodeEncodeZ3 : ∀ (a b c d e f g h : Z.ℤ) → (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._*_ (Z.- (Z.+ 1)) f) g)) (Z._*_ (Z.- (Z.+ 2)) (Z._*_ (Z.- (Z.+ 1)) g))) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._*_ (Z.- (Z.+ 1)) e) f))) (Z._+_ (Z._+_ d (Z._*_ (Z.- (Z.+ 1)) e)) (Z._*_ (Z.- (Z.+ 1)) g))) ≡ d
decodeEncodeZ3 a b c d e f g h = let open RingZ using (Κ; _⊕_; _⊗_; solve) in
  solve 8 (λ a b c d e f g h → (((((Κ (Z.- (Z.+ 1))) ⊗ (((Κ (Z.- (Z.+ 1))) ⊗ f) ⊕ g)) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ ((Κ (Z.- (Z.+ 1))) ⊗ g))) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ (((Κ (Z.- (Z.+ 1))) ⊗ e) ⊕ f))) ⊕ ((d ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ e)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ g))) , d) refl a b c d e f g h

decodeEncodeZ4 : ∀ (a b c d e f g h : Z.ℤ) → (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._*_ (Z.- (Z.+ 1)) f) g)) (Z._*_ (Z.- (Z.+ 1)) (Z._*_ (Z.- (Z.+ 1)) g))) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._*_ (Z.- (Z.+ 1)) e) f))) ≡ e
decodeEncodeZ4 a b c d e f g h = let open RingZ using (Κ; _⊕_; _⊗_; solve) in
  solve 8 (λ a b c d e f g h → ((((Κ (Z.- (Z.+ 1))) ⊗ (((Κ (Z.- (Z.+ 1))) ⊗ f) ⊕ g)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ ((Κ (Z.- (Z.+ 1))) ⊗ g))) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ (((Κ (Z.- (Z.+ 1))) ⊗ e) ⊕ f))) , e) refl a b c d e f g h

decodeEncodeZ5 : ∀ (a b c d e f g h : Z.ℤ) → (Z._+_ (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._*_ (Z.- (Z.+ 1)) f) g)) (Z._*_ (Z.- (Z.+ 1)) (Z._*_ (Z.- (Z.+ 1)) g))) ≡ f
decodeEncodeZ5 a b c d e f g h = let open RingZ using (Κ; _⊕_; _⊗_; solve) in
  solve 8 (λ a b c d e f g h → (((Κ (Z.- (Z.+ 1))) ⊗ (((Κ (Z.- (Z.+ 1))) ⊗ f) ⊕ g)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ ((Κ (Z.- (Z.+ 1))) ⊗ g))) , f) refl a b c d e f g h

decodeEncodeZ6 : ∀ (a b c d e f g h : Z.ℤ) → (Z._*_ (Z.- (Z.+ 1)) (Z._*_ (Z.- (Z.+ 1)) g)) ≡ g
decodeEncodeZ6 a b c d e f g h = let open RingZ using (Κ; _⊕_; _⊗_; solve) in
  solve 8 (λ a b c d e f g h → ((Κ (Z.- (Z.+ 1))) ⊗ ((Κ (Z.- (Z.+ 1))) ⊗ g)) , g) refl a b c d e f g h

decodeEncodeZ7 : ∀ (a b c d e f g h : Z.ℤ) → (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._*_ (Z.- (Z.+ 1)) f) g)) (Z._*_ (Z.- (Z.+ 1)) (Z._*_ (Z.- (Z.+ 1)) g))) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._*_ (Z.- (Z.+ 1)) e) f))) (Z._+_ (Z._*_ (Z.- (Z.+ 1)) e) h)) ≡ h
decodeEncodeZ7 a b c d e f g h = let open RingZ using (Κ; _⊕_; _⊗_; solve) in
  solve 8 (λ a b c d e f g h → (((((Κ (Z.- (Z.+ 1))) ⊗ (((Κ (Z.- (Z.+ 1))) ⊗ f) ⊕ g)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ ((Κ (Z.- (Z.+ 1))) ⊗ g))) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ (((Κ (Z.- (Z.+ 1))) ⊗ e) ⊕ f))) ⊕ (((Κ (Z.- (Z.+ 1))) ⊗ e) ⊕ h)) , h) refl a b c d e f g h

decodeEncodeZ : (x : V8 Z.ℤ) → (decodeZ (encodeZ x)) ≡ x
decodeEncodeZ (v8 a b c d e f g h) = v8Cong
  (decodeEncodeZ0 a b c d e f g h)
  (decodeEncodeZ1 a b c d e f g h)
  (decodeEncodeZ2 a b c d e f g h)
  (decodeEncodeZ3 a b c d e f g h)
  (decodeEncodeZ4 a b c d e f g h)
  (decodeEncodeZ5 a b c d e f g h)
  (decodeEncodeZ6 a b c d e f g h)
  (decodeEncodeZ7 a b c d e f g h)

encodeDecodeZ0 : ∀ (a b c d e f g h : Z.ℤ) → (Z._+_ (Z._+_ (Z._+_ a (Z._*_ (Z.- (Z.+ 1)) b)) (Z._*_ (Z.- (Z.+ 1)) d)) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._*_ (Z.- (Z.+ 1)) b) (Z._*_ (Z.- (Z.+ 1)) d)))) ≡ a
encodeDecodeZ0 a b c d e f g h = let open RingZ using (Κ; _⊕_; _⊗_; solve) in
  solve 8 (λ a b c d e f g h → (((a ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ b)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ d)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ (((Κ (Z.- (Z.+ 1))) ⊗ b) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ d)))) , a) refl a b c d e f g h

encodeDecodeZ1 : ∀ (a b c d e f g h : Z.ℤ) → (Z._+_ (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._*_ (Z.- (Z.+ 1)) b) (Z._*_ (Z.- (Z.+ 1)) d))) (Z._*_ (Z.- (Z.+ 1)) d)) ≡ b
encodeDecodeZ1 a b c d e f g h = let open RingZ using (Κ; _⊕_; _⊗_; solve) in
  solve 8 (λ a b c d e f g h → (((Κ (Z.- (Z.+ 1))) ⊗ (((Κ (Z.- (Z.+ 1))) ⊗ b) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ d))) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ d)) , b) refl a b c d e f g h

encodeDecodeZ2 : ∀ (a b c d e f g h : Z.ℤ) → (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) b) c) (Z._*_ (Z.- (Z.+ 2)) d)) (Z._*_ (Z.- (Z.+ 1)) f)) h) (Z._*_ (Z.- (Z.+ 1)) (Z._*_ (Z.- (Z.+ 1)) d))) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) b) (Z._*_ (Z.- (Z.+ 1)) d)) (Z._*_ (Z.- (Z.+ 1)) f)) h))) ≡ c
encodeDecodeZ2 a b c d e f g h = let open RingZ using (Κ; _⊕_; _⊗_; solve) in
  solve 8 (λ a b c d e f g h → ((((((((Κ (Z.- (Z.+ 1))) ⊗ b) ⊕ c) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ d)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f)) ⊕ h) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ ((Κ (Z.- (Z.+ 1))) ⊗ d))) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ (((((Κ (Z.- (Z.+ 1))) ⊗ b) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ d)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f)) ⊕ h))) , c) refl a b c d e f g h

encodeDecodeZ3 : ∀ (a b c d e f g h : Z.ℤ) → (Z._*_ (Z.- (Z.+ 1)) (Z._*_ (Z.- (Z.+ 1)) d)) ≡ d
encodeDecodeZ3 a b c d e f g h = let open RingZ using (Κ; _⊕_; _⊗_; solve) in
  solve 8 (λ a b c d e f g h → ((Κ (Z.- (Z.+ 1))) ⊗ ((Κ (Z.- (Z.+ 1))) ⊗ d)) , d) refl a b c d e f g h

encodeDecodeZ4 : ∀ (a b c d e f g h : Z.ℤ) → (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 2)) b) (Z._*_ (Z.- (Z.+ 2)) d)) e) (Z._*_ (Z.- (Z.+ 2)) f)) h) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) b) (Z._*_ (Z.- (Z.+ 1)) d)) (Z._*_ (Z.- (Z.+ 1)) f)))) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) b) (Z._*_ (Z.- (Z.+ 1)) d)) (Z._*_ (Z.- (Z.+ 1)) f)) h))) ≡ e
encodeDecodeZ4 a b c d e f g h = let open RingZ using (Κ; _⊕_; _⊗_; solve) in
  solve 8 (λ a b c d e f g h → ((((((((Κ (Z.- (Z.+ 2))) ⊗ b) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ d)) ⊕ e) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ f)) ⊕ h) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ ((((Κ (Z.- (Z.+ 1))) ⊗ b) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ d)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f)))) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ (((((Κ (Z.- (Z.+ 1))) ⊗ b) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ d)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f)) ⊕ h))) , e) refl a b c d e f g h

encodeDecodeZ5 : ∀ (a b c d e f g h : Z.ℤ) → (Z._+_ (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) b) (Z._*_ (Z.- (Z.+ 1)) d)) (Z._*_ (Z.- (Z.+ 1)) f))) (Z._+_ (Z._*_ (Z.- (Z.+ 1)) b) (Z._*_ (Z.- (Z.+ 1)) d))) ≡ f
encodeDecodeZ5 a b c d e f g h = let open RingZ using (Κ; _⊕_; _⊗_; solve) in
  solve 8 (λ a b c d e f g h → (((Κ (Z.- (Z.+ 1))) ⊗ ((((Κ (Z.- (Z.+ 1))) ⊗ b) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ d)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f))) ⊕ (((Κ (Z.- (Z.+ 1))) ⊗ b) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ d))) , f) refl a b c d e f g h

encodeDecodeZ6 : ∀ (a b c d e f g h : Z.ℤ) → (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) b) (Z._*_ (Z.- (Z.+ 2)) d)) (Z._*_ (Z.- (Z.+ 1)) f)) g) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) b) (Z._*_ (Z.- (Z.+ 1)) d)) (Z._*_ (Z.- (Z.+ 1)) f)))) (Z._*_ (Z.- (Z.+ 1)) (Z._*_ (Z.- (Z.+ 1)) d))) ≡ g
encodeDecodeZ6 a b c d e f g h = let open RingZ using (Κ; _⊕_; _⊗_; solve) in
  solve 8 (λ a b c d e f g h → (((((((Κ (Z.- (Z.+ 1))) ⊗ b) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ d)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f)) ⊕ g) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ ((((Κ (Z.- (Z.+ 1))) ⊗ b) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ d)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f)))) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ ((Κ (Z.- (Z.+ 1))) ⊗ d))) , g) refl a b c d e f g h

encodeDecodeZ7 : ∀ (a b c d e f g h : Z.ℤ) → (Z._+_ (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) b) (Z._*_ (Z.- (Z.+ 1)) d)) (Z._*_ (Z.- (Z.+ 1)) f))) (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) b) (Z._*_ (Z.- (Z.+ 1)) d)) (Z._*_ (Z.- (Z.+ 1)) f)) h)) ≡ h
encodeDecodeZ7 a b c d e f g h = let open RingZ using (Κ; _⊕_; _⊗_; solve) in
  solve 8 (λ a b c d e f g h → (((Κ (Z.- (Z.+ 1))) ⊗ ((((Κ (Z.- (Z.+ 1))) ⊗ b) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ d)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f))) ⊕ (((((Κ (Z.- (Z.+ 1))) ⊗ b) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ d)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f)) ⊕ h)) , h) refl a b c d e f g h

encodeDecodeZ : (x : V8 Z.ℤ) → (encodeZ (decodeZ x)) ≡ x
encodeDecodeZ (v8 a b c d e f g h) = v8Cong
  (encodeDecodeZ0 a b c d e f g h)
  (encodeDecodeZ1 a b c d e f g h)
  (encodeDecodeZ2 a b c d e f g h)
  (encodeDecodeZ3 a b c d e f g h)
  (encodeDecodeZ4 a b c d e f g h)
  (encodeDecodeZ5 a b c d e f g h)
  (encodeDecodeZ6 a b c d e f g h)
  (encodeDecodeZ7 a b c d e f g h)

phaseChartZ0 : ∀ (a b c d e f g h : Z.ℤ) → (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 1)) b)) f) h) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 1)) b)) g) h))) ≡ (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._*_ (Z.- (Z.+ 1)) f) g))
phaseChartZ0 a b c d e f g h = let open RingZ using (Κ; _⊕_; _⊗_; solve) in
  solve 8 (λ a b c d e f g h → ((((((Κ (Z.- (Z.+ 1))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ b)) ⊕ f) ⊕ h) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ (((((Κ (Z.- (Z.+ 1))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ b)) ⊕ g) ⊕ h))) , ((Κ (Z.- (Z.+ 1))) ⊗ (((Κ (Z.- (Z.+ 1))) ⊗ f) ⊕ g))) refl a b c d e f g h

phaseChartZ1 : ∀ (a b c d e f g h : Z.ℤ) → (Z._+_ (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 1)) b)) g) h)) (Z._+_ (Z._*_ (Z.- (Z.+ 1)) b) h)) ≡ (Z._+_ (Z._+_ a (Z._*_ (Z.- (Z.+ 1)) f)) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._*_ (Z.- (Z.+ 1)) f) g)))
phaseChartZ1 a b c d e f g h = let open RingZ using (Κ; _⊕_; _⊗_; solve) in
  solve 8 (λ a b c d e f g h → (((Κ (Z.- (Z.+ 1))) ⊗ (((((Κ (Z.- (Z.+ 1))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ b)) ⊕ g) ⊕ h)) ⊕ (((Κ (Z.- (Z.+ 1))) ⊗ b) ⊕ h)) , ((a ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ (((Κ (Z.- (Z.+ 1))) ⊗ f) ⊕ g)))) refl a b c d e f g h

phaseChartZ2 : ∀ (a b c d e f g h : Z.ℤ) → (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 2)) b)) (Z._*_ (Z.- (Z.+ 1)) c)) d) f) g) (Z._*_ (Z.+ 2) h)) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._*_ (Z.- (Z.+ 1)) b) h))) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 1)) b)) (Z._*_ (Z.- (Z.+ 1)) c)) d) f) h))) ≡ (Z._*_ (Z.- (Z.+ 1)) (Z._*_ (Z.- (Z.+ 1)) g))
phaseChartZ2 a b c d e f g h = let open RingZ using (Κ; _⊕_; _⊗_; solve) in
  solve 8 (λ a b c d e f g h → ((((((((((Κ (Z.- (Z.+ 1))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ b)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ c)) ⊕ d) ⊕ f) ⊕ g) ⊕ ((Κ (Z.+ 2)) ⊗ h)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ (((Κ (Z.- (Z.+ 1))) ⊗ b) ⊕ h))) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ (((((((Κ (Z.- (Z.+ 1))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ b)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ c)) ⊕ d) ⊕ f) ⊕ h))) , ((Κ (Z.- (Z.+ 1))) ⊗ ((Κ (Z.- (Z.+ 1))) ⊗ g))) refl a b c d e f g h

phaseChartZ3 : ∀ (a b c d e f g h : Z.ℤ) → (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._*_ (Z.- (Z.+ 1)) b) h)) ≡ (Z._+_ (Z._+_ (Z._+_ b (Z._*_ (Z.- (Z.+ 1)) g)) (Z._*_ (Z.- (Z.+ 1)) h)) (Z._*_ (Z.- (Z.+ 1)) (Z._*_ (Z.- (Z.+ 1)) g)))
phaseChartZ3 a b c d e f g h = let open RingZ using (Κ; _⊕_; _⊗_; solve) in
  solve 8 (λ a b c d e f g h → ((Κ (Z.- (Z.+ 1))) ⊗ (((Κ (Z.- (Z.+ 1))) ⊗ b) ⊕ h)) , (((b ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ g)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ h)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ ((Κ (Z.- (Z.+ 1))) ⊗ g)))) refl a b c d e f g h

phaseChartZ4 : ∀ (a b c d e f g h : Z.ℤ) → (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 2)) a) (Z._*_ (Z.- (Z.+ 2)) b)) (Z._*_ (Z.- (Z.+ 2)) c)) d) e) f) g) (Z._*_ (Z.+ 3) h)) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 1)) b)) (Z._*_ (Z.- (Z.+ 1)) c)) f) g) (Z._*_ (Z.+ 2) h)))) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 1)) b)) (Z._*_ (Z.- (Z.+ 1)) c)) d) f) h))) ≡ (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._*_ (Z.- (Z.+ 1)) e) f))
phaseChartZ4 a b c d e f g h = let open RingZ using (Κ; _⊕_; _⊗_; solve) in
  solve 8 (λ a b c d e f g h → (((((((((((Κ (Z.- (Z.+ 2))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ b)) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ c)) ⊕ d) ⊕ e) ⊕ f) ⊕ g) ⊕ ((Κ (Z.+ 3)) ⊗ h)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ (((((((Κ (Z.- (Z.+ 1))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ b)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ c)) ⊕ f) ⊕ g) ⊕ ((Κ (Z.+ 2)) ⊗ h)))) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ (((((((Κ (Z.- (Z.+ 1))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ b)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ c)) ⊕ d) ⊕ f) ⊕ h))) , ((Κ (Z.- (Z.+ 1))) ⊗ (((Κ (Z.- (Z.+ 1))) ⊗ e) ⊕ f))) refl a b c d e f g h

phaseChartZ5 : ∀ (a b c d e f g h : Z.ℤ) → (Z._+_ (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 1)) b)) (Z._*_ (Z.- (Z.+ 1)) c)) f) g) (Z._*_ (Z.+ 2) h))) (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 1)) b)) g) h)) ≡ (Z._+_ (Z._+_ (Z._+_ c (Z._*_ (Z.- (Z.+ 1)) e)) (Z._*_ (Z.- (Z.+ 1)) h)) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._*_ (Z.- (Z.+ 1)) e) f)))
phaseChartZ5 a b c d e f g h = let open RingZ using (Κ; _⊕_; _⊗_; solve) in
  solve 8 (λ a b c d e f g h → (((Κ (Z.- (Z.+ 1))) ⊗ (((((((Κ (Z.- (Z.+ 1))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ b)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ c)) ⊕ f) ⊕ g) ⊕ ((Κ (Z.+ 2)) ⊗ h))) ⊕ (((((Κ (Z.- (Z.+ 1))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ b)) ⊕ g) ⊕ h)) , (((c ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ e)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ h)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ (((Κ (Z.- (Z.+ 1))) ⊗ e) ⊕ f)))) refl a b c d e f g h

phaseChartZ6 : ∀ (a b c d e f g h : Z.ℤ) → (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 2)) b)) (Z._*_ (Z.- (Z.+ 1)) c)) e) f) g) (Z._*_ (Z.+ 2) h)) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 1)) b)) (Z._*_ (Z.- (Z.+ 1)) c)) f) g) (Z._*_ (Z.+ 2) h)))) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._*_ (Z.- (Z.+ 1)) b) h))) ≡ (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._*_ (Z.- (Z.+ 1)) e) h))
phaseChartZ6 a b c d e f g h = let open RingZ using (Κ; _⊕_; _⊗_; solve) in
  solve 8 (λ a b c d e f g h → ((((((((((Κ (Z.- (Z.+ 1))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ b)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ c)) ⊕ e) ⊕ f) ⊕ g) ⊕ ((Κ (Z.+ 2)) ⊗ h)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ (((((((Κ (Z.- (Z.+ 1))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ b)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ c)) ⊕ f) ⊕ g) ⊕ ((Κ (Z.+ 2)) ⊗ h)))) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ (((Κ (Z.- (Z.+ 1))) ⊗ b) ⊕ h))) , ((Κ (Z.- (Z.+ 1))) ⊗ (((Κ (Z.- (Z.+ 1))) ⊗ e) ⊕ h))) refl a b c d e f g h

phaseChartZ7 : ∀ (a b c d e f g h : Z.ℤ) → (Z._+_ (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 1)) b)) (Z._*_ (Z.- (Z.+ 1)) c)) f) g) (Z._*_ (Z.+ 2) h))) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 1)) b)) (Z._*_ (Z.- (Z.+ 1)) c)) d) f) h)) ≡ (Z._+_ (Z._+_ (Z._+_ d (Z._*_ (Z.- (Z.+ 1)) e)) (Z._*_ (Z.- (Z.+ 1)) g)) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._*_ (Z.- (Z.+ 1)) e) h)))
phaseChartZ7 a b c d e f g h = let open RingZ using (Κ; _⊕_; _⊗_; solve) in
  solve 8 (λ a b c d e f g h → (((Κ (Z.- (Z.+ 1))) ⊗ (((((((Κ (Z.- (Z.+ 1))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ b)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ c)) ⊕ f) ⊕ g) ⊕ ((Κ (Z.+ 2)) ⊗ h))) ⊕ (((((((Κ (Z.- (Z.+ 1))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ b)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ c)) ⊕ d) ⊕ f) ⊕ h)) , (((d ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ e)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ g)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ (((Κ (Z.- (Z.+ 1))) ⊗ e) ⊕ h)))) refl a b c d e f g h

phaseChartZ : (x : V8 Z.ℤ) → (encodeZ (phaseZ x)) ≡ (phasePairsZ (encodeZ x))
phaseChartZ (v8 a b c d e f g h) = v8Cong
  (phaseChartZ0 a b c d e f g h)
  (phaseChartZ1 a b c d e f g h)
  (phaseChartZ2 a b c d e f g h)
  (phaseChartZ3 a b c d e f g h)
  (phaseChartZ4 a b c d e f g h)
  (phaseChartZ5 a b c d e f g h)
  (phaseChartZ6 a b c d e f g h)
  (phaseChartZ7 a b c d e f g h)

decodeEncodeQ0 : ∀ (a b c d e f g h : Q.ℚ) → (Q._+_ (Q._+_ (Q._+_ a (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) f)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) f) g))) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) g))) ≡ a
decodeEncodeQ0 = QRS.solve-∀

decodeEncodeQ1 : ∀ (a b c d e f g h : Q.ℚ) → (Q._+_ (Q._+_ (Q._+_ (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) f) g)) (Q._+_ (Q._+_ b (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) g)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) h))) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 2) 1)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) g))) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) e) f))) (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) e) h)) ≡ b
decodeEncodeQ1 = QRS.solve-∀

decodeEncodeQ2 : ∀ (a b c d e f g h : Q.ℚ) → (Q._+_ (Q._+_ (Q._+_ (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 2) 1)) (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) f) g)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 2) 1)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) g))) (Q._+_ (Q._+_ c (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) e)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) h))) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 2) 1)) (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) e) f))) (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) e) h)) ≡ c
decodeEncodeQ2 = QRS.solve-∀

decodeEncodeQ3 : ∀ (a b c d e f g h : Q.ℚ) → (Q._+_ (Q._+_ (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) f) g)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 2) 1)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) g))) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) e) f))) (Q._+_ (Q._+_ d (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) e)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) g))) ≡ d
decodeEncodeQ3 = QRS.solve-∀

decodeEncodeQ4 : ∀ (a b c d e f g h : Q.ℚ) → (Q._+_ (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) f) g)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) g))) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) e) f))) ≡ e
decodeEncodeQ4 = QRS.solve-∀

decodeEncodeQ5 : ∀ (a b c d e f g h : Q.ℚ) → (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) f) g)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) g))) ≡ f
decodeEncodeQ5 = QRS.solve-∀

decodeEncodeQ6 : ∀ (a b c d e f g h : Q.ℚ) → (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) g)) ≡ g
decodeEncodeQ6 = QRS.solve-∀

decodeEncodeQ7 : ∀ (a b c d e f g h : Q.ℚ) → (Q._+_ (Q._+_ (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) f) g)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) g))) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) e) f))) (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) e) h)) ≡ h
decodeEncodeQ7 = QRS.solve-∀

decodeEncodeQ : (x : V8 Q.ℚ) → (decodeQ (encodeQ x)) ≡ x
decodeEncodeQ (v8 a b c d e f g h) = v8Cong
  (decodeEncodeQ0 a b c d e f g h)
  (decodeEncodeQ1 a b c d e f g h)
  (decodeEncodeQ2 a b c d e f g h)
  (decodeEncodeQ3 a b c d e f g h)
  (decodeEncodeQ4 a b c d e f g h)
  (decodeEncodeQ5 a b c d e f g h)
  (decodeEncodeQ6 a b c d e f g h)
  (decodeEncodeQ7 a b c d e f g h)

encodeDecodeQ0 : ∀ (a b c d e f g h : Q.ℚ) → (Q._+_ (Q._+_ (Q._+_ a (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) b)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) d)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) b) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) d)))) ≡ a
encodeDecodeQ0 = QRS.solve-∀

encodeDecodeQ1 : ∀ (a b c d e f g h : Q.ℚ) → (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) b) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) d))) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) d)) ≡ b
encodeDecodeQ1 = QRS.solve-∀

encodeDecodeQ2 : ∀ (a b c d e f g h : Q.ℚ) → (Q._+_ (Q._+_ (Q._+_ (Q._+_ (Q._+_ (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) b) c) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 2) 1)) d)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) f)) h) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) d))) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) (Q._+_ (Q._+_ (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) b) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) d)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) f)) h))) ≡ c
encodeDecodeQ2 = QRS.solve-∀

encodeDecodeQ3 : ∀ (a b c d e f g h : Q.ℚ) → (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) d)) ≡ d
encodeDecodeQ3 = QRS.solve-∀

encodeDecodeQ4 : ∀ (a b c d e f g h : Q.ℚ) → (Q._+_ (Q._+_ (Q._+_ (Q._+_ (Q._+_ (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 2) 1)) b) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 2) 1)) d)) e) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 2) 1)) f)) h) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) (Q._+_ (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) b) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) d)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) f)))) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) (Q._+_ (Q._+_ (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) b) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) d)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) f)) h))) ≡ e
encodeDecodeQ4 = QRS.solve-∀

encodeDecodeQ5 : ∀ (a b c d e f g h : Q.ℚ) → (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) (Q._+_ (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) b) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) d)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) f))) (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) b) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) d))) ≡ f
encodeDecodeQ5 = QRS.solve-∀

encodeDecodeQ6 : ∀ (a b c d e f g h : Q.ℚ) → (Q._+_ (Q._+_ (Q._+_ (Q._+_ (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) b) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 2) 1)) d)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) f)) g) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) (Q._+_ (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) b) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) d)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) f)))) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) d))) ≡ g
encodeDecodeQ6 = QRS.solve-∀

encodeDecodeQ7 : ∀ (a b c d e f g h : Q.ℚ) → (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) (Q._+_ (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) b) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) d)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) f))) (Q._+_ (Q._+_ (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) b) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) d)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) f)) h)) ≡ h
encodeDecodeQ7 = QRS.solve-∀

encodeDecodeQ : (x : V8 Q.ℚ) → (encodeQ (decodeQ x)) ≡ x
encodeDecodeQ (v8 a b c d e f g h) = v8Cong
  (encodeDecodeQ0 a b c d e f g h)
  (encodeDecodeQ1 a b c d e f g h)
  (encodeDecodeQ2 a b c d e f g h)
  (encodeDecodeQ3 a b c d e f g h)
  (encodeDecodeQ4 a b c d e f g h)
  (encodeDecodeQ5 a b c d e f g h)
  (encodeDecodeQ6 a b c d e f g h)
  (encodeDecodeQ7 a b c d e f g h)

phaseChartQ0 : ∀ (a b c d e f g h : Q.ℚ) → (Q._+_ (Q._+_ (Q._+_ (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) a) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) b)) f) h) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) (Q._+_ (Q._+_ (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) a) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) b)) g) h))) ≡ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) f) g))
phaseChartQ0 = QRS.solve-∀

phaseChartQ1 : ∀ (a b c d e f g h : Q.ℚ) → (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) (Q._+_ (Q._+_ (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) a) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) b)) g) h)) (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) b) h)) ≡ (Q._+_ (Q._+_ a (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) f)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) f) g)))
phaseChartQ1 = QRS.solve-∀

phaseChartQ2 : ∀ (a b c d e f g h : Q.ℚ) → (Q._+_ (Q._+_ (Q._+_ (Q._+_ (Q._+_ (Q._+_ (Q._+_ (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) a) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 2) 1)) b)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) c)) d) f) g) (Q._*_ (Q._/_ (Z.+ 2) 1) h)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) b) h))) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) (Q._+_ (Q._+_ (Q._+_ (Q._+_ (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) a) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) b)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) c)) d) f) h))) ≡ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) g))
phaseChartQ2 = QRS.solve-∀

phaseChartQ3 : ∀ (a b c d e f g h : Q.ℚ) → (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) b) h)) ≡ (Q._+_ (Q._+_ (Q._+_ b (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) g)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) h)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) g)))
phaseChartQ3 = QRS.solve-∀

phaseChartQ4 : ∀ (a b c d e f g h : Q.ℚ) → (Q._+_ (Q._+_ (Q._+_ (Q._+_ (Q._+_ (Q._+_ (Q._+_ (Q._+_ (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 2) 1)) a) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 2) 1)) b)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 2) 1)) c)) d) e) f) g) (Q._*_ (Q._/_ (Z.+ 3) 1) h)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) (Q._+_ (Q._+_ (Q._+_ (Q._+_ (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) a) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) b)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) c)) f) g) (Q._*_ (Q._/_ (Z.+ 2) 1) h)))) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) (Q._+_ (Q._+_ (Q._+_ (Q._+_ (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) a) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) b)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) c)) d) f) h))) ≡ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) e) f))
phaseChartQ4 = QRS.solve-∀

phaseChartQ5 : ∀ (a b c d e f g h : Q.ℚ) → (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) (Q._+_ (Q._+_ (Q._+_ (Q._+_ (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) a) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) b)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) c)) f) g) (Q._*_ (Q._/_ (Z.+ 2) 1) h))) (Q._+_ (Q._+_ (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) a) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) b)) g) h)) ≡ (Q._+_ (Q._+_ (Q._+_ c (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) e)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) h)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) e) f)))
phaseChartQ5 = QRS.solve-∀

phaseChartQ6 : ∀ (a b c d e f g h : Q.ℚ) → (Q._+_ (Q._+_ (Q._+_ (Q._+_ (Q._+_ (Q._+_ (Q._+_ (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) a) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 2) 1)) b)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) c)) e) f) g) (Q._*_ (Q._/_ (Z.+ 2) 1) h)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) (Q._+_ (Q._+_ (Q._+_ (Q._+_ (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) a) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) b)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) c)) f) g) (Q._*_ (Q._/_ (Z.+ 2) 1) h)))) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) b) h))) ≡ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) e) h))
phaseChartQ6 = QRS.solve-∀

phaseChartQ7 : ∀ (a b c d e f g h : Q.ℚ) → (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) (Q._+_ (Q._+_ (Q._+_ (Q._+_ (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) a) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) b)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) c)) f) g) (Q._*_ (Q._/_ (Z.+ 2) 1) h))) (Q._+_ (Q._+_ (Q._+_ (Q._+_ (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) a) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) b)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) c)) d) f) h)) ≡ (Q._+_ (Q._+_ (Q._+_ d (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) e)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) g)) (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) (Q._+_ (Q._*_ (Q._-_ Q.0ℚ (Q._/_ (Z.+ 1) 1)) e) h)))
phaseChartQ7 = QRS.solve-∀

phaseChartQ : (x : V8 Q.ℚ) → (encodeQ (phaseQ x)) ≡ (phasePairsQ (encodeQ x))
phaseChartQ (v8 a b c d e f g h) = v8Cong
  (phaseChartQ0 a b c d e f g h)
  (phaseChartQ1 a b c d e f g h)
  (phaseChartQ2 a b c d e f g h)
  (phaseChartQ3 a b c d e f g h)
  (phaseChartQ4 a b c d e f g h)
  (phaseChartQ5 a b c d e f g h)
  (phaseChartQ6 a b c d e f g h)
  (phaseChartQ7 a b c d e f g h)

inflateRefine0 : ∀ (a b c d e f g h : Z.ℤ) → (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.+ 2) (Z._+_ (Z._+_ a d) (Z._*_ (Z.- (Z.+ 1)) e))) (Z._+_ (Z._+_ b d) (Z._*_ (Z.- (Z.+ 1)) f))) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) b) d) h))) (Z._*_ (Z.- (Z.+ 1)) d)) ≡ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.+ 2) a) b) (Z._*_ (Z.- (Z.+ 1)) f)) (Z._*_ (Z.- (Z.+ 1)) h)) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ a (Z._*_ (Z.+ 2) b)) c) d) (Z._*_ (Z.- (Z.+ 1)) e)) (Z._*_ (Z.- (Z.+ 1)) f)) (Z._*_ (Z.- (Z.+ 1)) g)) (Z._*_ (Z.- (Z.+ 2)) h))) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ a b) c) e) (Z._*_ (Z.- (Z.+ 1)) f)) (Z._*_ (Z.- (Z.+ 1)) g)) (Z._*_ (Z.- (Z.+ 2)) h))))
inflateRefine0 a b c d e f g h = let open RingZ using (Κ; _⊕_; _⊗_; solve) in
  solve 8 (λ a b c d e f g h → (((((Κ (Z.+ 2)) ⊗ ((a ⊕ d) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ e))) ⊕ ((b ⊕ d) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f))) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ ((((Κ (Z.- (Z.+ 1))) ⊗ b) ⊕ d) ⊕ h))) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ d)) , (((((((Κ (Z.+ 2)) ⊗ a) ⊕ b) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ h)) ⊕ (((((((a ⊕ ((Κ (Z.+ 2)) ⊗ b)) ⊕ c) ⊕ d) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ e)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ g)) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ h))) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ ((((((a ⊕ b) ⊕ c) ⊕ e) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ g)) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ h))))) refl a b c d e f g h

inflateRefine1 : ∀ (a b c d e f g h : Z.ℤ) → (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ a d) (Z._*_ (Z.- (Z.+ 1)) e)) (Z._*_ (Z.+ 3) (Z._+_ (Z._+_ b d) (Z._*_ (Z.- (Z.+ 1)) f)))) (Z._+_ (Z._+_ c d) (Z._*_ (Z.- (Z.+ 1)) g))) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ d h))) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) b) d) h))) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) c) d) h))) (Z._*_ (Z.- (Z.+ 2)) d)) ≡ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ a (Z._*_ (Z.+ 3) b)) c) (Z._*_ (Z.- (Z.+ 1)) d)) (Z._*_ (Z.- (Z.+ 1)) f)) (Z._*_ (Z.- (Z.+ 1)) g)) (Z._*_ (Z.- (Z.+ 2)) h)) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ a (Z._*_ (Z.+ 2) b)) c) d) (Z._*_ (Z.- (Z.+ 1)) e)) (Z._*_ (Z.- (Z.+ 1)) f)) (Z._*_ (Z.- (Z.+ 1)) g)) (Z._*_ (Z.- (Z.+ 2)) h))) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ (Z._+_ (Z._+_ a b) f) (Z._*_ (Z.- (Z.+ 1)) g)) (Z._*_ (Z.- (Z.+ 1)) h))))
inflateRefine1 a b c d e f g h = let open RingZ using (Κ; _⊕_; _⊗_; solve) in
  solve 8 (λ a b c d e f g h → ((((((((a ⊕ d) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ e)) ⊕ ((Κ (Z.+ 3)) ⊗ ((b ⊕ d) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f)))) ⊕ ((c ⊕ d) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ g))) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ (d ⊕ h))) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ ((((Κ (Z.- (Z.+ 1))) ⊗ b) ⊕ d) ⊕ h))) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ ((((Κ (Z.- (Z.+ 1))) ⊗ c) ⊕ d) ⊕ h))) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ d)) , ((((((((a ⊕ ((Κ (Z.+ 3)) ⊗ b)) ⊕ c) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ d)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ g)) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ h)) ⊕ (((((((a ⊕ ((Κ (Z.+ 2)) ⊗ b)) ⊕ c) ⊕ d) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ e)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ g)) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ h))) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ ((((a ⊕ b) ⊕ f) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ g)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ h))))) refl a b c d e f g h

inflateRefine2 : ∀ (a b c d e f g h : Z.ℤ) → (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.+ 2) (Z._+_ (Z._+_ a d) (Z._*_ (Z.- (Z.+ 1)) e))) (Z._*_ (Z.+ 2) (Z._+_ (Z._+_ b d) (Z._*_ (Z.- (Z.+ 1)) f)))) (Z._*_ (Z.+ 3) (Z._+_ (Z._+_ c d) (Z._*_ (Z.- (Z.+ 1)) g)))) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ d h))) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) d) h))) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) b) d) h))) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) c) d) h))) (Z._*_ (Z.- (Z.+ 3)) d)) ≡ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.+ 2) a) (Z._*_ (Z.+ 2) b)) (Z._*_ (Z.+ 3) c)) (Z._*_ (Z.- (Z.+ 1)) d)) (Z._*_ (Z.- (Z.+ 1)) e)) (Z._*_ (Z.- (Z.+ 1)) f)) (Z._*_ (Z.- (Z.+ 1)) g)) (Z._*_ (Z.- (Z.+ 3)) h)) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ a (Z._*_ (Z.+ 2) b)) c) d) (Z._*_ (Z.- (Z.+ 1)) e)) (Z._*_ (Z.- (Z.+ 1)) f)) (Z._*_ (Z.- (Z.+ 1)) g)) (Z._*_ (Z.- (Z.+ 2)) h))) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ b g) (Z._*_ (Z.- (Z.+ 1)) h))))
inflateRefine2 a b c d e f g h = let open RingZ using (Κ; _⊕_; _⊗_; solve) in
  solve 8 (λ a b c d e f g h → (((((((((Κ (Z.+ 2)) ⊗ ((a ⊕ d) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ e))) ⊕ ((Κ (Z.+ 2)) ⊗ ((b ⊕ d) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f)))) ⊕ ((Κ (Z.+ 3)) ⊗ ((c ⊕ d) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ g)))) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ (d ⊕ h))) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ ((((Κ (Z.- (Z.+ 1))) ⊗ a) ⊕ d) ⊕ h))) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ ((((Κ (Z.- (Z.+ 1))) ⊗ b) ⊕ d) ⊕ h))) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ ((((Κ (Z.- (Z.+ 1))) ⊗ c) ⊕ d) ⊕ h))) ⊕ ((Κ (Z.- (Z.+ 3))) ⊗ d)) , (((((((((((Κ (Z.+ 2)) ⊗ a) ⊕ ((Κ (Z.+ 2)) ⊗ b)) ⊕ ((Κ (Z.+ 3)) ⊗ c)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ d)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ e)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ g)) ⊕ ((Κ (Z.- (Z.+ 3))) ⊗ h)) ⊕ (((((((a ⊕ ((Κ (Z.+ 2)) ⊗ b)) ⊕ c) ⊕ d) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ e)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ g)) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ h))) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ ((b ⊕ g) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ h))))) refl a b c d e f g h

inflateRefine3 : ∀ (a b c d e f g h : Z.ℤ) → (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ a d) (Z._*_ (Z.- (Z.+ 1)) e)) (Z._*_ (Z.+ 2) (Z._+_ (Z._+_ b d) (Z._*_ (Z.- (Z.+ 1)) f)))) (Z._+_ (Z._+_ c d) (Z._*_ (Z.- (Z.+ 1)) g))) (Z._+_ d h)) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) d) h))) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) b) d) h))) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) c) d) h))) (Z._*_ (Z.- (Z.+ 2)) d)) ≡ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ a (Z._*_ (Z.+ 2) b)) c) d) (Z._*_ (Z.- (Z.+ 1)) e)) (Z._*_ (Z.- (Z.+ 1)) f)) (Z._*_ (Z.- (Z.+ 1)) g)) (Z._*_ (Z.- (Z.+ 2)) h)) (Z._+_ (Z._+_ (Z._+_ (Z._+_ a b) c) (Z._*_ (Z.- (Z.+ 1)) d)) (Z._*_ (Z.- (Z.+ 1)) f)))
inflateRefine3 a b c d e f g h = let open RingZ using (Κ; _⊕_; _⊗_; solve) in
  solve 8 (λ a b c d e f g h → (((((((((a ⊕ d) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ e)) ⊕ ((Κ (Z.+ 2)) ⊗ ((b ⊕ d) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f)))) ⊕ ((c ⊕ d) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ g))) ⊕ (d ⊕ h)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ ((((Κ (Z.- (Z.+ 1))) ⊗ a) ⊕ d) ⊕ h))) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ ((((Κ (Z.- (Z.+ 1))) ⊗ b) ⊕ d) ⊕ h))) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ ((((Κ (Z.- (Z.+ 1))) ⊗ c) ⊕ d) ⊕ h))) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ d)) , ((((((((a ⊕ ((Κ (Z.+ 2)) ⊗ b)) ⊕ c) ⊕ d) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ e)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ g)) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ h)) ⊕ ((((a ⊕ b) ⊕ c) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ d)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f)))) refl a b c d e f g h

inflateRefine4 : ∀ (a b c d e f g h : Z.ℤ) → (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ a d) (Z._*_ (Z.- (Z.+ 1)) e)) (Z._+_ (Z._+_ b d) (Z._*_ (Z.- (Z.+ 1)) f))) (Z._+_ (Z._+_ c d) (Z._*_ (Z.- (Z.+ 1)) g))) (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) d) h)) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) b) d) h))) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) c) d) h))) (Z._*_ (Z.- (Z.+ 2)) d)) ≡ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.+ 2) a) b) (Z._*_ (Z.- (Z.+ 1)) f)) (Z._*_ (Z.- (Z.+ 1)) h))) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ a (Z._*_ (Z.+ 2) b)) c) d) (Z._*_ (Z.- (Z.+ 1)) e)) (Z._*_ (Z.- (Z.+ 1)) f)) (Z._*_ (Z.- (Z.+ 1)) g)) (Z._*_ (Z.- (Z.+ 2)) h))) (Z._+_ (Z._+_ (Z._+_ (Z._+_ a b) c) (Z._*_ (Z.- (Z.+ 1)) d)) (Z._*_ (Z.- (Z.+ 1)) f)))
inflateRefine4 a b c d e f g h = let open RingZ using (Κ; _⊕_; _⊗_; solve) in
  solve 8 (λ a b c d e f g h → ((((((((a ⊕ d) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ e)) ⊕ ((b ⊕ d) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f))) ⊕ ((c ⊕ d) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ g))) ⊕ ((((Κ (Z.- (Z.+ 1))) ⊗ a) ⊕ d) ⊕ h)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ ((((Κ (Z.- (Z.+ 1))) ⊗ b) ⊕ d) ⊕ h))) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ ((((Κ (Z.- (Z.+ 1))) ⊗ c) ⊕ d) ⊕ h))) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ d)) , ((((Κ (Z.- (Z.+ 1))) ⊗ (((((Κ (Z.+ 2)) ⊗ a) ⊕ b) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ h))) ⊕ (((((((a ⊕ ((Κ (Z.+ 2)) ⊗ b)) ⊕ c) ⊕ d) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ e)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ g)) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ h))) ⊕ ((((a ⊕ b) ⊕ c) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ d)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f)))) refl a b c d e f g h

inflateRefine5 : ∀ (a b c d e f g h : Z.ℤ) → (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ a d) (Z._*_ (Z.- (Z.+ 1)) e)) (Z._+_ (Z._+_ b d) (Z._*_ (Z.- (Z.+ 1)) f))) (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) b) d) h)) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) c) d) h))) (Z._*_ (Z.- (Z.+ 1)) d)) ≡ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ a (Z._*_ (Z.+ 3) b)) c) (Z._*_ (Z.- (Z.+ 1)) d)) (Z._*_ (Z.- (Z.+ 1)) f)) (Z._*_ (Z.- (Z.+ 1)) g)) (Z._*_ (Z.- (Z.+ 2)) h))) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ a (Z._*_ (Z.+ 2) b)) c) d) (Z._*_ (Z.- (Z.+ 1)) e)) (Z._*_ (Z.- (Z.+ 1)) f)) (Z._*_ (Z.- (Z.+ 1)) g)) (Z._*_ (Z.- (Z.+ 2)) h))) (Z._+_ (Z._+_ (Z._+_ (Z._+_ a b) c) (Z._*_ (Z.- (Z.+ 1)) d)) (Z._*_ (Z.- (Z.+ 1)) f)))
inflateRefine5 a b c d e f g h = let open RingZ using (Κ; _⊕_; _⊗_; solve) in
  solve 8 (λ a b c d e f g h → ((((((a ⊕ d) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ e)) ⊕ ((b ⊕ d) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f))) ⊕ ((((Κ (Z.- (Z.+ 1))) ⊗ b) ⊕ d) ⊕ h)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ ((((Κ (Z.- (Z.+ 1))) ⊗ c) ⊕ d) ⊕ h))) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ d)) , ((((Κ (Z.- (Z.+ 1))) ⊗ ((((((a ⊕ ((Κ (Z.+ 3)) ⊗ b)) ⊕ c) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ d)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ g)) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ h))) ⊕ (((((((a ⊕ ((Κ (Z.+ 2)) ⊗ b)) ⊕ c) ⊕ d) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ e)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ g)) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ h))) ⊕ ((((a ⊕ b) ⊕ c) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ d)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f)))) refl a b c d e f g h

inflateRefine6 : ∀ (a b c d e f g h : Z.ℤ) → (Z._+_ (Z._+_ (Z._+_ (Z._+_ b d) (Z._*_ (Z.- (Z.+ 1)) f)) (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) c) d) h)) (Z._*_ (Z.- (Z.+ 1)) d)) ≡ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.+ 2) a) (Z._*_ (Z.+ 2) b)) (Z._*_ (Z.+ 3) c)) (Z._*_ (Z.- (Z.+ 1)) d)) (Z._*_ (Z.- (Z.+ 1)) e)) (Z._*_ (Z.- (Z.+ 1)) f)) (Z._*_ (Z.- (Z.+ 1)) g)) (Z._*_ (Z.- (Z.+ 3)) h))) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ a (Z._*_ (Z.+ 2) b)) c) d) (Z._*_ (Z.- (Z.+ 1)) e)) (Z._*_ (Z.- (Z.+ 1)) f)) (Z._*_ (Z.- (Z.+ 1)) g)) (Z._*_ (Z.- (Z.+ 2)) h))) (Z._+_ (Z._+_ (Z._+_ (Z._+_ a b) c) (Z._*_ (Z.- (Z.+ 1)) d)) (Z._*_ (Z.- (Z.+ 1)) f)))
inflateRefine6 a b c d e f g h = let open RingZ using (Κ; _⊕_; _⊗_; solve) in
  solve 8 (λ a b c d e f g h → ((((b ⊕ d) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f)) ⊕ ((((Κ (Z.- (Z.+ 1))) ⊗ c) ⊕ d) ⊕ h)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ d)) , ((((Κ (Z.- (Z.+ 1))) ⊗ (((((((((Κ (Z.+ 2)) ⊗ a) ⊕ ((Κ (Z.+ 2)) ⊗ b)) ⊕ ((Κ (Z.+ 3)) ⊗ c)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ d)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ e)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ g)) ⊕ ((Κ (Z.- (Z.+ 3))) ⊗ h))) ⊕ (((((((a ⊕ ((Κ (Z.+ 2)) ⊗ b)) ⊕ c) ⊕ d) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ e)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ g)) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ h))) ⊕ ((((a ⊕ b) ⊕ c) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ d)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f)))) refl a b c d e f g h

inflateRefine7 : ∀ (a b c d e f g h : Z.ℤ) → (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ a d) (Z._*_ (Z.- (Z.+ 1)) e)) (Z._+_ (Z._+_ b d) (Z._*_ (Z.- (Z.+ 1)) f))) (Z._+_ (Z._+_ c d) (Z._*_ (Z.- (Z.+ 1)) g))) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ d h))) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) b) d) h))) ≡ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ a (Z._*_ (Z.+ 2) b)) c) d) (Z._*_ (Z.- (Z.+ 1)) e)) (Z._*_ (Z.- (Z.+ 1)) f)) (Z._*_ (Z.- (Z.+ 1)) g)) (Z._*_ (Z.- (Z.+ 2)) h))
inflateRefine7 a b c d e f g h = let open RingZ using (Κ; _⊕_; _⊗_; solve) in
  solve 8 (λ a b c d e f g h → ((((((a ⊕ d) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ e)) ⊕ ((b ⊕ d) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f))) ⊕ ((c ⊕ d) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ g))) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ (d ⊕ h))) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ ((((Κ (Z.- (Z.+ 1))) ⊗ b) ⊕ d) ⊕ h))) , (((((((a ⊕ ((Κ (Z.+ 2)) ⊗ b)) ⊕ c) ⊕ d) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ e)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ g)) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ h))) refl a b c d e f g h

inflateRefine : (x : V8 Z.ℤ) → (refineZ (inflateZ x)) ≡ (inflateZ (refineZ x))
inflateRefine (v8 a b c d e f g h) = v8Cong
  (inflateRefine0 a b c d e f g h)
  (inflateRefine1 a b c d e f g h)
  (inflateRefine2 a b c d e f g h)
  (inflateRefine3 a b c d e f g h)
  (inflateRefine4 a b c d e f g h)
  (inflateRefine5 a b c d e f g h)
  (inflateRefine6 a b c d e f g h)
  (inflateRefine7 a b c d e f g h)

inflatePhase0 : ∀ (a b c d e f g h : Z.ℤ) → (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ a d) (Z._*_ (Z.- (Z.+ 1)) e))) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ b d) (Z._*_ (Z.- (Z.+ 1)) f)))) (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) b) d) h)) d) ≡ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 1)) b)) f) h) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 2)) b)) (Z._*_ (Z.- (Z.+ 1)) c)) e) f) g) (Z._*_ (Z.+ 2) h))) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 1)) b)) (Z._*_ (Z.- (Z.+ 1)) c)) f) g) (Z._*_ (Z.+ 2) h))))
inflatePhase0 a b c d e f g h = let open RingZ using (Κ; _⊕_; _⊗_; solve) in
  solve 8 (λ a b c d e f g h → (((((Κ (Z.- (Z.+ 1))) ⊗ ((a ⊕ d) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ e))) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ ((b ⊕ d) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f)))) ⊕ ((((Κ (Z.- (Z.+ 1))) ⊗ b) ⊕ d) ⊕ h)) ⊕ d) , (((((((Κ (Z.- (Z.+ 1))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ b)) ⊕ f) ⊕ h) ⊕ ((((((((Κ (Z.- (Z.+ 1))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ b)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ c)) ⊕ e) ⊕ f) ⊕ g) ⊕ ((Κ (Z.+ 2)) ⊗ h))) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ (((((((Κ (Z.- (Z.+ 1))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ b)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ c)) ⊕ f) ⊕ g) ⊕ ((Κ (Z.+ 2)) ⊗ h))))) refl a b c d e f g h

inflatePhase1 : ∀ (a b c d e f g h : Z.ℤ) → (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ a d) (Z._*_ (Z.- (Z.+ 1)) e))) (Z._*_ (Z.- (Z.+ 2)) (Z._+_ (Z._+_ b d) (Z._*_ (Z.- (Z.+ 1)) f)))) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ c d) (Z._*_ (Z.- (Z.+ 1)) g)))) (Z._+_ d h)) (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) b) d) h)) (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) c) d) h)) (Z._*_ (Z.+ 2) d)) ≡ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 2)) b)) (Z._*_ (Z.- (Z.+ 1)) c)) d) f) g) (Z._*_ (Z.+ 2) h)) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 2)) b)) (Z._*_ (Z.- (Z.+ 1)) c)) e) f) g) (Z._*_ (Z.+ 2) h))) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 1)) b)) g) h)))
inflatePhase1 a b c d e f g h = let open RingZ using (Κ; _⊕_; _⊗_; solve) in
  solve 8 (λ a b c d e f g h → ((((((((Κ (Z.- (Z.+ 1))) ⊗ ((a ⊕ d) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ e))) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ ((b ⊕ d) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f)))) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ ((c ⊕ d) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ g)))) ⊕ (d ⊕ h)) ⊕ ((((Κ (Z.- (Z.+ 1))) ⊗ b) ⊕ d) ⊕ h)) ⊕ ((((Κ (Z.- (Z.+ 1))) ⊗ c) ⊕ d) ⊕ h)) ⊕ ((Κ (Z.+ 2)) ⊗ d)) , ((((((((((Κ (Z.- (Z.+ 1))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ b)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ c)) ⊕ d) ⊕ f) ⊕ g) ⊕ ((Κ (Z.+ 2)) ⊗ h)) ⊕ ((((((((Κ (Z.- (Z.+ 1))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ b)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ c)) ⊕ e) ⊕ f) ⊕ g) ⊕ ((Κ (Z.+ 2)) ⊗ h))) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ (((((Κ (Z.- (Z.+ 1))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ b)) ⊕ g) ⊕ h)))) refl a b c d e f g h

inflatePhase2 : ∀ (a b c d e f g h : Z.ℤ) → (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 2)) (Z._+_ (Z._+_ a d) (Z._*_ (Z.- (Z.+ 1)) e))) (Z._*_ (Z.- (Z.+ 2)) (Z._+_ (Z._+_ b d) (Z._*_ (Z.- (Z.+ 1)) f)))) (Z._*_ (Z.- (Z.+ 2)) (Z._+_ (Z._+_ c d) (Z._*_ (Z.- (Z.+ 1)) g)))) (Z._+_ d h)) (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) d) h)) (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) b) d) h)) (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) c) d) h)) (Z._*_ (Z.+ 3) d)) ≡ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 2)) a) (Z._*_ (Z.- (Z.+ 2)) b)) (Z._*_ (Z.- (Z.+ 2)) c)) d) e) f) g) (Z._*_ (Z.+ 3) h)) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 2)) b)) (Z._*_ (Z.- (Z.+ 1)) c)) e) f) g) (Z._*_ (Z.+ 2) h))) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._*_ (Z.- (Z.+ 1)) b) h)))
inflatePhase2 a b c d e f g h = let open RingZ using (Κ; _⊕_; _⊗_; solve) in
  solve 8 (λ a b c d e f g h → (((((((((Κ (Z.- (Z.+ 2))) ⊗ ((a ⊕ d) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ e))) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ ((b ⊕ d) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f)))) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ ((c ⊕ d) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ g)))) ⊕ (d ⊕ h)) ⊕ ((((Κ (Z.- (Z.+ 1))) ⊗ a) ⊕ d) ⊕ h)) ⊕ ((((Κ (Z.- (Z.+ 1))) ⊗ b) ⊕ d) ⊕ h)) ⊕ ((((Κ (Z.- (Z.+ 1))) ⊗ c) ⊕ d) ⊕ h)) ⊕ ((Κ (Z.+ 3)) ⊗ d)) , (((((((((((Κ (Z.- (Z.+ 2))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ b)) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ c)) ⊕ d) ⊕ e) ⊕ f) ⊕ g) ⊕ ((Κ (Z.+ 3)) ⊗ h)) ⊕ ((((((((Κ (Z.- (Z.+ 1))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ b)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ c)) ⊕ e) ⊕ f) ⊕ g) ⊕ ((Κ (Z.+ 2)) ⊗ h))) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ (((Κ (Z.- (Z.+ 1))) ⊗ b) ⊕ h)))) refl a b c d e f g h

inflatePhase3 : ∀ (a b c d e f g h : Z.ℤ) → (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ a d) (Z._*_ (Z.- (Z.+ 1)) e))) (Z._*_ (Z.- (Z.+ 2)) (Z._+_ (Z._+_ b d) (Z._*_ (Z.- (Z.+ 1)) f)))) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ c d) (Z._*_ (Z.- (Z.+ 1)) g)))) (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) d) h)) (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) b) d) h)) (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) c) d) h)) (Z._*_ (Z.+ 2) d)) ≡ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 2)) b)) (Z._*_ (Z.- (Z.+ 1)) c)) e) f) g) (Z._*_ (Z.+ 2) h)) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 1)) b)) (Z._*_ (Z.- (Z.+ 1)) c)) d) f) h))
inflatePhase3 a b c d e f g h = let open RingZ using (Κ; _⊕_; _⊗_; solve) in
  solve 8 (λ a b c d e f g h → ((((((((Κ (Z.- (Z.+ 1))) ⊗ ((a ⊕ d) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ e))) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ ((b ⊕ d) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f)))) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ ((c ⊕ d) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ g)))) ⊕ ((((Κ (Z.- (Z.+ 1))) ⊗ a) ⊕ d) ⊕ h)) ⊕ ((((Κ (Z.- (Z.+ 1))) ⊗ b) ⊕ d) ⊕ h)) ⊕ ((((Κ (Z.- (Z.+ 1))) ⊗ c) ⊕ d) ⊕ h)) ⊕ ((Κ (Z.+ 2)) ⊗ d)) , (((((((((Κ (Z.- (Z.+ 1))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ b)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ c)) ⊕ e) ⊕ f) ⊕ g) ⊕ ((Κ (Z.+ 2)) ⊗ h)) ⊕ (((((((Κ (Z.- (Z.+ 1))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ b)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ c)) ⊕ d) ⊕ f) ⊕ h))) refl a b c d e f g h

inflatePhase4 : ∀ (a b c d e f g h : Z.ℤ) → (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ a d) (Z._*_ (Z.- (Z.+ 1)) e))) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ b d) (Z._*_ (Z.- (Z.+ 1)) f)))) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ c d) (Z._*_ (Z.- (Z.+ 1)) g)))) (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) b) d) h)) (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) c) d) h)) (Z._*_ (Z.+ 2) d)) ≡ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 1)) b)) f) h)) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 2)) b)) (Z._*_ (Z.- (Z.+ 1)) c)) e) f) g) (Z._*_ (Z.+ 2) h))) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 1)) b)) (Z._*_ (Z.- (Z.+ 1)) c)) d) f) h))
inflatePhase4 a b c d e f g h = let open RingZ using (Κ; _⊕_; _⊗_; solve) in
  solve 8 (λ a b c d e f g h → (((((((Κ (Z.- (Z.+ 1))) ⊗ ((a ⊕ d) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ e))) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ ((b ⊕ d) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f)))) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ ((c ⊕ d) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ g)))) ⊕ ((((Κ (Z.- (Z.+ 1))) ⊗ b) ⊕ d) ⊕ h)) ⊕ ((((Κ (Z.- (Z.+ 1))) ⊗ c) ⊕ d) ⊕ h)) ⊕ ((Κ (Z.+ 2)) ⊗ d)) , ((((Κ (Z.- (Z.+ 1))) ⊗ (((((Κ (Z.- (Z.+ 1))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ b)) ⊕ f) ⊕ h)) ⊕ ((((((((Κ (Z.- (Z.+ 1))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ b)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ c)) ⊕ e) ⊕ f) ⊕ g) ⊕ ((Κ (Z.+ 2)) ⊗ h))) ⊕ (((((((Κ (Z.- (Z.+ 1))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ b)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ c)) ⊕ d) ⊕ f) ⊕ h))) refl a b c d e f g h

inflatePhase5 : ∀ (a b c d e f g h : Z.ℤ) → (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ a d) (Z._*_ (Z.- (Z.+ 1)) e))) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ b d) (Z._*_ (Z.- (Z.+ 1)) f)))) (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) c) d) h)) d) ≡ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 2)) b)) (Z._*_ (Z.- (Z.+ 1)) c)) d) f) g) (Z._*_ (Z.+ 2) h))) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 2)) b)) (Z._*_ (Z.- (Z.+ 1)) c)) e) f) g) (Z._*_ (Z.+ 2) h))) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 1)) b)) (Z._*_ (Z.- (Z.+ 1)) c)) d) f) h))
inflatePhase5 a b c d e f g h = let open RingZ using (Κ; _⊕_; _⊗_; solve) in
  solve 8 (λ a b c d e f g h → (((((Κ (Z.- (Z.+ 1))) ⊗ ((a ⊕ d) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ e))) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ ((b ⊕ d) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f)))) ⊕ ((((Κ (Z.- (Z.+ 1))) ⊗ c) ⊕ d) ⊕ h)) ⊕ d) , ((((Κ (Z.- (Z.+ 1))) ⊗ ((((((((Κ (Z.- (Z.+ 1))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ b)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ c)) ⊕ d) ⊕ f) ⊕ g) ⊕ ((Κ (Z.+ 2)) ⊗ h))) ⊕ ((((((((Κ (Z.- (Z.+ 1))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ b)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ c)) ⊕ e) ⊕ f) ⊕ g) ⊕ ((Κ (Z.+ 2)) ⊗ h))) ⊕ (((((((Κ (Z.- (Z.+ 1))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ b)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ c)) ⊕ d) ⊕ f) ⊕ h))) refl a b c d e f g h

inflatePhase6 : ∀ (a b c d e f g h : Z.ℤ) → (Z._+_ (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ b d) (Z._*_ (Z.- (Z.+ 1)) f))) d) ≡ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 2)) a) (Z._*_ (Z.- (Z.+ 2)) b)) (Z._*_ (Z.- (Z.+ 2)) c)) d) e) f) g) (Z._*_ (Z.+ 3) h))) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 2)) b)) (Z._*_ (Z.- (Z.+ 1)) c)) e) f) g) (Z._*_ (Z.+ 2) h))) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 1)) b)) (Z._*_ (Z.- (Z.+ 1)) c)) d) f) h))
inflatePhase6 a b c d e f g h = let open RingZ using (Κ; _⊕_; _⊗_; solve) in
  solve 8 (λ a b c d e f g h → (((Κ (Z.- (Z.+ 1))) ⊗ ((b ⊕ d) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f))) ⊕ d) , ((((Κ (Z.- (Z.+ 1))) ⊗ (((((((((Κ (Z.- (Z.+ 2))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ b)) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ c)) ⊕ d) ⊕ e) ⊕ f) ⊕ g) ⊕ ((Κ (Z.+ 3)) ⊗ h))) ⊕ ((((((((Κ (Z.- (Z.+ 1))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ b)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ c)) ⊕ e) ⊕ f) ⊕ g) ⊕ ((Κ (Z.+ 2)) ⊗ h))) ⊕ (((((((Κ (Z.- (Z.+ 1))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ b)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ c)) ⊕ d) ⊕ f) ⊕ h))) refl a b c d e f g h

inflatePhase7 : ∀ (a b c d e f g h : Z.ℤ) → (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ a d) (Z._*_ (Z.- (Z.+ 1)) e))) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ b d) (Z._*_ (Z.- (Z.+ 1)) f)))) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ c d) (Z._*_ (Z.- (Z.+ 1)) g)))) (Z._+_ d h)) (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) b) d) h)) d) ≡ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 2)) b)) (Z._*_ (Z.- (Z.+ 1)) c)) e) f) g) (Z._*_ (Z.+ 2) h))
inflatePhase7 a b c d e f g h = let open RingZ using (Κ; _⊕_; _⊗_; solve) in
  solve 8 (λ a b c d e f g h → (((((((Κ (Z.- (Z.+ 1))) ⊗ ((a ⊕ d) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ e))) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ ((b ⊕ d) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f)))) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ ((c ⊕ d) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ g)))) ⊕ (d ⊕ h)) ⊕ ((((Κ (Z.- (Z.+ 1))) ⊗ b) ⊕ d) ⊕ h)) ⊕ d) , ((((((((Κ (Z.- (Z.+ 1))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ b)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ c)) ⊕ e) ⊕ f) ⊕ g) ⊕ ((Κ (Z.+ 2)) ⊗ h))) refl a b c d e f g h

inflatePhase : (x : V8 Z.ℤ) → (phaseZ (inflateZ x)) ≡ (inflateZ (phaseZ x))
inflatePhase (v8 a b c d e f g h) = v8Cong
  (inflatePhase0 a b c d e f g h)
  (inflatePhase1 a b c d e f g h)
  (inflatePhase2 a b c d e f g h)
  (inflatePhase3 a b c d e f g h)
  (inflatePhase4 a b c d e f g h)
  (inflatePhase5 a b c d e f g h)
  (inflatePhase6 a b c d e f g h)
  (inflatePhase7 a b c d e f g h)

refinePhase0 : ∀ (a b c d e f g h : Z.ℤ) → (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.+ 2) a) b) (Z._*_ (Z.- (Z.+ 1)) f)) (Z._*_ (Z.- (Z.+ 1)) h))) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ a (Z._*_ (Z.+ 3) b)) c) (Z._*_ (Z.- (Z.+ 1)) d)) (Z._*_ (Z.- (Z.+ 1)) f)) (Z._*_ (Z.- (Z.+ 1)) g)) (Z._*_ (Z.- (Z.+ 2)) h)))) (Z._+_ (Z._+_ (Z._+_ (Z._+_ a b) f) (Z._*_ (Z.- (Z.+ 1)) g)) (Z._*_ (Z.- (Z.+ 1)) h))) (Z._+_ (Z._+_ (Z._+_ (Z._+_ a b) c) (Z._*_ (Z.- (Z.+ 1)) d)) (Z._*_ (Z.- (Z.+ 1)) f))) ≡ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.+ 2) (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 1)) b)) f) h)) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 2)) b)) (Z._*_ (Z.- (Z.+ 1)) c)) d) f) g) (Z._*_ (Z.+ 2) h))) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 1)) b)) g) h))) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 1)) b)) (Z._*_ (Z.- (Z.+ 1)) c)) d) f) h)))
refinePhase0 a b c d e f g h = let open RingZ using (Κ; _⊕_; _⊗_; solve) in
  solve 8 (λ a b c d e f g h → (((((Κ (Z.- (Z.+ 1))) ⊗ (((((Κ (Z.+ 2)) ⊗ a) ⊕ b) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ h))) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ ((((((a ⊕ ((Κ (Z.+ 3)) ⊗ b)) ⊕ c) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ d)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ g)) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ h)))) ⊕ ((((a ⊕ b) ⊕ f) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ g)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ h))) ⊕ ((((a ⊕ b) ⊕ c) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ d)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f))) , (((((Κ (Z.+ 2)) ⊗ (((((Κ (Z.- (Z.+ 1))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ b)) ⊕ f) ⊕ h)) ⊕ ((((((((Κ (Z.- (Z.+ 1))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ b)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ c)) ⊕ d) ⊕ f) ⊕ g) ⊕ ((Κ (Z.+ 2)) ⊗ h))) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ (((((Κ (Z.- (Z.+ 1))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ b)) ⊕ g) ⊕ h))) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ (((((((Κ (Z.- (Z.+ 1))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ b)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ c)) ⊕ d) ⊕ f) ⊕ h)))) refl a b c d e f g h

refinePhase1 : ∀ (a b c d e f g h : Z.ℤ) → (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.+ 2) a) b) (Z._*_ (Z.- (Z.+ 1)) f)) (Z._*_ (Z.- (Z.+ 1)) h))) (Z._*_ (Z.- (Z.+ 2)) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ a (Z._*_ (Z.+ 3) b)) c) (Z._*_ (Z.- (Z.+ 1)) d)) (Z._*_ (Z.- (Z.+ 1)) f)) (Z._*_ (Z.- (Z.+ 1)) g)) (Z._*_ (Z.- (Z.+ 2)) h)))) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.+ 2) a) (Z._*_ (Z.+ 2) b)) (Z._*_ (Z.+ 3) c)) (Z._*_ (Z.- (Z.+ 1)) d)) (Z._*_ (Z.- (Z.+ 1)) e)) (Z._*_ (Z.- (Z.+ 1)) f)) (Z._*_ (Z.- (Z.+ 1)) g)) (Z._*_ (Z.- (Z.+ 3)) h)))) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ a (Z._*_ (Z.+ 2) b)) c) d) (Z._*_ (Z.- (Z.+ 1)) e)) (Z._*_ (Z.- (Z.+ 1)) f)) (Z._*_ (Z.- (Z.+ 1)) g)) (Z._*_ (Z.- (Z.+ 2)) h))) (Z._+_ (Z._+_ (Z._+_ (Z._+_ a b) f) (Z._*_ (Z.- (Z.+ 1)) g)) (Z._*_ (Z.- (Z.+ 1)) h))) (Z._+_ (Z._+_ b g) (Z._*_ (Z.- (Z.+ 1)) h))) (Z._*_ (Z.+ 2) (Z._+_ (Z._+_ (Z._+_ (Z._+_ a b) c) (Z._*_ (Z.- (Z.+ 1)) d)) (Z._*_ (Z.- (Z.+ 1)) f)))) ≡ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 1)) b)) f) h) (Z._*_ (Z.+ 3) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 2)) b)) (Z._*_ (Z.- (Z.+ 1)) c)) d) f) g) (Z._*_ (Z.+ 2) h)))) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 2)) a) (Z._*_ (Z.- (Z.+ 2)) b)) (Z._*_ (Z.- (Z.+ 2)) c)) d) e) f) g) (Z._*_ (Z.+ 3) h))) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 2)) b)) (Z._*_ (Z.- (Z.+ 1)) c)) e) f) g) (Z._*_ (Z.+ 2) h)))) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 1)) b)) g) h))) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._*_ (Z.- (Z.+ 1)) b) h))) (Z._*_ (Z.- (Z.+ 2)) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 1)) b)) (Z._*_ (Z.- (Z.+ 1)) c)) d) f) h)))
refinePhase1 a b c d e f g h = let open RingZ using (Κ; _⊕_; _⊗_; solve) in
  solve 8 (λ a b c d e f g h → ((((((((Κ (Z.- (Z.+ 1))) ⊗ (((((Κ (Z.+ 2)) ⊗ a) ⊕ b) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ h))) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ ((((((a ⊕ ((Κ (Z.+ 3)) ⊗ b)) ⊕ c) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ d)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ g)) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ h)))) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ (((((((((Κ (Z.+ 2)) ⊗ a) ⊕ ((Κ (Z.+ 2)) ⊗ b)) ⊕ ((Κ (Z.+ 3)) ⊗ c)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ d)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ e)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ g)) ⊕ ((Κ (Z.- (Z.+ 3))) ⊗ h)))) ⊕ (((((((a ⊕ ((Κ (Z.+ 2)) ⊗ b)) ⊕ c) ⊕ d) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ e)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ g)) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ h))) ⊕ ((((a ⊕ b) ⊕ f) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ g)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ h))) ⊕ ((b ⊕ g) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ h))) ⊕ ((Κ (Z.+ 2)) ⊗ ((((a ⊕ b) ⊕ c) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ d)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f)))) , (((((((((((Κ (Z.- (Z.+ 1))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ b)) ⊕ f) ⊕ h) ⊕ ((Κ (Z.+ 3)) ⊗ ((((((((Κ (Z.- (Z.+ 1))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ b)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ c)) ⊕ d) ⊕ f) ⊕ g) ⊕ ((Κ (Z.+ 2)) ⊗ h)))) ⊕ (((((((((Κ (Z.- (Z.+ 2))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ b)) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ c)) ⊕ d) ⊕ e) ⊕ f) ⊕ g) ⊕ ((Κ (Z.+ 3)) ⊗ h))) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ ((((((((Κ (Z.- (Z.+ 1))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ b)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ c)) ⊕ e) ⊕ f) ⊕ g) ⊕ ((Κ (Z.+ 2)) ⊗ h)))) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ (((((Κ (Z.- (Z.+ 1))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ b)) ⊕ g) ⊕ h))) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ (((Κ (Z.- (Z.+ 1))) ⊗ b) ⊕ h))) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ (((((((Κ (Z.- (Z.+ 1))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ b)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ c)) ⊕ d) ⊕ f) ⊕ h)))) refl a b c d e f g h

refinePhase2 : ∀ (a b c d e f g h : Z.ℤ) → (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 2)) (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.+ 2) a) b) (Z._*_ (Z.- (Z.+ 1)) f)) (Z._*_ (Z.- (Z.+ 1)) h))) (Z._*_ (Z.- (Z.+ 2)) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ a (Z._*_ (Z.+ 3) b)) c) (Z._*_ (Z.- (Z.+ 1)) d)) (Z._*_ (Z.- (Z.+ 1)) f)) (Z._*_ (Z.- (Z.+ 1)) g)) (Z._*_ (Z.- (Z.+ 2)) h)))) (Z._*_ (Z.- (Z.+ 2)) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.+ 2) a) (Z._*_ (Z.+ 2) b)) (Z._*_ (Z.+ 3) c)) (Z._*_ (Z.- (Z.+ 1)) d)) (Z._*_ (Z.- (Z.+ 1)) e)) (Z._*_ (Z.- (Z.+ 1)) f)) (Z._*_ (Z.- (Z.+ 1)) g)) (Z._*_ (Z.- (Z.+ 3)) h)))) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ a (Z._*_ (Z.+ 2) b)) c) d) (Z._*_ (Z.- (Z.+ 1)) e)) (Z._*_ (Z.- (Z.+ 1)) f)) (Z._*_ (Z.- (Z.+ 1)) g)) (Z._*_ (Z.- (Z.+ 2)) h))) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ a b) c) e) (Z._*_ (Z.- (Z.+ 1)) f)) (Z._*_ (Z.- (Z.+ 1)) g)) (Z._*_ (Z.- (Z.+ 2)) h))) (Z._+_ (Z._+_ (Z._+_ (Z._+_ a b) f) (Z._*_ (Z.- (Z.+ 1)) g)) (Z._*_ (Z.- (Z.+ 1)) h))) (Z._+_ (Z._+_ b g) (Z._*_ (Z.- (Z.+ 1)) h))) (Z._*_ (Z.+ 3) (Z._+_ (Z._+_ (Z._+_ (Z._+_ a b) c) (Z._*_ (Z.- (Z.+ 1)) d)) (Z._*_ (Z.- (Z.+ 1)) f)))) ≡ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.+ 2) (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 1)) b)) f) h)) (Z._*_ (Z.+ 2) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 2)) b)) (Z._*_ (Z.- (Z.+ 1)) c)) d) f) g) (Z._*_ (Z.+ 2) h)))) (Z._*_ (Z.+ 3) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 2)) a) (Z._*_ (Z.- (Z.+ 2)) b)) (Z._*_ (Z.- (Z.+ 2)) c)) d) e) f) g) (Z._*_ (Z.+ 3) h)))) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 2)) b)) (Z._*_ (Z.- (Z.+ 1)) c)) e) f) g) (Z._*_ (Z.+ 2) h)))) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 1)) b)) (Z._*_ (Z.- (Z.+ 1)) c)) f) g) (Z._*_ (Z.+ 2) h)))) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 1)) b)) g) h))) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._*_ (Z.- (Z.+ 1)) b) h))) (Z._*_ (Z.- (Z.+ 3)) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 1)) b)) (Z._*_ (Z.- (Z.+ 1)) c)) d) f) h)))
refinePhase2 a b c d e f g h = let open RingZ using (Κ; _⊕_; _⊗_; solve) in
  solve 8 (λ a b c d e f g h → (((((((((Κ (Z.- (Z.+ 2))) ⊗ (((((Κ (Z.+ 2)) ⊗ a) ⊕ b) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ h))) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ ((((((a ⊕ ((Κ (Z.+ 3)) ⊗ b)) ⊕ c) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ d)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ g)) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ h)))) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ (((((((((Κ (Z.+ 2)) ⊗ a) ⊕ ((Κ (Z.+ 2)) ⊗ b)) ⊕ ((Κ (Z.+ 3)) ⊗ c)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ d)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ e)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ g)) ⊕ ((Κ (Z.- (Z.+ 3))) ⊗ h)))) ⊕ (((((((a ⊕ ((Κ (Z.+ 2)) ⊗ b)) ⊕ c) ⊕ d) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ e)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ g)) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ h))) ⊕ ((((((a ⊕ b) ⊕ c) ⊕ e) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ g)) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ h))) ⊕ ((((a ⊕ b) ⊕ f) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ g)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ h))) ⊕ ((b ⊕ g) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ h))) ⊕ ((Κ (Z.+ 3)) ⊗ ((((a ⊕ b) ⊕ c) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ d)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f)))) , (((((((((Κ (Z.+ 2)) ⊗ (((((Κ (Z.- (Z.+ 1))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ b)) ⊕ f) ⊕ h)) ⊕ ((Κ (Z.+ 2)) ⊗ ((((((((Κ (Z.- (Z.+ 1))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ b)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ c)) ⊕ d) ⊕ f) ⊕ g) ⊕ ((Κ (Z.+ 2)) ⊗ h)))) ⊕ ((Κ (Z.+ 3)) ⊗ (((((((((Κ (Z.- (Z.+ 2))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ b)) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ c)) ⊕ d) ⊕ e) ⊕ f) ⊕ g) ⊕ ((Κ (Z.+ 3)) ⊗ h)))) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ ((((((((Κ (Z.- (Z.+ 1))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ b)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ c)) ⊕ e) ⊕ f) ⊕ g) ⊕ ((Κ (Z.+ 2)) ⊗ h)))) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ (((((((Κ (Z.- (Z.+ 1))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ b)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ c)) ⊕ f) ⊕ g) ⊕ ((Κ (Z.+ 2)) ⊗ h)))) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ (((((Κ (Z.- (Z.+ 1))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ b)) ⊕ g) ⊕ h))) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ (((Κ (Z.- (Z.+ 1))) ⊗ b) ⊕ h))) ⊕ ((Κ (Z.- (Z.+ 3))) ⊗ (((((((Κ (Z.- (Z.+ 1))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ b)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ c)) ⊕ d) ⊕ f) ⊕ h)))) refl a b c d e f g h

refinePhase3 : ∀ (a b c d e f g h : Z.ℤ) → (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.+ 2) a) b) (Z._*_ (Z.- (Z.+ 1)) f)) (Z._*_ (Z.- (Z.+ 1)) h))) (Z._*_ (Z.- (Z.+ 2)) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ a (Z._*_ (Z.+ 3) b)) c) (Z._*_ (Z.- (Z.+ 1)) d)) (Z._*_ (Z.- (Z.+ 1)) f)) (Z._*_ (Z.- (Z.+ 1)) g)) (Z._*_ (Z.- (Z.+ 2)) h)))) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.+ 2) a) (Z._*_ (Z.+ 2) b)) (Z._*_ (Z.+ 3) c)) (Z._*_ (Z.- (Z.+ 1)) d)) (Z._*_ (Z.- (Z.+ 1)) e)) (Z._*_ (Z.- (Z.+ 1)) f)) (Z._*_ (Z.- (Z.+ 1)) g)) (Z._*_ (Z.- (Z.+ 3)) h)))) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ a b) c) e) (Z._*_ (Z.- (Z.+ 1)) f)) (Z._*_ (Z.- (Z.+ 1)) g)) (Z._*_ (Z.- (Z.+ 2)) h))) (Z._+_ (Z._+_ (Z._+_ (Z._+_ a b) f) (Z._*_ (Z.- (Z.+ 1)) g)) (Z._*_ (Z.- (Z.+ 1)) h))) (Z._+_ (Z._+_ b g) (Z._*_ (Z.- (Z.+ 1)) h))) (Z._*_ (Z.+ 2) (Z._+_ (Z._+_ (Z._+_ (Z._+_ a b) c) (Z._*_ (Z.- (Z.+ 1)) d)) (Z._*_ (Z.- (Z.+ 1)) f)))) ≡ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 1)) b)) f) h) (Z._*_ (Z.+ 2) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 2)) b)) (Z._*_ (Z.- (Z.+ 1)) c)) d) f) g) (Z._*_ (Z.+ 2) h)))) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 2)) a) (Z._*_ (Z.- (Z.+ 2)) b)) (Z._*_ (Z.- (Z.+ 2)) c)) d) e) f) g) (Z._*_ (Z.+ 3) h))) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 2)) b)) (Z._*_ (Z.- (Z.+ 1)) c)) e) f) g) (Z._*_ (Z.+ 2) h))) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 1)) b)) (Z._*_ (Z.- (Z.+ 1)) c)) f) g) (Z._*_ (Z.+ 2) h)))) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 1)) b)) g) h))) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._*_ (Z.- (Z.+ 1)) b) h))) (Z._*_ (Z.- (Z.+ 2)) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 1)) b)) (Z._*_ (Z.- (Z.+ 1)) c)) d) f) h)))
refinePhase3 a b c d e f g h = let open RingZ using (Κ; _⊕_; _⊗_; solve) in
  solve 8 (λ a b c d e f g h → ((((((((Κ (Z.- (Z.+ 1))) ⊗ (((((Κ (Z.+ 2)) ⊗ a) ⊕ b) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ h))) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ ((((((a ⊕ ((Κ (Z.+ 3)) ⊗ b)) ⊕ c) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ d)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ g)) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ h)))) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ (((((((((Κ (Z.+ 2)) ⊗ a) ⊕ ((Κ (Z.+ 2)) ⊗ b)) ⊕ ((Κ (Z.+ 3)) ⊗ c)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ d)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ e)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ g)) ⊕ ((Κ (Z.- (Z.+ 3))) ⊗ h)))) ⊕ ((((((a ⊕ b) ⊕ c) ⊕ e) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ g)) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ h))) ⊕ ((((a ⊕ b) ⊕ f) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ g)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ h))) ⊕ ((b ⊕ g) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ h))) ⊕ ((Κ (Z.+ 2)) ⊗ ((((a ⊕ b) ⊕ c) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ d)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f)))) , ((((((((((((Κ (Z.- (Z.+ 1))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ b)) ⊕ f) ⊕ h) ⊕ ((Κ (Z.+ 2)) ⊗ ((((((((Κ (Z.- (Z.+ 1))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ b)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ c)) ⊕ d) ⊕ f) ⊕ g) ⊕ ((Κ (Z.+ 2)) ⊗ h)))) ⊕ (((((((((Κ (Z.- (Z.+ 2))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ b)) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ c)) ⊕ d) ⊕ e) ⊕ f) ⊕ g) ⊕ ((Κ (Z.+ 3)) ⊗ h))) ⊕ ((((((((Κ (Z.- (Z.+ 1))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ b)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ c)) ⊕ e) ⊕ f) ⊕ g) ⊕ ((Κ (Z.+ 2)) ⊗ h))) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ (((((((Κ (Z.- (Z.+ 1))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ b)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ c)) ⊕ f) ⊕ g) ⊕ ((Κ (Z.+ 2)) ⊗ h)))) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ (((((Κ (Z.- (Z.+ 1))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ b)) ⊕ g) ⊕ h))) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ (((Κ (Z.- (Z.+ 1))) ⊗ b) ⊕ h))) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ (((((((Κ (Z.- (Z.+ 1))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ b)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ c)) ⊕ d) ⊕ f) ⊕ h)))) refl a b c d e f g h

refinePhase4 : ∀ (a b c d e f g h : Z.ℤ) → (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.+ 2) a) b) (Z._*_ (Z.- (Z.+ 1)) f)) (Z._*_ (Z.- (Z.+ 1)) h))) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ a (Z._*_ (Z.+ 3) b)) c) (Z._*_ (Z.- (Z.+ 1)) d)) (Z._*_ (Z.- (Z.+ 1)) f)) (Z._*_ (Z.- (Z.+ 1)) g)) (Z._*_ (Z.- (Z.+ 2)) h)))) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.+ 2) a) (Z._*_ (Z.+ 2) b)) (Z._*_ (Z.+ 3) c)) (Z._*_ (Z.- (Z.+ 1)) d)) (Z._*_ (Z.- (Z.+ 1)) e)) (Z._*_ (Z.- (Z.+ 1)) f)) (Z._*_ (Z.- (Z.+ 1)) g)) (Z._*_ (Z.- (Z.+ 3)) h)))) (Z._+_ (Z._+_ (Z._+_ (Z._+_ a b) f) (Z._*_ (Z.- (Z.+ 1)) g)) (Z._*_ (Z.- (Z.+ 1)) h))) (Z._+_ (Z._+_ b g) (Z._*_ (Z.- (Z.+ 1)) h))) (Z._*_ (Z.+ 2) (Z._+_ (Z._+_ (Z._+_ (Z._+_ a b) c) (Z._*_ (Z.- (Z.+ 1)) d)) (Z._*_ (Z.- (Z.+ 1)) f)))) ≡ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 1)) b)) f) h) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 2)) b)) (Z._*_ (Z.- (Z.+ 1)) c)) d) f) g) (Z._*_ (Z.+ 2) h))) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 2)) a) (Z._*_ (Z.- (Z.+ 2)) b)) (Z._*_ (Z.- (Z.+ 2)) c)) d) e) f) g) (Z._*_ (Z.+ 3) h))) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 1)) b)) (Z._*_ (Z.- (Z.+ 1)) c)) f) g) (Z._*_ (Z.+ 2) h))) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 1)) b)) g) h))) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._*_ (Z.- (Z.+ 1)) b) h))) (Z._*_ (Z.- (Z.+ 2)) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 1)) b)) (Z._*_ (Z.- (Z.+ 1)) c)) d) f) h)))
refinePhase4 a b c d e f g h = let open RingZ using (Κ; _⊕_; _⊗_; solve) in
  solve 8 (λ a b c d e f g h → (((((((Κ (Z.- (Z.+ 1))) ⊗ (((((Κ (Z.+ 2)) ⊗ a) ⊕ b) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ h))) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ ((((((a ⊕ ((Κ (Z.+ 3)) ⊗ b)) ⊕ c) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ d)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ g)) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ h)))) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ (((((((((Κ (Z.+ 2)) ⊗ a) ⊕ ((Κ (Z.+ 2)) ⊗ b)) ⊕ ((Κ (Z.+ 3)) ⊗ c)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ d)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ e)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ g)) ⊕ ((Κ (Z.- (Z.+ 3))) ⊗ h)))) ⊕ ((((a ⊕ b) ⊕ f) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ g)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ h))) ⊕ ((b ⊕ g) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ h))) ⊕ ((Κ (Z.+ 2)) ⊗ ((((a ⊕ b) ⊕ c) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ d)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f)))) , (((((((((((Κ (Z.- (Z.+ 1))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ b)) ⊕ f) ⊕ h) ⊕ ((((((((Κ (Z.- (Z.+ 1))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ b)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ c)) ⊕ d) ⊕ f) ⊕ g) ⊕ ((Κ (Z.+ 2)) ⊗ h))) ⊕ (((((((((Κ (Z.- (Z.+ 2))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ b)) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ c)) ⊕ d) ⊕ e) ⊕ f) ⊕ g) ⊕ ((Κ (Z.+ 3)) ⊗ h))) ⊕ (((((((Κ (Z.- (Z.+ 1))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ b)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ c)) ⊕ f) ⊕ g) ⊕ ((Κ (Z.+ 2)) ⊗ h))) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ (((((Κ (Z.- (Z.+ 1))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ b)) ⊕ g) ⊕ h))) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ (((Κ (Z.- (Z.+ 1))) ⊗ b) ⊕ h))) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ (((((((Κ (Z.- (Z.+ 1))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ b)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ c)) ⊕ d) ⊕ f) ⊕ h)))) refl a b c d e f g h

refinePhase5 : ∀ (a b c d e f g h : Z.ℤ) → (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.+ 2) a) b) (Z._*_ (Z.- (Z.+ 1)) f)) (Z._*_ (Z.- (Z.+ 1)) h))) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ a (Z._*_ (Z.+ 3) b)) c) (Z._*_ (Z.- (Z.+ 1)) d)) (Z._*_ (Z.- (Z.+ 1)) f)) (Z._*_ (Z.- (Z.+ 1)) g)) (Z._*_ (Z.- (Z.+ 2)) h)))) (Z._+_ (Z._+_ b g) (Z._*_ (Z.- (Z.+ 1)) h))) (Z._+_ (Z._+_ (Z._+_ (Z._+_ a b) c) (Z._*_ (Z.- (Z.+ 1)) d)) (Z._*_ (Z.- (Z.+ 1)) f))) ≡ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 1)) b)) f) h) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 2)) b)) (Z._*_ (Z.- (Z.+ 1)) c)) d) f) g) (Z._*_ (Z.+ 2) h))) (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 1)) b)) g) h)) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._*_ (Z.- (Z.+ 1)) b) h))) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 1)) b)) (Z._*_ (Z.- (Z.+ 1)) c)) d) f) h)))
refinePhase5 a b c d e f g h = let open RingZ using (Κ; _⊕_; _⊗_; solve) in
  solve 8 (λ a b c d e f g h → (((((Κ (Z.- (Z.+ 1))) ⊗ (((((Κ (Z.+ 2)) ⊗ a) ⊕ b) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ h))) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ ((((((a ⊕ ((Κ (Z.+ 3)) ⊗ b)) ⊕ c) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ d)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ g)) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ h)))) ⊕ ((b ⊕ g) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ h))) ⊕ ((((a ⊕ b) ⊕ c) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ d)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f))) , (((((((((Κ (Z.- (Z.+ 1))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ b)) ⊕ f) ⊕ h) ⊕ ((((((((Κ (Z.- (Z.+ 1))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ b)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ c)) ⊕ d) ⊕ f) ⊕ g) ⊕ ((Κ (Z.+ 2)) ⊗ h))) ⊕ (((((Κ (Z.- (Z.+ 1))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ b)) ⊕ g) ⊕ h)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ (((Κ (Z.- (Z.+ 1))) ⊗ b) ⊕ h))) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ (((((((Κ (Z.- (Z.+ 1))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ b)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ c)) ⊕ d) ⊕ f) ⊕ h)))) refl a b c d e f g h

refinePhase6 : ∀ (a b c d e f g h : Z.ℤ) → (Z._+_ (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ a (Z._*_ (Z.+ 3) b)) c) (Z._*_ (Z.- (Z.+ 1)) d)) (Z._*_ (Z.- (Z.+ 1)) f)) (Z._*_ (Z.- (Z.+ 1)) g)) (Z._*_ (Z.- (Z.+ 2)) h))) (Z._+_ (Z._+_ (Z._+_ (Z._+_ a b) c) (Z._*_ (Z.- (Z.+ 1)) d)) (Z._*_ (Z.- (Z.+ 1)) f))) ≡ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 2)) b)) (Z._*_ (Z.- (Z.+ 1)) c)) d) f) g) (Z._*_ (Z.+ 2) h)) (Z._+_ (Z._*_ (Z.- (Z.+ 1)) b) h)) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 1)) b)) (Z._*_ (Z.- (Z.+ 1)) c)) d) f) h)))
refinePhase6 a b c d e f g h = let open RingZ using (Κ; _⊕_; _⊗_; solve) in
  solve 8 (λ a b c d e f g h → (((Κ (Z.- (Z.+ 1))) ⊗ ((((((a ⊕ ((Κ (Z.+ 3)) ⊗ b)) ⊕ c) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ d)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ g)) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ h))) ⊕ ((((a ⊕ b) ⊕ c) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ d)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f))) , ((((((((((Κ (Z.- (Z.+ 1))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ b)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ c)) ⊕ d) ⊕ f) ⊕ g) ⊕ ((Κ (Z.+ 2)) ⊗ h)) ⊕ (((Κ (Z.- (Z.+ 1))) ⊗ b) ⊕ h)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ (((((((Κ (Z.- (Z.+ 1))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ b)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ c)) ⊕ d) ⊕ f) ⊕ h)))) refl a b c d e f g h

refinePhase7 : ∀ (a b c d e f g h : Z.ℤ) → (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.+ 2) a) b) (Z._*_ (Z.- (Z.+ 1)) f)) (Z._*_ (Z.- (Z.+ 1)) h))) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ a (Z._*_ (Z.+ 3) b)) c) (Z._*_ (Z.- (Z.+ 1)) d)) (Z._*_ (Z.- (Z.+ 1)) f)) (Z._*_ (Z.- (Z.+ 1)) g)) (Z._*_ (Z.- (Z.+ 2)) h)))) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.+ 2) a) (Z._*_ (Z.+ 2) b)) (Z._*_ (Z.+ 3) c)) (Z._*_ (Z.- (Z.+ 1)) d)) (Z._*_ (Z.- (Z.+ 1)) e)) (Z._*_ (Z.- (Z.+ 1)) f)) (Z._*_ (Z.- (Z.+ 1)) g)) (Z._*_ (Z.- (Z.+ 3)) h)))) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ a (Z._*_ (Z.+ 2) b)) c) d) (Z._*_ (Z.- (Z.+ 1)) e)) (Z._*_ (Z.- (Z.+ 1)) f)) (Z._*_ (Z.- (Z.+ 1)) g)) (Z._*_ (Z.- (Z.+ 2)) h))) (Z._+_ (Z._+_ (Z._+_ (Z._+_ a b) f) (Z._*_ (Z.- (Z.+ 1)) g)) (Z._*_ (Z.- (Z.+ 1)) h))) (Z._+_ (Z._+_ (Z._+_ (Z._+_ a b) c) (Z._*_ (Z.- (Z.+ 1)) d)) (Z._*_ (Z.- (Z.+ 1)) f))) ≡ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 1)) b)) f) h) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 2)) b)) (Z._*_ (Z.- (Z.+ 1)) c)) d) f) g) (Z._*_ (Z.+ 2) h))) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 2)) a) (Z._*_ (Z.- (Z.+ 2)) b)) (Z._*_ (Z.- (Z.+ 2)) c)) d) e) f) g) (Z._*_ (Z.+ 3) h))) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 2)) b)) (Z._*_ (Z.- (Z.+ 1)) c)) e) f) g) (Z._*_ (Z.+ 2) h)))) (Z._*_ (Z.- (Z.+ 1)) (Z._+_ (Z._+_ (Z._+_ (Z._*_ (Z.- (Z.+ 1)) a) (Z._*_ (Z.- (Z.+ 1)) b)) g) h)))
refinePhase7 a b c d e f g h = let open RingZ using (Κ; _⊕_; _⊗_; solve) in
  solve 8 (λ a b c d e f g h → (((((((Κ (Z.- (Z.+ 1))) ⊗ (((((Κ (Z.+ 2)) ⊗ a) ⊕ b) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ h))) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ ((((((a ⊕ ((Κ (Z.+ 3)) ⊗ b)) ⊕ c) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ d)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ g)) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ h)))) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ (((((((((Κ (Z.+ 2)) ⊗ a) ⊕ ((Κ (Z.+ 2)) ⊗ b)) ⊕ ((Κ (Z.+ 3)) ⊗ c)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ d)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ e)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ g)) ⊕ ((Κ (Z.- (Z.+ 3))) ⊗ h)))) ⊕ (((((((a ⊕ ((Κ (Z.+ 2)) ⊗ b)) ⊕ c) ⊕ d) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ e)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ g)) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ h))) ⊕ ((((a ⊕ b) ⊕ f) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ g)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ h))) ⊕ ((((a ⊕ b) ⊕ c) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ d)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ f))) , (((((((((Κ (Z.- (Z.+ 1))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ b)) ⊕ f) ⊕ h) ⊕ ((((((((Κ (Z.- (Z.+ 1))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ b)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ c)) ⊕ d) ⊕ f) ⊕ g) ⊕ ((Κ (Z.+ 2)) ⊗ h))) ⊕ (((((((((Κ (Z.- (Z.+ 2))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ b)) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ c)) ⊕ d) ⊕ e) ⊕ f) ⊕ g) ⊕ ((Κ (Z.+ 3)) ⊗ h))) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ ((((((((Κ (Z.- (Z.+ 1))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 2))) ⊗ b)) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ c)) ⊕ e) ⊕ f) ⊕ g) ⊕ ((Κ (Z.+ 2)) ⊗ h)))) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ (((((Κ (Z.- (Z.+ 1))) ⊗ a) ⊕ ((Κ (Z.- (Z.+ 1))) ⊗ b)) ⊕ g) ⊕ h)))) refl a b c d e f g h

refinePhase : (x : V8 Z.ℤ) → (phaseZ (refineZ x)) ≡ (refineZ (phaseZ x))
refinePhase (v8 a b c d e f g h) = v8Cong
  (refinePhase0 a b c d e f g h)
  (refinePhase1 a b c d e f g h)
  (refinePhase2 a b c d e f g h)
  (refinePhase3 a b c d e f g h)
  (refinePhase4 a b c d e f g h)
  (refinePhase5 a b c d e f g h)
  (refinePhase6 a b c d e f g h)
  (refinePhase7 a b c d e f g h)

module LatticeCube = Cube.ArithmeticActionCube (V8 Z.ℤ)
  inflateZ refineZ phaseZ inflateRefine inflatePhase refinePhase

-- Existing antipodal identity on each original rational Eisenstein pair.
Probe : Set
Probe = E.Eisenstein × E.Eisenstein

record FourProbes : Set where
  constructor four
  field
    first second third fourth : Probe

probe : E.Eisenstein → Probe
probe x = Direction.coarse x , Direction.coarse (Source.anti x)

readProbe : Probe → E.Eisenstein
readProbe (a , b) = Direction.sub a b

pairProbes : V8 Q.ℚ → FourProbes
pairProbes (v8 a b c d e f g h) = four
  (probe (E.eisenstein a b)) (probe (E.eisenstein c d))
  (probe (E.eisenstein e f)) (probe (E.eisenstein g h))

readPairs : FourProbes → V8 Q.ℚ
readPairs (four p q r s) with readProbe p | readProbe q | readProbe r | readProbe s
... | E.eisenstein a b | E.eisenstein c d | E.eisenstein e f | E.eisenstein g h = v8 a b c d e f g h

readPairProbes : (x : V8 Q.ℚ) → readPairs (pairProbes x) ≡ x
readPairProbes (v8 a b c d e f g h)
  rewrite Source.antipodalExact (E.eisenstein a b)
        | Source.antipodalExact (E.eisenstein c d)
        | Source.antipodalExact (E.eisenstein e f)
        | Source.antipodalExact (E.eisenstein g h) = refl

observe : V8 Q.ℚ → FourProbes
observe x = pairProbes (encodeQ x)

reopen : FourProbes → V8 Q.ℚ
reopen p = decodeQ (readPairs p)

reopenExact : (x : V8 Q.ℚ) → reopen (observe x) ≡ x
reopenExact x = trans (cong decodeQ (readPairProbes (encodeQ x))) (decodeEncodeQ x)

-- This is the actual rational extension of the integer module chart;
-- no assertion that the ordered observer descends modulo 3.

------------------------------------------------------------------------
-- Exact integral common-mode readback, with no illicit division by 3.
-- Original pullback in DirectionalArithmeticResidualWeld20261206.md.
------------------------------------------------------------------------

record Triple : Set where
  constructor triple
  field
    firstRaw secondRaw thirdRaw : Z.ℤ
open Triple

record Common : Set where
  constructor common
  field
    total differenceA differenceB carry : Z.ℤ
    compatible : total ≡ Z._+_ (Z._+_ differenceA differenceB)
                               (Z._*_ (Z.+ 3) carry)
open Common

commonIdentity : ∀ a b c →
  Z._+_ (Z._+_ a b) c ≡
  Z._+_ (Z._+_ (Z._-_ a c) (Z._-_ b c)) (Z._*_ (Z.+ 3) c)
commonIdentity a b c =
  let open RingZ using (Κ; _⊕_; _⊝_; _⊗_; solve) in
  solve 3 (λ a b c → ((a ⊕ b) ⊕ c) , (((a ⊝ c) ⊕ (b ⊝ c)) ⊕ ((Κ (Z.+ 3)) ⊗ c))) refl a b c

commonEncode : Triple → Common
commonEncode (triple a b c) = common
  (Z._+_ (Z._+_ a b) c) (Z._-_ a c) (Z._-_ b c) c (commonIdentity a b c)

commonDecode : Common → Triple
commonDecode p = triple (Z._+_ (differenceA p) (carry p))
                        (Z._+_ (differenceB p) (carry p)) (carry p)

commonCancel : ∀ a c → Z._+_ (Z._-_ a c) c ≡ a
commonCancel a c = let open RingZ using (_⊕_; _⊝_; solve) in
  solve 2 (λ a c → ((a ⊝ c) ⊕ c) , a) refl a c

commonLeft : (x : Triple) → commonDecode (commonEncode x) ≡ x
commonLeft (triple a b c) rewrite commonCancel a c | commonCancel b c = refl

commonTotal : ∀ a b k →
  Z._+_ (Z._+_ (Z._+_ a k) (Z._+_ b k)) k ≡
  Z._+_ (Z._+_ a b) (Z._*_ (Z.+ 3) k)
commonTotal a b k =
  let open RingZ using (Κ; _⊕_; _⊗_; solve) in
  solve 3 (λ a b k → (((a ⊕ k) ⊕ (b ⊕ k)) ⊕ k) ,
                       ((a ⊕ b) ⊕ ((Κ (Z.+ 3)) ⊗ k))) refl a b k

commonDifference : ∀ a k → Z._-_ (Z._+_ a k) k ≡ a
commonDifference a k = let open RingZ using (_⊕_; _⊝_; solve) in
  solve 2 (λ a k → ((a ⊕ k) ⊝ k) , a) refl a k

-- Right round trip on all data coordinates (not equality of proof fields).
commonRightTotal : (p : Common) → total (commonEncode (commonDecode p)) ≡ total p
commonRightTotal (common s a b k proof) = trans (commonTotal a b k) (sym proof)

commonRightA : (p : Common) → differenceA (commonEncode (commonDecode p)) ≡ differenceA p
commonRightA (common s a b k proof) = commonDifference a k

commonRightB : (p : Common) → differenceB (commonEncode (commonDecode p)) ≡ differenceB p
commonRightB (common s a b k proof) = commonDifference b k

commonRightCarry : (p : Common) → carry (commonEncode (commonDecode p)) ≡ carry p
commonRightCarry p = refl

record FourTriples : Set where
  constructor triples
  field
    raw₁ raw₂ raw₃ raw₄ : Triple

record FourCommon : Set where
  constructor commons
  field
    common₁ common₂ common₃ common₄ : Common

encodeCommon : FourTriples → FourCommon
encodeCommon (triples a b c d) = commons
  (commonEncode a) (commonEncode b) (commonEncode c) (commonEncode d)

decodeCommon : FourCommon → FourTriples
decodeCommon (commons a b c d) = triples
  (commonDecode a) (commonDecode b) (commonDecode c) (commonDecode d)

commonFourLeft : (x : FourTriples) → decodeCommon (encodeCommon x) ≡ x
commonFourLeft (triples a b c d)
  rewrite commonLeft a | commonLeft b | commonLeft c | commonLeft d = refl

commonLattice : FourCommon → V8 Z.ℤ
commonLattice (commons a b c d) = decodeZ (v8
  (differenceA a) (differenceB a) (differenceA b) (differenceB b)
  (differenceA c) (differenceB c) (differenceA d) (differenceB d))

commonLatticeRead : (x : FourCommon) →
  encodeZ (commonLattice x) ≡
    v8 (differenceA (FourCommon.common₁ x)) (differenceB (FourCommon.common₁ x))
       (differenceA (FourCommon.common₂ x)) (differenceB (FourCommon.common₂ x))
       (differenceA (FourCommon.common₃ x)) (differenceB (FourCommon.common₃ x))
       (differenceA (FourCommon.common₄ x)) (differenceB (FourCommon.common₄ x))
commonLatticeRead (commons a b c d) = encodeDecodeZ (v8
  (differenceA a) (differenceB a) (differenceA b) (differenceB b)
  (differenceA c) (differenceB c) (differenceA d) (differenceB d))
