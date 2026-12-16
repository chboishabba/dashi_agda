module DASHI.Reasoning.ZetaFaceReopeningExact where

-- DASHI extension, 2026-12-13. The original C3Phase carrier and
-- ZetaRetainedPacketExact are reused. Classical finite contrast /
-- marginal decomposition and Fourier inversion; see analytical ledger.
-- Source-written, kernel pending.
open import DASHI.Core.Prelude using
  (Bool; false; true; ⊥; []; _∷_; _≡_; refl; sym; trans; cong)
open import Data.Rational.Base using (ℚ; _+_; _-_)
open import Data.Rational.Tactic.RingSolver using (solve)
import DASHI.Algebra.TriadicDepthOneCharacters as P
import DASHI.Reasoning.ZetaRetainedPacketExact as Z

Phase : Set
Phase = P.C3Phase

Line : Set
Line = Phase → ℚ

lineSum : Line → ℚ
lineSum f = (f P.phase0 + f P.phase1) + f P.phase2

fill : ℚ → ℚ → ℚ → Line
fill a b n P.phase0 = a
fill a b n P.phase1 = b
fill a b n P.phase2 = (n - a) - b

fillExact : (f : Line) (x : Phase) →
  fill (f P.phase0) (f P.phase1) (lineSum f) x ≡ f x
fillExact f P.phase0 = refl
fillExact f P.phase1 = refl
fillExact f P.phase2 = arithmetic (f P.phase0) (f P.phase1) (f P.phase2)
  where
  arithmetic : (a b c : ℚ) → ((((a + b) + c) - a) - b) ≡ c
  arithmetic a b c = solve (a ∷ b ∷ c ∷ [])

fillCong : {a b n a' b' n' : ℚ} →
  a ≡ a' → b ≡ b' → n ≡ n' → (x : Phase) →
  fill a b n x ≡ fill a' b' n' x
fillCong refl refl refl x = refl

select : Bool → Phase
select false = P.phase0
select true = P.phase1

Cube : Set
Cube = Phase → Phase → Phase → ℚ

record Boundary : Set where
  field
    yz xz xy : Phase → Phase → ℚ
    anchors : Bool → Bool → Bool → ℚ

open Boundary public

observe : Cube → Boundary
observe f = record
  { yz = λ y z → lineSum (λ x → f x y z)
  ; xz = λ x z → lineSum (λ y → f x y z)
  ; xy = λ x y → lineSum (λ z → f x y z)
  ; anchors = λ a b c → f (select a) (select b) (select c)
  }

-- One axis at a time: the first two coordinates of each line are
-- already available at the previous stage. No equality of functions
-- or proof irrelevance is assumed.
partialX : Boundary → Phase → Bool → Bool → ℚ
partialX d x b c =
  fill (anchors d false b c) (anchors d true b c)
    (yz d (select b) (select c)) x

partialY : Boundary → Phase → Phase → Bool → ℚ
partialY d x y c =
  fill (partialX d x false c) (partialX d x true c)
    (xz d x (select c)) y

reopen : Boundary → Cube
reopen d x y z =
  fill (partialY d x y false) (partialY d x y true) (xy d x y) z

partialXExact : (f : Cube) (x : Phase) (b c : Bool) →
  partialX (observe f) x b c ≡ f x (select b) (select c)
partialXExact f x b c =
  fillExact (λ t → f t (select b) (select c)) x

partialYExact : (f : Cube) (x y : Phase) (c : Bool) →
  partialY (observe f) x y c ≡ f x y (select c)
partialYExact f x y c =
  trans
    (fillCong (partialXExact f x false c)
      (partialXExact f x true c) refl y)
    (fillExact (λ t → f x t (select c)) y)

reopenExact : (f : Cube) (x y z : Phase) →
  reopen (observe f) x y z ≡ f x y z
reopenExact f x y z =
  trans
    (fillCong (partialYExact f x y false)
      (partialYExact f x y true) refl z)
    (fillExact (λ t → f x y t) z)

record SameBoundary (d e : Boundary) : Set where
  field
    sameYZ : ∀ y z → yz d y z ≡ yz e y z
    sameXZ : ∀ x z → xz d x z ≡ xz e x z
    sameXY : ∀ x y → xy d x y ≡ xy e x y
    sameAnchors : ∀ a b c → anchors d a b c ≡ anchors e a b c

open SameBoundary public

partialXCong : {d e : Boundary} → SameBoundary d e →
  (x : Phase) (b c : Bool) → partialX d x b c ≡ partialX e x b c
partialXCong p x b c =
  fillCong (sameAnchors p false b c) (sameAnchors p true b c)
    (sameYZ p (select b) (select c)) x

partialYCong : {d e : Boundary} → SameBoundary d e →
  (x y : Phase) (c : Bool) → partialY d x y c ≡ partialY e x y c
partialYCong p x y c =
  fillCong (partialXCong p x false c) (partialXCong p x true c)
    (sameXZ p x (select c)) y

reopenCong : {d e : Boundary} → SameBoundary d e →
  (x y z : Phase) → reopen d x y z ≡ reopen e x y z
reopenCong p x y z =
  fillCong (partialYCong p x y false) (partialYCong p x y true)
    (sameXY p x y) z

boundarySeparates : (f g : Cube) →
  SameBoundary (observe f) (observe g) →
  (x y z : Phase) → f x y z ≡ g x y z
boundarySeparates f g p x y z =
  trans (sym (reopenExact f x y z))
    (trans (reopenCong p x y z) (reopenExact g x y z))

-- Three individually inhabited pair relations with identical unary
-- projections may be impossible to glue. This is the support-level
-- certificate; nonnegative marginal weights imply this support guard.
record ClosedSeam (x y z : Phase) : Set where
  field
    xyEqual : x ≡ y
    yzEqual : y ≡ z
    xzAdvance : Z.step Z.advance x ≡ z

noClosedSeam : (x y z : Phase) → ClosedSeam x y z → ⊥
noClosedSeam x y z s =
  Z.advanceNoFixed x
    (trans (ClosedSeam.xzAdvance s)
      (sym (trans (ClosedSeam.xyEqual s) (ClosedSeam.yzEqual s))))
