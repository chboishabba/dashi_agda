{-# OPTIONS --safe #-}
module DASHI.Physics.YangMills.YMOverlapCrossTransport where

-- Johl Brown / DASHI, ChatGPT-assisted, 14 December 2026.
-- Finite rational spectral calculation extending TG140 OD2 and TG141 OG1–4
-- at 5a58e8d0 (Docs/physics/YMClayP408OverlapLoopGram20261214.md).
-- Wilson, Confinement of quarks, DOI 10.1103/PhysRevD.10.2445 and
-- Lüscher, Construction of a selfadjoint, strictly positive transfer matrix
-- for Euclidean lattice gauge theories, DOI 10.1007/BF01614090, give the
-- physical context. The cross-cost calculation below is a DASHI derivation.
-- No assertion of spectral realization, uniform decay or a continuum limit.

open import Data.List.Base using (List; []; _∷_)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _-_; _*_)
open import Data.Rational.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:-_; _:*_; _:=_; con)
open import Relation.Binary.PropositionalEquality using
  (_≡_; refl; trans; cong; cong₂; sym)

square four : ℚ → ℚ
square x = x * x
four x = (x + x) + (x + x)

-- One entry (i,k) in a real transfer eigenbasis. For b even and
-- u,v ≥ b/2 take s=λᵢ^(b/2), t=λₖ^(b/2) and absorb the common
-- normalization in h=λᵢ^(u-b/2) Hᵢₖ λₖ^(v-b/2)/√Z.
-- All three numbers are free rational inputs. No inverse is taken.
record Mode : Set where
  constructor mode
  field s t h : ℚ

left right middle : Mode → ℚ → ℚ
left   (mode s t h) z = square s * z
right  (mode s t h) z = square t * z
middle (mode s t h) z = (s * t) * z

-- The commutator uses t² − s². The matching test has the opposite
-- sign to the midpoint. Reversing that sign would give response −E.
first midpoint test : Mode → ℚ
first (mode s t h) = square (s * t) * ((square t - square s) * h)
midpoint (mode s t h) = (s * t) * (square (square t - square s) * h)
test (mode s t h) = (square s - square t) * ((square t - square s) * h)

shift : ∀ x → left x (first x) - right x (first x) ≡ middle x (middle x (test x))
shift (mode s t h) =
  solve 5 (λ a b c d p →
    (a :* ((c :* c) :* (d :* p))) :- (b :* ((c :* c) :* (d :* p)))
      := c :* (c :* ((a :- b) :* (d :* p))))
    refl (square s) (square t) (s * t) (square t - square s) h

half-shift : ∀ x → middle x (test x) ≡ 0ℚ - midpoint x
half-shift (mode s t h) =
  solve 4 (λ a b c p →
    c :* ((a :- b) :* ((b :- a) :* p))
      := con 0ℚ :- (c :* (((b :- a) :* (b :- a)) :* p)))
    refl (square s) (square t) (s * t) h

-- The mixed cost is a Gram pairing in the half-shift chart.
cross : Mode → ℚ → ℚ → ℚ
cross x z w = left x z * right x w

gram : ∀ x z w → cross x z w ≡ middle x z * middle x w
gram (mode s t h) z w =
  solve 4 (λ a b p q →
    ((a :* a) :* p) :* ((b :* b) :* q)
      := ((a :* b) :* p) :* ((a :* b) :* q))
    refl s t z w

response : Mode → ℚ → ℚ
response x z = (left x (first x) - right x (first x)) * z

represent : ∀ x z → response x z ≡ (0ℚ - midpoint x) * middle x z
represent x@(mode s t h) z =
  trans (cong (λ r → r * z) (shift x))
    (trans (solve 3 (λ c p q → (c :* p) :* q := p :* (c :* q))
      refl (s * t) (middle x (test x)) z)
      (cong (λ r → r * middle x z) (half-shift x)))

neg-square : ∀ y → square (0ℚ - y) ≡ square y
neg-square y =
  solve 1 (λ p → (con 0ℚ :- p) :* (con 0ℚ :- p) := p :* p) refl y

-- A list may include every matrix entry, degeneracies and zero modes.
total : List Mode → (Mode → ℚ) → ℚ
total [] f = 0ℚ
total (x ∷ xs) f = f x + total xs f

sum-cong : ∀ xs (f g : Mode → ℚ) → (∀ x → f x ≡ g x) →
  total xs f ≡ total xs g
sum-cong [] f g eq = refl
sum-cong (x ∷ xs) f g eq = cong₂ _+_ (eq x) (sum-cong xs f g eq)

energy : List Mode → ℚ
energy xs = total xs (λ x → square (midpoint x))

exact-response : ∀ xs → total xs (λ x → response x (test x)) ≡ energy xs
exact-response xs = sum-cong xs (λ x → response x (test x))
  (λ x → square (midpoint x)) λ x →
    trans (represent x (test x))
      (trans (cong (λ r → (0ℚ - midpoint x) * r) (half-shift x))
        (neg-square (midpoint x)))

exact-cost : ∀ xs → total xs (λ x → cross x (test x) (test x)) ≡ energy xs
exact-cost xs = sum-cong xs (λ x → cross x (test x) (test x))
  (λ x → square (midpoint x)) λ x →
    trans (gram x (test x) (test x))
      (trans (cong square (half-shift x)) (neg-square (midpoint x)))

-- Recover the cross term from the difference of two squared costs.
-- This identity is also valid before changing to spectral coordinates.
plusCost minusCost crossCost : List Mode → (Mode → ℚ) → ℚ
plusCost xs z = total xs (λ x → square (left x (z x) + right x (z x)))
minusCost xs z = total xs (λ x → square (left x (z x) - right x (z x)))
crossCost xs z = total xs (λ x → cross x (z x) (z x))

polarize : ∀ xs z → plusCost xs z - minusCost xs z ≡ four (crossCost xs z)
polarize [] z = refl
polarize (x ∷ xs) z =
  trans (solve 4 (λ a b p q →
          (((a :+ b) :* (a :+ b)) :+ p) :- (((a :- b) :* (a :- b)) :+ q)
            := (((a :* b) :+ (a :* b)) :+ ((a :* b) :+ (a :* b))) :+ (p :- q))
          refl (left x (z x)) (right x (z x)) (plusCost xs z) (minusCost xs z))
    (trans (cong (λ r → four (cross x (z x) (z x)) + r) (polarize xs z))
      (solve 2 (λ a b →
        ((a :+ a) :+ (a :+ a)) :+ ((b :+ b) :+ (b :+ b))
          := (((a :+ b) :+ (a :+ b)) :+ ((a :+ b) :+ (a :+ b))))
        refl (cross x (z x) (z x)) (crossCost xs z)))

-- For every candidate the lost objective is exactly the transported
-- squared error. This also locates non-uniqueness on null modes.
loss : Mode → ℚ → ℚ
loss x z = square (middle x z + midpoint x)

complete-square : ∀ x z →
  square (midpoint x) + cross x z z ≡
  (response x z + response x z) + loss x z
complete-square x z =
  trans (cong (λ r → square (midpoint x) + r) (gram x z z))
    (trans (solve 2 (λ y t →
      (y :* y) :+ (t :* t)
        := (((con 0ℚ :- y) :* t) :+ ((con 0ℚ :- y) :* t)) :+ ((t :+ y) :* (t :+ y)))
      refl (midpoint x) (middle x z))
      (cong (λ r → (r + r) + loss x z) (sym (represent x z))))
