module DASHI.Geometry.SSP369CylinderPathOperatorExact where

-- Literal rational graph stencil on the existing rank-one radix address.
-- Standard product graph eigenmodes; no physical or periodic identification.
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_)
import Data.Rational.Base as Q
import Data.Rational.Properties as RP
open import Data.Rational.Solver using (module +-*-Solver)
open +-*-Solver using (solve; con; _:+_; _:*_; :-_; _:=_)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; trans; sym)
import DASHI.Foundations.RecursiveRadixHypervoxel as H
import DASHI.Geometry.SSP369CylinderPathChartExact as C

open H using (Axis3; axis-low; axis-mid; axis-high; address-root; address-refine; block-cons; block-root)

Site : Nat → Set
Site = H.TernaryAddress 1

Field : Nat → Set
Field n = Site n → ℚ

append : ∀ {n} → Site n → Axis3 → Site (suc n)
append p a = address-refine p (C.oneBlock a)

neg : ℚ → ℚ
neg = Q.-_

diff : ℚ → ℚ → ℚ
diff a b = a + neg b

two three : ℚ
two = 1ℚ + 1ℚ
three = two + 1ℚ

axisNeighbours : Axis3 → List Axis3
axisNeighbours axis-low = axis-mid ∷ []
axisNeighbours axis-mid = axis-low ∷ axis-high ∷ []
axisNeighbours axis-high = axis-mid ∷ []

neighbours : ∀ {n} → Site n → List (Site n)
neighbours address-root = []
neighbours (address-refine p (block-cons a block-root)) =
  map (λ q → append q a) (neighbours p) ++
  map (append p) (axisNeighbours a)

sum : ∀ {A : Set} → (A → ℚ) → List A → ℚ
sum f [] = 0ℚ
sum f (x ∷ xs) = f x + sum f xs

sumAppend : ∀ {A : Set} (f : A → ℚ) xs ys →
  sum f (xs ++ ys) ≡ sum f xs + sum f ys
sumAppend f [] ys = sym (RP.+-identityˡ (sum f ys))
sumAppend f (x ∷ xs) ys rewrite sumAppend f xs ys =
  sym (RP.+-assoc (f x) (sum f xs) (sum f ys))

sumMap : ∀ {A B : Set} (f : B → ℚ) (g : A → B) xs →
  sum f (map g xs) ≡ sum (λ x → f (g x)) xs
sumMap f g [] = refl
sumMap f g (x ∷ xs) rewrite sumMap f g xs = refl

axisLap : (Axis3 → ℚ) → Axis3 → ℚ
axisLap f a = sum (λ b → diff (f a) (f b)) (axisNeighbours a)

graphLap : ∀ {n} → Field n → Field n
graphLap f p = sum (λ q → diff (f p) (f q)) (neighbours p)

-- Kronecker sum as a field operator, not a dense matrix.
lap : ∀ {n} → Field n → Field n
lap f address-root = 0ℚ
lap f (address-refine p (block-cons a block-root)) =
  lap (λ q → f (append q a)) p +
  axisLap (λ b → f (append p b)) a

graphExact : ∀ {n} (f : Field n) p → graphLap f p ≡ lap f p
graphExact f address-root = refl
graphExact f (address-refine p (block-cons a block-root))
  rewrite sumAppend (λ q → diff (f (append p a)) (f q))
    (map (λ q → append q a) (neighbours p)) (map (append p) (axisNeighbours a))
  | sumMap (λ q → diff (f (append p a)) (f q)) (λ q → append q a) (neighbours p)
  | sumMap (λ q → diff (f (append p a)) (f q)) (append p) (axisNeighbours a)
  | graphExact (λ q → f (append q a)) p = refl

-- Local row eigenvectors (the same order as the reference pathV).
row : Axis3 → Axis3 → ℚ
row axis-low _ = 1ℚ
row axis-mid axis-low = 1ℚ
row axis-mid axis-mid = 0ℚ
row axis-mid axis-high = neg 1ℚ
row axis-high axis-low = 1ℚ
row axis-high axis-mid = neg two
row axis-high axis-high = 1ℚ

eigen : Axis3 → ℚ
eigen axis-low = 0ℚ
eigen axis-mid = 1ℚ
eigen axis-high = three

axisEigen : ∀ e a → axisLap (row e) a ≡ eigen e * row e a
axisEigen axis-low axis-low = refl
axisEigen axis-low axis-mid = refl
axisEigen axis-low axis-high = refl
axisEigen axis-mid axis-low = refl
axisEigen axis-mid axis-mid = refl
axisEigen axis-mid axis-high = refl
axisEigen axis-high axis-low = refl
axisEigen axis-high axis-mid = refl
axisEigen axis-high axis-high = refl

diffScale : ∀ a b c → diff (a * c) (b * c) ≡ diff a b * c
diffScale a b c = solve 3 (λ a b c →
  (a :* c) :+ (:- (b :* c)) := (a :+ (:- b)) :* c) refl a b c

sumScale : ∀ {A : Set} (f : A → ℚ) xs c →
  sum (λ x → f x * c) xs ≡ sum f xs * c
sumScale f [] c = sym (RP.*-zeroˡ c)
sumScale f (x ∷ xs) c rewrite sumScale f xs c =
  solve 3 (λ a b c → a :* c :+ b :* c := (a :+ b) :* c) refl (f x) (sum f xs) c

scaledGraphSum : ∀ {A : Set} (f : A → ℚ) p xs c →
  sum (λ q → diff (f p * c) (f q * c)) xs ≡
  sum (λ q → diff (f p) (f q)) xs * c
scaledGraphSum f p [] c = sym (RP.*-zeroˡ c)
scaledGraphSum f p (q ∷ qs) c
  rewrite diffScale (f p) (f q) c | scaledGraphSum f p qs c =
  solve 3 (λ a b c → a :* c :+ b :* c := (a :+ b) :* c) refl
    (diff (f p) (f q)) (sum (λ x → diff (f p) (f x)) qs) c

lapScale : ∀ {n} (f : Field n) p c →
  lap (λ q → f q * c) p ≡ lap f p * c
lapScale f p c = trans (sym (graphExact (λ q → f q * c) p))
  (trans (scaledGraphSum f p (neighbours p) c)
    (cong (λ z → z * c) (graphExact f p)))

-- Left scaling needed for the last-axis factor of a product eigenmode.
diffScaleLeft : ∀ a b c → diff (c * a) (c * b) ≡ c * diff a b
diffScaleLeft a b c = solve 3 (λ a b c →
  (c :* a) :+ (:- (c :* b)) := c :* (a :+ (:- b))) refl a b c

scaleLeftSum : ∀ {A : Set} (f : A → ℚ) p xs c →
  sum (λ q → diff (c * f p) (c * f q)) xs ≡
  c * sum (λ q → diff (f p) (f q)) xs
scaleLeftSum f p [] c = sym (RP.*-zeroʳ c)
scaleLeftSum f p (q ∷ qs) c
  rewrite diffScaleLeft (f p) (f q) c | scaleLeftSum f p qs c =
  solve 3 (λ a b c → c :* a :+ c :* b := c :* (a :+ b)) refl
    (diff (f p) (f q)) (sum (λ x → diff (f p) (f x)) qs) c

mode : ∀ {n} → Site n → Field n
mode address-root address-root = 1ℚ
mode (address-refine e (block-cons j block-root))
     (address-refine p (block-cons a block-root)) =
  mode e p * row j a

shellValue : ∀ {n} → Site n → ℚ
shellValue address-root = 0ℚ
shellValue (address-refine e (block-cons j block-root)) =
  shellValue e + eigen j

modeEigen : ∀ {n} (e p : Site n) →
  lap (mode e) p ≡ shellValue e * mode e p
modeEigen address-root address-root = refl
modeEigen (address-refine e (block-cons j block-root))
          (address-refine p (block-cons a block-root))
  rewrite lapScale (mode e) p (row j a)
        | modeEigen e p
        | scaleLeftSum (row j) a (axisNeighbours a) (mode e p)
        | axisEigen j a =
  solve 4 (λ l v r w →
    (l :* v) :* w :+ v :* (r :* w) := (l :+ r) :* (v :* w)) refl
    (shellValue e) (mode e p) (eigen j) (row j a)

graphModeEigen : ∀ {n} (e p : Site n) →
  graphLap (mode e) p ≡ shellValue e * mode e p
graphModeEigen e p = trans (graphExact (mode e) p) (modeEigen e p)

shift : ∀ {n} → Field n → Field n
shift f p = diff (three * f p) (lap f p)

shiftModeEigen : ∀ {n} (e p : Site n) →
  shift (mode e) p ≡ diff three (shellValue e) * mode e p
shiftModeEigen e p rewrite modeEigen e p =
  solve 2 (λ l v → con three :* v :+ (:- (l :* v)) :=
    (con three :+ (:- l)) :* v) refl (shellValue e) (mode e p)
