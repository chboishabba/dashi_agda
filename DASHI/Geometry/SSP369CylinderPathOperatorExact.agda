module DASHI.Geometry.SSP369CylinderPathOperatorExact where

-- Literal rational graph stencil on the existing rank-one radix address.
-- Standard product graph eigenmodes; no physical or periodic identification.
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (Σ; _×_; _,_)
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


-- Enumerated neighbours are exactly the edge relation from Cut70.
-- The list multiplicity/no-duplicates theorem is a separate payment.
mapIn : ∀ {A B : Set} (f : A → B) {x xs} →
  x ∈ xs → f x ∈ map f xs
mapIn f (here eq) = here (cong f eq)
mapIn f (there h) = there (mapIn f h)

mapOut : ∀ {A B : Set} (f : A → B) {y xs} →
  y ∈ map f xs → Σ A (λ x → (x ∈ xs) × (y ≡ f x))
mapOut f {xs = []} ()
mapOut f {xs = x ∷ xs} (here eq) = x , here refl , eq
mapOut f {xs = x ∷ xs} (there h) with mapOut f {xs = xs} h
... | a , ha , eq = a , there ha , eq

leftIn : ∀ {A : Set} {x : A} {xs : List A} (ys : List A) →
  x ∈ xs → x ∈ (xs ++ ys)
leftIn ys (here eq) = here eq
leftIn ys (there h) = there (leftIn ys h)

rightIn : ∀ {A : Set} {x : A} (xs : List A) {ys} →
  x ∈ ys → x ∈ (xs ++ ys)
rightIn [] h = h
rightIn (a ∷ xs) h = there (rightIn xs h)

splitIn : ∀ {A : Set} {x : A} (xs ys : List A) →
  x ∈ (xs ++ ys) → (x ∈ xs) ⊎ (x ∈ ys)
splitIn [] ys h = inj₂ h
splitIn (a ∷ xs) ys (here eq) = inj₁ (here eq)
splitIn (a ∷ xs) ys (there h) with splitIn xs ys h
... | inj₁ hx = inj₁ (there hx)
... | inj₂ hy = inj₂ hy

axisNeighbourSound : ∀ a b → b ∈ axisNeighbours a → C.AxisStep a b
axisNeighbourSound axis-low .axis-mid (here refl) = C.lowMid
axisNeighbourSound axis-low b (there ())
axisNeighbourSound axis-mid .axis-low (here refl) = C.midLow
axisNeighbourSound axis-mid .axis-high (there (here refl)) = C.midHigh
axisNeighbourSound axis-mid b (there (there ()))
axisNeighbourSound axis-high .axis-mid (here refl) = C.highMid
axisNeighbourSound axis-high b (there ())

axisNeighbourComplete : ∀ a b → C.AxisStep a b → b ∈ axisNeighbours a
axisNeighbourComplete axis-low axis-low ()
axisNeighbourComplete axis-low axis-mid C.lowMid = here refl
axisNeighbourComplete axis-low axis-high ()
axisNeighbourComplete axis-mid axis-low C.midLow = here refl
axisNeighbourComplete axis-mid axis-mid ()
axisNeighbourComplete axis-mid axis-high C.midHigh = there (here refl)
axisNeighbourComplete axis-high axis-low ()
axisNeighbourComplete axis-high axis-mid C.highMid = here refl
axisNeighbourComplete axis-high axis-high ()

neighbourSound : ∀ {n} (p q : Site n) → q ∈ neighbours p → C.RadixStep p q
neighbourSound address-root q ()
neighbourSound (address-refine p (block-cons a block-root)) q h
  with splitIn (map (λ z → append z a) (neighbours p))
    (map (append p) (axisNeighbours a)) h
... | inj₁ hp with mapOut (λ z → append z a) {xs = neighbours p} hp
...   | z , hz , refl = C.prefixStep a (neighbourSound p z hz)
neighbourSound (address-refine p (block-cons a block-root)) q h
  | inj₂ hp with mapOut (append p) {xs = axisNeighbours a} hp
...   | b , hb , refl = C.lastStep (axisNeighbourSound a b hb)

neighbourComplete : ∀ {n} {p q : Site n} → C.RadixStep p q → q ∈ neighbours p
neighbourComplete (C.lastStep {a = a} {b = b} {p = p} e) =
  rightIn (map (λ z → append z a) (neighbours p))
    (mapIn (append p) (axisNeighbourComplete a b e))
neighbourComplete (C.prefixStep a {p = p} e) =
  leftIn (map (append p) (axisNeighbours a))
    (mapIn (λ z → append z a) (neighbourComplete e))


-- Pointwise congruence, so no function-extensionality axiom is needed.
sumCong : ∀ {A : Set} (f g : A → ℚ) →
  (∀ x → f x ≡ g x) → ∀ xs → sum f xs ≡ sum g xs
sumCong f g h [] = refl
sumCong f g h (x ∷ xs) = cong₂ _+_ (h x) (sumCong f g h xs)

graphCong : ∀ {n} (f g : Field n) →
  (∀ p → f p ≡ g p) → ∀ p → graphLap f p ≡ graphLap g p
graphCong f g h p =
  sumCong (λ q → diff (f p) (f q)) (λ q → diff (g p) (g q))
    (λ q → cong₂ diff (h p) (h q)) (neighbours p)

lapCong : ∀ {n} (f g : Field n) →
  (∀ p → f p ≡ g p) → ∀ p → lap f p ≡ lap g p
lapCong f g h p = trans (sym (graphExact f p))
  (trans (graphCong f g h p) (graphExact g p))

shiftCong : ∀ {n} (f g : Field n) →
  (∀ p → f p ≡ g p) → ∀ p → shift f p ≡ shift g p
shiftCong f g h p =
  cong₂ diff (cong (three *_) (h p)) (lapCong f g h p)

shiftScale : ∀ {n} (f : Field n) p c →
  shift (λ q → f q * c) p ≡ shift f p * c
shiftScale f p c rewrite lapScale f p c =
  solve 3 (λ v l c →
    con three :* (v :* c) :+ (:- (l :* c)) :=
    (con three :* v :+ (:- l)) :* c) refl (f p) (lap f p) c

power : ℚ → Nat → ℚ
power a zero = 1ℚ
power a (suc t) = power a t * a

iterate : ∀ {n} → Nat → Field n → Field n
iterate zero f = f
iterate (suc t) f = shift (iterate t f)

-- Actual arbitrary finite terminal power on each native product mode.
-- A spectral expansion of arbitrary input and the implementation's
-- pair-table invariant are distinct further theorems.
iterateMode : ∀ {n} (e : Site n) t p →
  iterate t (mode e) p ≡ mode e p * power (diff three (shellValue e)) t
iterateMode e zero p = sym (RP.*-identityʳ (mode e p))
iterateMode e (suc t) p =
  trans (shiftCong (iterate t (mode e)) (λ q → mode e q * power k t)
    (iterateMode e t) p)
    (trans (shiftScale (mode e) p (power k t))
      (trans (cong (λ z → z * power k t) (shiftModeEigen e p))
        (solve 3 (λ k v w → (k :* v) :* w := v :* (w :* k))
          refl k (mode e p) (power k t))))
  where k = diff three (shellValue e)


-- Finite sums on the EXISTING snoc address. No new spectral index type.
axisSum : (Axis3 → ℚ) → ℚ
axisSum f = f axis-low + (f axis-mid + f axis-high)

siteSum : ∀ {n} → Field n → ℚ
siteSum {zero} f = f address-root
siteSum {suc n} f =
  siteSum {n} (λ p → axisSum (λ a → f (append p a)))

axisSumCong : ∀ f g → (∀ a → f a ≡ g a) → axisSum f ≡ axisSum g
axisSumCong f g h = cong₂ _+_ (h axis-low)
  (cong₂ _+_ (h axis-mid) (h axis-high))

siteSumCong : ∀ {n} (f g : Field n) →
  (∀ p → f p ≡ g p) → siteSum f ≡ siteSum g
siteSumCong {zero} f g h = h address-root
siteSumCong {suc n} f g h = siteSumCong
  (λ p → axisSum (λ a → f (append p a)))
  (λ p → axisSum (λ a → g (append p a)))
  (λ p → axisSumCong _ _ (λ a → h (append p a)))

axisSumScale : ∀ f c → axisSum (λ a → f a * c) ≡ axisSum f * c
axisSumScale f c = solve 4 (λ a b d c →
  a :* c :+ (b :* c :+ d :* c) := (a :+ (b :+ d)) :* c)
  refl (f axis-low) (f axis-mid) (f axis-high) c

axisSumScaleLeft : ∀ f c → axisSum (λ a → c * f a) ≡ c * axisSum f
axisSumScaleLeft f c = solve 4 (λ a b d c →
  c :* a :+ (c :* b :+ c :* d) := c :* (a :+ (b :+ d)))
  refl (f axis-low) (f axis-mid) (f axis-high) c

siteSumScale : ∀ {n} (f : Field n) c →
  siteSum (λ p → f p * c) ≡ siteSum f * c
siteSumScale {zero} f c = refl
siteSumScale {suc n} f c =
  trans (siteSumCong _ _ (λ p → axisSumScale (λ a → f (append p a)) c))
    (siteSumScale (λ p → axisSum (λ a → f (append p a))) c)

siteSumScaleLeft : ∀ {n} (f : Field n) c →
  siteSum (λ p → c * f p) ≡ c * siteSum f
siteSumScaleLeft {zero} f c = refl
siteSumScaleLeft {suc n} f c =
  trans (siteSumCong _ _ (λ p → axisSumScaleLeft (λ a → f (append p a)) c))
    (siteSumScaleLeft (λ p → axisSum (λ a → f (append p a))) c)

axisSumAdd : ∀ f g → axisSum (λ a → f a + g a) ≡ axisSum f + axisSum g
axisSumAdd f g = solve 6 (λ a b c d e h →
  (a :+ d) :+ ((b :+ e) :+ (c :+ h)) :=
  (a :+ (b :+ c)) :+ (d :+ (e :+ h))) refl
  (f axis-low) (f axis-mid) (f axis-high)
  (g axis-low) (g axis-mid) (g axis-high)

siteSumAdd : ∀ {n} (f g : Field n) →
  siteSum (λ p → f p + g p) ≡ siteSum f + siteSum g
siteSumAdd {zero} f g = refl
siteSumAdd {suc n} f g =
  trans (siteSumCong _ _ (λ p → axisSumAdd (λ a → f (append p a)) (λ a → g (append p a))))
    (siteSumAdd (λ p → axisSum (λ a → f (append p a)))
      (λ p → axisSum (λ a → g (append p a))))

siteAxisSwap : ∀ {n} (f : Site n → Axis3 → ℚ) →
  siteSum (λ p → axisSum (f p)) ≡ axisSum (λ a → siteSum (λ p → f p a))
siteAxisSwap f =
  trans (siteSumAdd (λ p → f p axis-low) (λ p → f p axis-mid + f p axis-high))
    (cong (siteSum (λ p → f p axis-low) +_)
      (siteSumAdd (λ p → f p axis-mid) (λ p → f p axis-high)))

siteSumSwap : ∀ {n m} (f : Site n → Site m → ℚ) →
  siteSum (λ p → siteSum (f p)) ≡ siteSum (λ q → siteSum (λ p → f p q))
siteSumSwap {zero} f = refl
siteSumSwap {suc n} f =
  trans (siteSumCong _ _ (λ p → sym (siteAxisSwap (λ q a → f (append p a) q))))
    (siteSumSwap {n} (λ p q → axisSum (λ a → f (append p a) q)))

-- Scaled inverse: use integer weights (2,3,1), denominator 6 per axis.
six : ℚ
six = three + three

axisWeight : Axis3 → ℚ
axisWeight axis-low = two
axisWeight axis-mid = three
axisWeight axis-high = 1ℚ

axisDelta : Axis3 → Axis3 → ℚ
axisDelta axis-low axis-low = six
axisDelta axis-mid axis-mid = six
axisDelta axis-high axis-high = six
axisDelta _ _ = 0ℚ

axisResolution : ∀ a b →
  axisSum (λ j → (row j a * axisWeight j) * row j b) ≡ axisDelta a b
axisResolution axis-low axis-low = refl
axisResolution axis-low axis-mid = refl
axisResolution axis-low axis-high = refl
axisResolution axis-mid axis-low = refl
axisResolution axis-mid axis-mid = refl
axisResolution axis-mid axis-high = refl
axisResolution axis-high axis-low = refl
axisResolution axis-high axis-mid = refl
axisResolution axis-high axis-high = refl

modeWeight : ∀ {n} → Site n → ℚ
modeWeight address-root = 1ℚ
modeWeight (address-refine e (block-cons j block-root)) = modeWeight e * axisWeight j

pairKernel : ∀ {n} → Site n → Site n → Site n → ℚ
pairKernel address-root address-root address-root = 1ℚ
pairKernel (address-refine e (block-cons j block-root))
           (address-refine p (block-cons a block-root))
           (address-refine q (block-cons b block-root)) =
  pairKernel e p q * ((row j a * axisWeight j) * row j b)

pairKernelExact : ∀ {n} (e p q : Site n) →
  pairKernel e p q ≡ (mode e p * modeWeight e) * mode e q
pairKernelExact address-root address-root address-root = refl
pairKernelExact (address-refine e (block-cons j block-root))
                (address-refine p (block-cons a block-root))
                (address-refine q (block-cons b block-root))
  rewrite pairKernelExact e p q =
  solve 6 (λ u v w x y z →
    ((u :* v) :* w) :* ((x :* y) :* z) :=
    (((u :* x) :* (v :* y)) :* (w :* z))) refl
    (mode e p) (modeWeight e) (mode e q) (row j a) (axisWeight j) (row j b)

scaledDelta : ∀ {n} → Site n → Site n → ℚ
scaledDelta address-root address-root = 1ℚ
scaledDelta (address-refine p (block-cons a block-root))
            (address-refine q (block-cons b block-root)) =
  scaledDelta p q * axisDelta a b

tensorResolution : ∀ {n} (p q : Site n) →
  siteSum (λ e → pairKernel e p q) ≡ scaledDelta p q
tensorResolution address-root address-root = refl
tensorResolution (address-refine p (block-cons a block-root))
                 (address-refine q (block-cons b block-root)) =
  trans (siteSumCong _ _ (λ e →
    trans (axisSumScaleLeft (λ j → (row j a * axisWeight j) * row j b) (pairKernel e p q))
      (cong (pairKernel e p q *_) (axisResolution a b))))
    (trans (siteSumScale (λ e → pairKernel e p q) (axisDelta a b))
      (cong (_* axisDelta a b) (tensorResolution p q)))

-- Selection by the scaled delta on one coordinate and then every axis.
axisSelect : ∀ a f c →
  axisSum (λ b → (c * axisDelta a b) * f b) ≡ (c * f a) * six
axisSelect axis-low f c = solve 4 (λ x y z c →
  (c :* con six) :* x :+ ((c :* con 0ℚ) :* y :+ (c :* con 0ℚ) :* z) :=
  (c :* x) :* con six) refl (f axis-low) (f axis-mid) (f axis-high) c
axisSelect axis-mid f c = solve 4 (λ x y z c →
  (c :* con 0ℚ) :* x :+ ((c :* con six) :* y :+ (c :* con 0ℚ) :* z) :=
  (c :* y) :* con six) refl (f axis-low) (f axis-mid) (f axis-high) c
axisSelect axis-high f c = solve 4 (λ x y z c →
  (c :* con 0ℚ) :* x :+ ((c :* con 0ℚ) :* y :+ (c :* con six) :* z) :=
  (c :* z) :* con six) refl (f axis-low) (f axis-mid) (f axis-high) c

deltaSelect : ∀ {n} (p : Site n) (f : Field n) →
  siteSum (λ q → scaledDelta p q * f q) ≡ f p * power six n
deltaSelect address-root f =
  trans (RP.*-identityˡ (f address-root)) (sym (RP.*-identityʳ (f address-root)))
deltaSelect {suc n} (address-refine p (block-cons a block-root)) f =
  trans (siteSumCong _ _ (λ q → axisSelect a (λ b → f (append q b)) (scaledDelta p q)))
    (trans (siteSumScale (λ q → scaledDelta p q * f (append q a)) six)
      (trans (cong (_* six) (deltaSelect p (λ q → f (append q a))))
        (RP.*-assoc (f (append p a)) (power six n) six)))

transform : ∀ {n} → Field n → Field n
transform f e = siteSum (λ p → mode e p * f p)

scaledInverse : ∀ {n} → Field n → Field n
scaledInverse h p = siteSum (λ e → (mode e p * modeWeight e) * h e)

-- Native finite basis completeness: every rational field is recovered,
-- after a common exact factor 6^n, without assuming any factorization.
inverseExact : ∀ {n} (f : Field n) p →
  scaledInverse (transform f) p ≡ f p * power six n
inverseExact f p =
  trans (siteSumCong _ _ (λ e →
    trans (sym (siteSumScaleLeft (λ q → mode e q * f q) (mode e p * modeWeight e)))
      (siteSumCong _ _ (λ q →
        trans (sym (RP.*-assoc (mode e p * modeWeight e) (mode e q) (f q)))
          (cong (_* f q) (sym (pairKernelExact e p q)))))))
    (trans (siteSumSwap (λ e q → pairKernel e p q * f q))
      (trans (siteSumCong _ _ (λ q →
        trans (siteSumScale (λ e → pairKernel e p q) (f q))
          (cong (_* f q) (tensorResolution p q))))
        (deltaSelect p f)))


-- Actual linearity of the native stencil and iteration. This pays the
-- transition from individual eigenmodes to arbitrary rational fields.
sumAdd : ∀ {A : Set} (f g : A → ℚ) xs →
  sum (λ x → f x + g x) xs ≡ sum f xs + sum g xs
sumAdd f g [] = sym (RP.+-identityˡ 0ℚ)
sumAdd f g (x ∷ xs) rewrite sumAdd f g xs =
  solve 4 (λ a b c d → (a :+ b) :+ (c :+ d) := (a :+ c) :+ (b :+ d))
    refl (f x) (g x) (sum f xs) (sum g xs)

diffAdd : ∀ a b c d → diff (a + b) (c + d) ≡ diff a c + diff b d
diffAdd a b c d = solve 4 (λ a b c d →
  (a :+ b) :+ (:- (c :+ d)) := (a :+ (:- c)) :+ (b :+ (:- d)))
  refl a b c d

lapAdd : ∀ {n} (f g : Field n) p →
  lap (λ q → f q + g q) p ≡ lap f p + lap g p
lapAdd f g p =
  trans (sym (graphExact (λ q → f q + g q) p))
    (trans (sumCong _ _ (λ q → diffAdd (f p) (g p) (f q) (g q)) (neighbours p))
      (trans (sumAdd (λ q → diff (f p) (f q)) (λ q → diff (g p) (g q)) (neighbours p))
        (cong₂ _+_ (graphExact f p) (graphExact g p))))

shiftAdd : ∀ {n} (f g : Field n) p →
  shift (λ q → f q + g q) p ≡ shift f p + shift g p
shiftAdd f g p rewrite lapAdd f g p =
  solve 4 (λ a b c d →
    con three :* (a :+ b) :+ (:- (c :+ d)) :=
    (con three :* a :+ (:- c)) :+ (con three :* b :+ (:- d)))
    refl (f p) (g p) (lap f p) (lap g p)

shiftAxisSum : ∀ {n} (f : Axis3 → Field n) p →
  shift (λ q → axisSum (λ a → f a q)) p ≡ axisSum (λ a → shift (f a) p)
shiftAxisSum f p =
  trans (shiftAdd (f axis-low) (λ q → f axis-mid q + f axis-high q) p)
    (cong (shift (f axis-low) p +_) (shiftAdd (f axis-mid) (f axis-high) p))

shiftSiteSum : ∀ {m n} (f : Site m → Field n) p →
  shift (λ q → siteSum (λ e → f e q)) p ≡ siteSum (λ e → shift (f e) p)
shiftSiteSum {zero} f p = refl
shiftSiteSum {suc m} f p =
  trans (shiftSiteSum {m} (λ e q → axisSum (λ a → f (append e a) q)) p)
    (siteSumCong _ _ (λ e → shiftAxisSum (λ a → f (append e a)) p))

iterateCong : ∀ {n} t (f g : Field n) →
  (∀ p → f p ≡ g p) → ∀ p → iterate t f p ≡ iterate t g p
iterateCong zero f g h p = h p
iterateCong (suc t) f g h p =
  shiftCong (iterate t f) (iterate t g) (iterateCong t f g h) p

iterateScale : ∀ {n} t (f : Field n) c p →
  iterate t (λ q → f q * c) p ≡ iterate t f p * c
iterateScale zero f c p = refl
iterateScale (suc t) f c p =
  trans (shiftCong (iterate t (λ q → f q * c)) (λ q → iterate t f q * c)
    (iterateScale t f c) p)
    (shiftScale (iterate t f) p c)

iterateSiteSum : ∀ {m n} t (f : Site m → Field n) p →
  iterate t (λ q → siteSum (λ e → f e q)) p ≡
  siteSum (λ e → iterate t (f e) p)
iterateSiteSum zero f p = refl
iterateSiteSum (suc t) f p =
  trans (shiftCong (iterate t (λ q → siteSum (λ e → f e q)))
    (λ q → siteSum (λ e → iterate t (f e) q))
    (iterateSiteSum t f) p)
    (shiftSiteSum (λ e → iterate t (f e)) p)

evolveSpectrum : ∀ {n} → Nat → Field n → Field n
evolveSpectrum t h e = h e * power (diff three (shellValue e)) t

iterateInverse : ∀ {n} t (h : Field n) p →
  iterate t (scaledInverse h) p ≡ scaledInverse (evolveSpectrum t h) p
iterateInverse t h p =
  trans (iterateSiteSum t (λ e q → (mode e q * modeWeight e) * h e) p)
    (siteSumCong _ _ (λ e →
      trans (iterateScale t (λ q → mode e q * modeWeight e) (h e) p)
        (trans (cong (_* h e) (iterateScale t (mode e) (modeWeight e) p))
          (trans (cong (λ z → (z * modeWeight e) * h e) (iterateMode e t p))
            (solve 4 (λ v k w h → ((v :* k) :* w) :* h := (v :* w) :* (h :* k))
              refl (mode e p) (power (diff three (shellValue e)) t) (modeWeight e) (h e))))))

-- Full native dense spectral terminal correspondence, with exact
-- common scale 6^n. Sparse cylinder pair-table correctness is separate.
terminalExact : ∀ {n} t (f : Field n) p →
  scaledInverse (evolveSpectrum t (transform f)) p ≡ iterate t f p * power six n
terminalExact {n} t f p =
  trans (sym (iterateInverse t (transform f) p))
    (trans (iterateCong t (scaledInverse (transform f)) (λ q → f q * power six n)
      (inverseExact f) p)
      (iterateScale t f (power six n) p))
