module DASHI.Physics.QuantumSensors.QuadraticTightFrameCentroidExact where

-- Classical weighted tight-frame contraction on Sym^2_0(R^3).
-- Uses the original NV quadratic form for the five probe tensors.
-- Exact rational unit-axis version, no numerical eigenvalue fitting.
-- A positive-weight tight frame must be linearly dependent, hence
-- a spanning tight frame in dimension five needs at least six lines.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Data.Integer using (+_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; -_)
import Data.Rational as Rat
open import Data.Rational.Tactic.RingSolver using (solve)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; trans; sym)
open import Data.Empty using (⊥)
import DASHI.Physics.QuantumSensors.NVGoldenQuadraticActionExact as H

record Sample : Set where
  constructor sample
  field
    x y z weight : ℚ
    unitNorm : H.square x + H.square y + H.square z ≡ 1ℚ
open Sample

half threeQuarters threeHalves nineQuarters : ℚ
half = (+ 1) Rat./ 2
threeQuarters = (+ 3) Rat./ 4
threeHalves = (+ 3) Rat./ 2
nineQuarters = (+ 9) Rat./ 4

norm : Sample → ℚ
norm p = H.square (x p) + H.square (y p) + H.square (z p)

unit : Sample → ℚ
unit p = 1ℚ

a : Sample → ℚ
a p = H.quadratic (H.tensor 1ℚ (- 1ℚ) 0ℚ 0ℚ 0ℚ) (x p) (y p) (z p)

b : Sample → ℚ
b p = H.quadratic (H.tensor 1ℚ 1ℚ 0ℚ 0ℚ 0ℚ) (x p) (y p) (z p)

c : Sample → ℚ
c p = H.quadratic (H.tensor 0ℚ 0ℚ 1ℚ 0ℚ 0ℚ) (x p) (y p) (z p)

d : Sample → ℚ
d p = H.quadratic (H.tensor 0ℚ 0ℚ 0ℚ 1ℚ 0ℚ) (x p) (y p) (z p)

e : Sample → ℚ
e p = H.quadratic (H.tensor 0ℚ 0ℚ 0ℚ 0ℚ 1ℚ) (x p) (y p) (z p)

ab : Sample → ℚ
ab p = a p * b p

dd : Sample → ℚ
dd p = d p * d p

ee : Sample → ℚ
ee p = e p * e p

bb : Sample → ℚ
bb p = b p * b p

bc : Sample → ℚ
bc p = b p * c p

de : Sample → ℚ
de p = d p * e p

ad : Sample → ℚ
ad p = a p * d p

bd : Sample → ℚ
bd p = b p * d p

ce : Sample → ℚ
ce p = c p * e p

ae : Sample → ℚ
ae p = a p * e p

be : Sample → ℚ
be p = b p * e p

cd : Sample → ℚ
cd p = c p * d p

aa : Sample → ℚ
aa p = a p * a p

cc : Sample → ℚ
cc p = c p * c p

unitProduct : (p : Sample) (f : Sample → ℚ) → norm p * f p ≡ f p
unitProduct p f =
  trans (cong (λ n → n * f p) (unitNorm p)) (solve (f p ∷ []))

pointA : (p : Sample) → a p ≡ (1ℚ) * ab p + (threeQuarters) * dd p + (- threeQuarters) * ee p
pointA p@(sample x y z w u) =
  trans (sym (unitProduct p a))
    (solve (x ∷ y ∷ z ∷ []))

pointB : (p : Sample) → b p ≡ (H.two) * unit p + (- 1ℚ) * bb p + (- nineQuarters) * dd p + (- nineQuarters) * ee p
pointB p@(sample x y z w u) =
  trans (sym (unitProduct p b))
    (trans (homogeneous p)
      (trans (cong (λ s → H.two * (s * s) + (- 1ℚ) * bb p + (- nineQuarters) * dd p + (- nineQuarters) * ee p) u)
        (solve (bb p ∷ dd p ∷ ee p ∷ []))))
  where
  homogeneous : (p : Sample) →
    norm p * b p ≡ H.two * (norm p * norm p) + (- 1ℚ) * bb p
      + (- nineQuarters) * dd p + (- nineQuarters) * ee p
  homogeneous (sample x y z w u) = solve (x ∷ y ∷ z ∷ [])

pointC : (p : Sample) → c p ≡ (1ℚ) * bc p + (threeHalves) * de p
pointC p@(sample x y z w u) =
  trans (sym (unitProduct p c))
    (solve (x ∷ y ∷ z ∷ []))

pointD : (p : Sample) → d p ≡ (threeHalves) * ad p + (- half) * bd p + (threeHalves) * ce p
pointD p@(sample x y z w u) =
  trans (sym (unitProduct p d))
    (solve (x ∷ y ∷ z ∷ []))

pointE : (p : Sample) → e p ≡ (- threeHalves) * ae p + (- half) * be p + (threeHalves) * cd p
pointE p@(sample x y z w u) =
  trans (sym (unitProduct p e))
    (solve (x ∷ y ∷ z ∷ []))

moment : (Sample → ℚ) → List Sample → ℚ
moment f [] = 0ℚ
moment f (p ∷ ps) = weight p * f p + moment f ps

momentA : (ps : List Sample) → moment a ps ≡ (1ℚ) * moment ab ps + (threeQuarters) * moment dd ps + (- threeQuarters) * moment ee ps
momentA [] = refl
momentA (p ∷ ps) =
  trans (cong₂ _+_ (cong (λ q → weight p * q) (pointA p)) (momentA ps))
    (solve (weight p ∷ ab p ∷ moment ab ps ∷ dd p ∷ moment dd ps ∷ ee p ∷ moment ee ps ∷ []))

momentB : (ps : List Sample) → moment b ps ≡ (H.two) * moment unit ps + (- 1ℚ) * moment bb ps + (- nineQuarters) * moment dd ps + (- nineQuarters) * moment ee ps
momentB [] = refl
momentB (p ∷ ps) =
  trans (cong₂ _+_ (cong (λ q → weight p * q) (pointB p)) (momentB ps))
    (solve (weight p ∷ unit p ∷ moment unit ps ∷ bb p ∷ moment bb ps ∷ dd p ∷ moment dd ps ∷ ee p ∷ moment ee ps ∷ []))

momentC : (ps : List Sample) → moment c ps ≡ (1ℚ) * moment bc ps + (threeHalves) * moment de ps
momentC [] = refl
momentC (p ∷ ps) =
  trans (cong₂ _+_ (cong (λ q → weight p * q) (pointC p)) (momentC ps))
    (solve (weight p ∷ bc p ∷ moment bc ps ∷ de p ∷ moment de ps ∷ []))

momentD : (ps : List Sample) → moment d ps ≡ (threeHalves) * moment ad ps + (- half) * moment bd ps + (threeHalves) * moment ce ps
momentD [] = refl
momentD (p ∷ ps) =
  trans (cong₂ _+_ (cong (λ q → weight p * q) (pointD p)) (momentD ps))
    (solve (weight p ∷ ad p ∷ moment ad ps ∷ bd p ∷ moment bd ps ∷ ce p ∷ moment ce ps ∷ []))

momentE : (ps : List Sample) → moment e ps ≡ (- threeHalves) * moment ae ps + (- half) * moment be ps + (threeHalves) * moment cd ps
momentE [] = refl
momentE (p ∷ ps) =
  trans (cong₂ _+_ (cong (λ q → weight p * q) (pointE p)) (momentE ps))
    (solve (weight p ∷ ae p ∷ moment ae ps ∷ be p ∷ moment be ps ∷ cd p ∷ moment cd ps ∷ []))

-- These are the entries of the isotropic frame Gram on the five
-- mutually orthogonal probe tensors (norm squares 2,6,2,2,2).
-- Weight trace normalization W=15 alpha/2 follows from trace F.
-- It is explicitly retained as a premise here.
record TightMoments (ps : List Sample) : Set where
  field
    alpha : ℚ
    weightTrace : moment unit ps ≡ ((+ 15) Rat./ 2) * alpha
    bbTight : moment bb ps ≡ ((+ 6) Rat./ 1) * alpha
    ddTight : moment dd ps ≡ H.two * alpha
    eeTight : moment ee ps ≡ H.two * alpha
    abZero : moment ab ps ≡ 0ℚ
    bcZero : moment bc ps ≡ 0ℚ
    deZero : moment de ps ≡ 0ℚ
    adZero : moment ad ps ≡ 0ℚ
    bdZero : moment bd ps ≡ 0ℚ
    ceZero : moment ce ps ≡ 0ℚ
    aeZero : moment ae ps ≡ 0ℚ
    beZero : moment be ps ≡ 0ℚ
    cdZero : moment cd ps ≡ 0ℚ
open TightMoments

centroidA : (ps : List Sample) → TightMoments ps → moment a ps ≡ 0ℚ
centroidA ps t = trans (momentA ps) (zeroIdentity ps t)
  where
  zeroIdentity : (ps : List Sample) (t : TightMoments ps) → (1ℚ) * moment ab ps + (threeQuarters) * moment dd ps + (- threeQuarters) * moment ee ps ≡ 0ℚ
  zeroIdentity ps t rewrite abZero t | ddTight t | eeTight t = solve (alpha t ∷ [])

centroidB : (ps : List Sample) → TightMoments ps → moment b ps ≡ 0ℚ
centroidB ps t = trans (momentB ps) (zeroIdentity ps t)
  where
  zeroIdentity : (ps : List Sample) (t : TightMoments ps) → (H.two) * moment unit ps + (- 1ℚ) * moment bb ps + (- nineQuarters) * moment dd ps + (- nineQuarters) * moment ee ps ≡ 0ℚ
  zeroIdentity ps t rewrite weightTrace t | bbTight t | ddTight t | eeTight t = solve (alpha t ∷ [])

centroidC : (ps : List Sample) → TightMoments ps → moment c ps ≡ 0ℚ
centroidC ps t = trans (momentC ps) (zeroIdentity ps t)
  where
  zeroIdentity : (ps : List Sample) (t : TightMoments ps) → (1ℚ) * moment bc ps + (threeHalves) * moment de ps ≡ 0ℚ
  zeroIdentity ps t rewrite bcZero t | deZero t = solve (alpha t ∷ [])

centroidD : (ps : List Sample) → TightMoments ps → moment d ps ≡ 0ℚ
centroidD ps t = trans (momentD ps) (zeroIdentity ps t)
  where
  zeroIdentity : (ps : List Sample) (t : TightMoments ps) → (threeHalves) * moment ad ps + (- half) * moment bd ps + (threeHalves) * moment ce ps ≡ 0ℚ
  zeroIdentity ps t rewrite adZero t | bdZero t | ceZero t = solve (alpha t ∷ [])

centroidE : (ps : List Sample) → TightMoments ps → moment e ps ≡ 0ℚ
centroidE ps t = trans (momentE ps) (zeroIdentity ps t)
  where
  zeroIdentity : (ps : List Sample) (t : TightMoments ps) → (- threeHalves) * moment ae ps + (- half) * moment be ps + (threeHalves) * moment cd ps ≡ 0ℚ
  zeroIdentity ps t rewrite aeZero t | beZero t | cdZero t = solve (alpha t ∷ [])

-- A native linear-independence consumer: if a nonzero weight vector
-- has zero linear combination in all five probe coordinates, it is
-- a dependence witness. No numerical rank test or extra postulate.
record ZeroCentroid (ps : List Sample) : Set where
  constructor zeroCentroid
  field
    zeroA : moment a ps ≡ 0ℚ
    zeroB : moment b ps ≡ 0ℚ
    zeroC : moment c ps ≡ 0ℚ
    zeroD : moment d ps ≡ 0ℚ
    zeroE : moment e ps ≡ 0ℚ

tightForcesCentroid : (ps : List Sample) → TightMoments ps → ZeroCentroid ps
tightForcesCentroid ps t = zeroCentroid (centroidA ps t) (centroidB ps t) (centroidC ps t) (centroidD ps t) (centroidE ps t)

-- In the positive-weight nonempty case the coefficients are not
-- all zero; the existing rank argument in the roadmap then forces
-- at least six for a spanning frame. This consumer accepts a proof
-- that the chosen coefficient vector cannot be a dependence.
independentCannotBeTight : (ps : List Sample) →
  (ZeroCentroid ps → ⊥) → TightMoments ps → ⊥
independentCannotBeTight ps independent t = independent (tightForcesCentroid ps t)
