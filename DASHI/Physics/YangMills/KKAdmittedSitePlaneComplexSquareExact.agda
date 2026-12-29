module DASHI.Physics.YangMills.KKAdmittedSitePlaneComplexSquareExact where

-- Complex site-plane square on the SAME admitted product Haar owner.
-- Real/imaginary parts are the ordinary scalar components; no total
-- integral, implicit admission, or proof of actual link reindexing.
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (_,_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; trans; sym; subst)
open import DASHI.Foundations.RealAnalysisAxioms using
  (ℝ; 0ℝ; _+ℝ_; _-ℝ_; _*ℝ_; _/ℝ_; _≤ℝ_; _<ℝ_;
   *-assoc; *-comm; mulNonnegative; +-mono-≤; +-identityˡ;
   ≤ℝ-refl; divℝ-nonnegative)
import DASHI.Physics.YangMills.CompactLieGroupCore as C
import DASHI.Physics.YangMills.CompactLieAnalyticPackage as A
import DASHI.Physics.YangMills.YMClayFiniteProductHaarPermutationExact as P
import DASHI.Physics.YangMills.KKAdmittedSharedPeriodicFibreExact as K
import DASHI.Physics.Closure.NSPeriodicCanonicalRealAuthorities as R

module _ {Link : Set} {G : C.Group Link}
  (haar : A.NormalizedHaarTheory G) where
  module H = P.AdmittedHaarProduct haar

  -- Coordinatewise inversion after the existing admitted permutation.
  -- Inversion invariance is an ordinary one-link Haar theorem, on
  -- admitted functions. A mask records exactly temporal inversions.
  OneInverse : Set
  OneInverse = ∀ (f g : Link → ℝ)
    (pf : A.Integrable haar f) (pg : A.Integrable haar g) →
    (∀ x → g x ≡ f (C.inverse G x)) →
    A.integral haar g pg ≡ A.integral haar f pf

  invert : Bool → Link → Link
  invert true = C.inverse G
  invert false x = x

  invertVector : ∀ {n} → Vec Bool n → Vec Link n → Vec Link n
  invertVector [] [] = []
  invertVector (b ∷ bs) (x ∷ xs) = invert b x ∷ invertVector bs xs

  inverseInvariant : H.OneExtensional → OneInverse →
    ∀ n (mask : Vec Bool n) (f g : Vec Link n → ℝ)
    (pf : H.ProductAdmitted n f) (pg : H.ProductAdmitted n g) →
    (∀ v → g v ≡ f (invertVector mask v)) →
    H.admittedIntegral n g pg ≡ H.admittedIntegral n f pf
  inverseInvariant ext inv zero [] f g pf pg eq = eq []
  inverseInvariant ext inv (suc n) (false ∷ bs) f g (fs , fo) (gs , go) eq =
    ext _ _ go fo (λ x → inverseInvariant ext inv n bs
      (λ tail → f (x ∷ tail)) (λ tail → g (x ∷ tail))
      (fs x) (gs x) (λ tail → eq (x ∷ tail)))
  inverseInvariant ext inv (suc n) (true ∷ bs) f g (fs , fo) (gs , go) eq =
    inv _ _ fo go (λ x → inverseInvariant ext inv n bs
      (λ tail → f (C.inverse G x ∷ tail)) (λ tail → g (x ∷ tail))
      (fs (C.inverse G x)) (gs x) (λ tail → eq (x ∷ tail)))

  -- Actual admitted permutation followed by inversion. The original
  -- bond labels determine p and mask, not an independent symmetry.
  permuteInverseInvariant : H.OneExtensional → H.OneSwap → OneInverse →
    ∀ n (p : P.LinkPermutation n) (mask : Vec Bool n)
    (f g k : Vec Link n → ℝ)
    (pf : H.ProductAdmitted n f) (pg : H.ProductAdmitted n g)
    (pk : H.ProductAdmitted n k) →
    H.PermutationAdmission p f pf g pg →
    (∀ v → k v ≡ g (invertVector mask v)) →
    H.admittedIntegral n k pk ≡ H.admittedIntegral n f pf
  permuteInverseInvariant ext swap inv n p mask f g k pf pg pk pa eq =
    trans (inverseInvariant ext inv n mask g k pg pk eq)
      (H.admittedPermutationInvariant ext swap pa)

  module SiteSquare (b p : Nat) where
    module S = K.Split haar
    Boundary = Vec Link b
    Half = Vec Link p
    Full = Vec Link (b + (p + p))

    -- A bilinear factorization, needed both for squared real and
    -- imaginary parts and for cancellation of imaginary cross terms.
    module Bilinear (w : Boundary → ℝ) (f g : Boundary → Half → ℝ)
      (pf : ∀ a → H.ProductAdmitted p (f a))
      (pg : ∀ a → H.ProductAdmitted p (g a)) where

      F Gv : Boundary → ℝ
      F a = H.admittedIntegral p (f a) (pf a)
      Gv a = H.admittedIntegral p (g a) (pg a)

      triple : Boundary → Half → Half → ℝ
      triple a x y = w a *ℝ (f a x *ℝ g a y)

      product : Boundary → ℝ
      product a = w a *ℝ (F a *ℝ Gv a)

      module _ (py : ∀ a x → H.ProductAdmitted p (triple a x)) where
        inner : Boundary → Half → ℝ
        inner a x = H.admittedIntegral p (triple a x) (py a x)

        module _ (px : ∀ a → H.ProductAdmitted p (inner a)) where
          middle : Boundary → ℝ
          middle a = H.admittedIntegral p (inner a) (px a)

          innerFactor : H.OneScale → (a : Boundary) (x : Half) →
            inner a x ≡ (w a *ℝ f a x) *ℝ Gv a
          innerFactor scale a x = H.admittedScale scale p (w a *ℝ f a x)
            (g a) (triple a x) (pg a) (py a x)
            (λ y → sym (*-assoc (w a) (f a x) (g a y)))

          middleFactor : H.OneScale → (a : Boundary) →
            middle a ≡ product a
          middleFactor scale a =
            trans (H.admittedScale scale p (w a *ℝ Gv a)
              (f a) (inner a) (pf a) (px a)
              (λ x → trans (innerFactor scale a x)
                (trans (*-assoc (w a) (f a x) (Gv a))
                  (trans (cong (w a *ℝ_) (*-comm (f a x) (Gv a)))
                    (sym (*-assoc (w a) (Gv a) (f a x)))))))
              (trans (*-assoc (w a) (Gv a) (F a))
                (cong (w a *ℝ_) (*-comm (Gv a) (F a))))

          boundaryFactor : H.OneScale → H.OneExtensional →
            (pm : H.ProductAdmitted b middle)
            (pp : H.ProductAdmitted b product) →
            H.admittedIntegral b middle pm ≡ H.admittedIntegral b product pp
          boundaryFactor scale ext pm pp =
            H.admittedCongruent ext b _ _ pm pp (middleFactor scale)

          -- Full actual flat integrand must agree pointwise with
          -- the reflected triple in its real link coordinate order.
          -- No new permutation authority; use splitIntegral twice.
          fullFactor : H.OneScale → H.OneExtensional →
            (flat : Full → ℝ) (halfFlat : Boundary → Vec Link (p + p) → ℝ)
            (pa : H.ProductAdmitted (b + (p + p)) flat)
            (ph : ∀ a → H.ProductAdmitted (p + p) (halfFlat a))
            (po : H.ProductAdmitted b (λ a → H.admittedIntegral (p + p) (halfFlat a) (ph a)))
            (pm : H.ProductAdmitted b middle)
            (pp : H.ProductAdmitted b product) →
            (∀ a v → flat (S.append a v) ≡ halfFlat a v) →
            (∀ a x y → halfFlat a (S.append x y) ≡ triple a x y) →
            H.admittedIntegral (b + (p + p)) flat pa ≡ H.admittedIntegral b product pp
          fullFactor scale ext flat halfFlat pa ph po pm pp eq₁ eq₂ =
            trans (S.splitIntegral ext b (p + p) flat halfFlat pa ph po eq₁)
              (trans (H.admittedCongruent ext b _ _ po pm (λ a →
                S.splitIntegral ext p p (halfFlat a) (triple a) (ph a) (py a) (px a) (eq₂ a)))
                (boundaryFactor scale ext pm pp))

    -- Square positivity directly on admitted tests. The product
    -- witness is supplied for the actual outer function, not all maps.
    squarePositive : H.OneNonnegative → (w : Boundary → ℝ)
      (f : Boundary → Half → ℝ) (pf : ∀ a → H.ProductAdmitted p (f a))
      (pp : H.ProductAdmitted b (Bilinear.product w f f pf pf)) →
      (∀ a → 0ℝ ≤ℝ w a) →
      0ℝ ≤ℝ H.admittedIntegral b _ pp
    squarePositive nn w f pf pp positive =
      H.admittedNonnegative nn b _ pp (λ a →
        mulNonnegative (positive a) (R.squareNonnegativeReal
          (H.admittedIntegral p (f a) (pf a))))

    -- Two admitted square components of the real part of the
    -- complex reflected Gram; no restriction to real test functions.
    complexRealPositive : H.OneNonnegative → (w : Boundary → ℝ)
      (f g : Boundary → Half → ℝ)
      (pf : ∀ a → H.ProductAdmitted p (f a))
      (pg : ∀ a → H.ProductAdmitted p (g a))
      (pr : H.ProductAdmitted b (Bilinear.product w f f pf pf))
      (pi : H.ProductAdmitted b (Bilinear.product w g g pg pg)) →
      (∀ a → 0ℝ ≤ℝ w a) →
      0ℝ ≤ℝ (H.admittedIntegral b _ pr +ℝ H.admittedIntegral b _ pi)
    complexRealPositive nn w f g pf pg pr pi pos =
      subst (λ x → x ≤ℝ (H.admittedIntegral b _ pr +ℝ H.admittedIntegral b _ pi))
        (+-identityˡ 0ℝ)
        (+-mono-≤ (squarePositive nn w f pf pr pos)
          (squarePositive nn w g pg pi pos))

    -- Imaginary cross terms cancel after the SAME bilinear split:
    -- w (int f)(int g) = w (int g)(int f).
    imaginaryCrossEqual : H.OneExtensional → (w : Boundary → ℝ)
      (f g : Boundary → Half → ℝ)
      (pf : ∀ a → H.ProductAdmitted p (f a))
      (pg : ∀ a → H.ProductAdmitted p (g a))
      (pfg : H.ProductAdmitted b (Bilinear.product w f g pf pg))
      (pgf : H.ProductAdmitted b (Bilinear.product w g f pg pf)) →
      H.admittedIntegral b _ pfg ≡ H.admittedIntegral b _ pgf
    imaginaryCrossEqual ext w f g pf pg pfg pgf =
      H.admittedCongruent ext b _ _ pfg pgf (λ a → cong (w a *ℝ_)
        (*-comm (H.admittedIntegral p (f a) (pf a))
          (H.admittedIntegral p (g a) (pg a))))

    normalizedRealPositive : (realPart Z : ℝ) →
      0ℝ ≤ℝ realPart → 0ℝ <ℝ Z → 0ℝ ≤ℝ realPart /ℝ Z
    normalizedRealPositive realPart Z = divℝ-nonnegative
