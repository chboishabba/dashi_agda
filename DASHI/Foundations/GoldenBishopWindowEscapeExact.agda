module DASHI.Foundations.GoldenBishopWindowEscapeExact where

-- Real injectivity of both literal lattice projections and bounded affine
-- escape on the pinned Bishop reals. Actual 15-facet acceptance supplies
-- three independent axial slab bounds once its exact sign/abs evaluator
-- is transported to the ordered real carrier.
open import Agda.Builtin.Nat using (Nat; suc)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Empty using (⊥)
open import Data.Product using (_×_; _,_; proj₁; proj₂; Σ)
open import Data.Sum using (inj₂)
open import Data.Integer.Base using (ℤ; +_; -[1+_])
open import Data.Rational.Unnormalised using (0ℚᵘ)
open import Relation.Binary.PropositionalEquality using (cong; trans; sym; subst)
import Real as B
import RealProperties as P
import Inverse as I
import DASHI.Foundations.BishopFiniteDegreeOneGeometricIdentityExact as NatReal
import DASHI.Foundations.IcosahedralSO3RestrictionJ0To35Exact as G
import DASHI.Foundations.GoldenIcosahedralAxisActionExact as A
import DASHI.Foundations.GoldenIcosahedralCutProjectActionExact as C
import DASHI.Foundations.GoldenCutProjectWindowPhasonExact as W
import DASHI.Foundations.GoldenCutProjectLatticeReopeningExact as L
import DASHI.Foundations.GoldenBishopCoefficientEmbeddingExact as E
import DASHI.Foundations.GoldenBishopFaithfulnessExact as F

open B using (ℝ; 0ℝ; 1ℝ; _≃_; _≤_; _<_; _+_; _-_; _*_; -_; ∣_∣; _≄0)
open A using (V3; vec; l0; l1; l2; l3; l4; l5)

data Axis : Set where
  x y z : Axis

coord : V3 → Axis → G.PhiInt
coord (vec a b c) x = a
coord (vec a b c) y = b
coord (vec a b c) z = c

realCoord : V3 → Axis → ℝ
realCoord v i = E.eval (coord v i)

realVecReflect : (v w : V3) → (∀ i → realCoord v i ≃ realCoord w i) → v ≡ w
realVecReflect (vec a b c) (vec d e f) eq
  rewrite F.faithful a d (eq x) | F.faithful b e (eq y) | F.faithful c f (eq z) = refl

physicalRealInjective : (a b : W.Lattice6) →
  (∀ i → realCoord (W.physical a) i ≃ realCoord (W.physical b) i) → a ≡ b
physicalRealInjective a b eq = L.physicalInjective a b (realVecReflect _ _ eq)

internalRealInjective : (a b : W.Lattice6) →
  (∀ i → realCoord (W.internal a) i ≃ realCoord (W.internal b) i) → a ≡ b
internalRealInjective a b eq = L.internalInjective a b (realVecReflect _ _ eq)

-- Archimedean escape along any strictly positive real displacement.
-- No compactness or classical excluded middle is needed.
positiveEscape : (u d M : ℝ) → 0ℝ < d →
  Σ Nat (λ n → M < (u + NatReal.natReal n * d))
positiveEscape u d M pos =
  suc (proj₁ arch) ,
  P.<-respˡ-≃ sumCancel
    (P.+-monoʳ-< u (P.<-respˡ-≃ cancel
      (P.*-monoˡ-<-pos (P.0<x⇒posx pos) (proj₂ arch))))
  where
    apart : d ≄0
    apart = inj₂ pos
    inv = I._⁻¹ d apart
    req = (M - u) * inv
    arch = P.archimedean-ℝ req
    cancel : req * d ≃ M - u
    cancel = P.≃-trans (P.*-assoc (M - u) inv d)
      (P.≃-trans (P.*-congʳ (I.*-inverseˡ d apart)) (P.*-identityʳ (M - u)))
    sumCancel : u + (M - u) ≃ M
    sumCancel = let open P.ℝ-Solver in
      solve 2 (λ u m → (u ⊕ (m ⊖ u)) ⊜ m) P.≃-refl u M

noPositiveSlope : (u d M : ℝ) →
  (∀ n → u + NatReal.natReal n * d ≤ M) → d ≤ 0ℝ
noPositiveSlope u d M bound = P.≮⇒≥ λ pos →
  let n , escape = positiveEscape u d M pos
  in P.<-irrefl P.≃-refl (P.<-≤-trans escape (bound n))

negZero : - 0ℝ ≃ 0ℝ
negZero = P.≃-trans (P.≃-symm (P.+-identityˡ (- 0ℝ))) (P.+-inverseʳ 0ℝ)

negativeToPositive : (d : ℝ) → d < 0ℝ → 0ℝ < - d
negativeToPositive d neg = P.<-respˡ-≃ negZero (P.neg-mono-< neg)

negAffine : (u d : ℝ) (n : Nat) →
  - (u + NatReal.natReal n * d) ≃ (- u) + NatReal.natReal n * (- d)
negAffine u d n = let open P.ℝ-Solver in
  solve 3 (λ u n d → (⊝ (u ⊕ (n ⊗ d))) ⊜ ((⊝ u) ⊕ (n ⊗ (⊝ d))))
    P.≃-refl u (NatReal.natReal n) d

boundedAffineZero : (u d M : ℝ) →
  (∀ n → ∣ u + NatReal.natReal n * d ∣ ≤ M) → d ≃ 0ℝ
boundedAffineZero u d M bound = P.≤-antisym
  (noPositiveSlope u d M (λ n → P.≤-trans P.x≤∣x∣ (bound n)))
  (P.≮⇒≥ λ neg →
    let n , escape = positiveEscape (- u) (- d) M (negativeToPositive d neg)
    in P.<-irrefl P.≃-refl (P.<-≤-trans escape (negativeBound n)))
  where
    negativeBound : (n : Nat) → (- u) + NatReal.natReal n * (- d) ≤ M
    negativeBound n =
      P.≤-respˡ-≃ (negAffine u d n)
        (P.≤-trans P.x≤∣x∣
          (P.≤-respˡ-≃ (P.≃-symm P.∣-x∣≃∣x∣) (bound n)))

-- Actual axial facet normals: no new spherical bounding window.
normal : Axis → V3
normal x = W.cross (C.internal l2) (C.internal l3)
normal y = W.cross (C.internal l4) (C.internal l5)
normal z = W.cross (C.internal l0) (C.internal l1)

c : G.PhiInt
c = G.phi-int (+ 2) (-[1+ 1 ])

normalX : normal x ≡ vec c G.phiZero G.phiZero
normalX = refl
normalY : normal y ≡ vec G.phiZero c G.phiZero
normalY = refl
normalZ : normal z ≡ vec G.phiZero G.phiZero c
normalZ = refl

-- Actual conjunction eliminators, selecting three of fifteen tests.
andLeft : (a b : Bool) → W.and a b ≡ true → a ≡ true
andLeft true b h = refl
andLeft false b ()

andRight : (a b : Bool) → W.and a b ≡ true → b ≡ true
andRight true b h = h
andRight false b ()

axialFacet : (v : V3) (i : Axis) →
  W.allFacets v ≡ true →
  W.nonnegative (A.addP (W.support (normal i))
    (A.negP (W.absP (A.dot (normal i) v)))) ≡ true
axialFacet v x h = andLeft _ _ (andRight _ _ (andRight _ _ (andRight _ _ (andRight _ _ (andRight _ _ (andRight _ _ (andRight _ _ (andRight _ _ (andRight _ _ (h))))))))))
axialFacet v y h = andLeft _ _ (andRight _ _ (andRight _ _ (andRight _ _ (andRight _ _ (andRight _ _ (andRight _ _ (andRight _ _ (andRight _ _ (andRight _ _ (andRight _ _ (andRight _ _ (andRight _ _ (andRight _ _ (andRight _ _ (h)))))))))))))))
axialFacet v z h = andLeft _ _ (h)

-- The exact Boolean arithmetic is the original source. Its ordered
-- soundness and absolute-value compatibility are the remaining analytic
-- payment, not new assumptions about the physical window.
record OrderedGoldenEvaluator : Set where
  field
    signSound : (p : G.PhiInt) → W.nonnegative p ≡ true → 0ℝ ≤ E.eval p
    absSound : (p : G.PhiInt) → E.eval (W.absP p) ≃ ∣ E.eval p ∣
open OrderedGoldenEvaluator public

differenceMeaning : (a b : G.PhiInt) →
  E.eval (A.addP a (A.negP b)) ≃ E.eval a - E.eval b
differenceMeaning a b = P.≃-trans (E.evalAdd a (A.negP b))
  (P.+-cong P.≃-refl (F.evalNeg b))

slabBound : (o : OrderedGoldenEvaluator) (v : V3) (i : Axis) →
  W.allFacets v ≡ true →
  ∣ E.eval (A.dot (normal i) v) ∣ ≤ E.eval (W.support (normal i))
slabBound o v i ok =
  P.≤-respˡ-≃ (absSound o (A.dot (normal i) v))
    (P.0≤y-x⇒x≤y
      (P.≤-respʳ-≃ (differenceMeaning (W.support (normal i)) (W.absP (A.dot (normal i) v)))
        (signSound o _ (axialFacet v i ok))))

windowOffset : V3 → W.Lattice6 → V3
windowOffset shift n = A.subV (A.scaleV (+ 2) (W.internal n)) shift

admittedSlab : (o : OrderedGoldenEvaluator) (shift : V3) (n : W.Lattice6) (i : Axis) →
  W.accepted shift n ≡ true →
  ∣ E.eval (A.dot (normal i) (windowOffset shift n)) ∣ ≤ E.eval (W.support (normal i))
admittedSlab o shift n i = slabBound o (windowOffset shift n) i

-- Reuse the previous lattice's injective internal chart, and show
-- zero displacement in all three actual axial slab marks forces
-- the original lattice displacement to be zero. The exact coefficient
-- scaling identity below is independent of a choice of real coordinates.
