module DASHI.Physics.YangMills.YMClayNativeEvenWilsonReflectionPositivityExact where

------------------------------------------------------------------------
-- ACTUAL FINITE OSTERWALDER--SEILER SITE-REFLECTION POSITIVITY &
-- ALL-DEPTH DYADIC REFLECTION INTERTWINING ON THE NATIVE SU(N) WILSON TOWER
--
-- External source calibration:
--   Konrad Osterwalder and Erhard Seiler,
--   "Gauge Field Theories on a Lattice",
--   Annals of Physics 110 (1978), 440--471.
--   DOI: 10.1016/0003-4916(78)90039-8.
--   (Theorem 2.1: site-reflection positivity of the Wilson lattice gauge
--   measure across t = 0 and t = K on a periodic lattice of even side 2K.)
--
--   Kenneth G. Wilson, "Confinement of Quarks",
--   Physical Review D 10 (1974), 2445--2459.
--   DOI: 10.1103/PhysRevD.10.2445.
--
--   Tadeusz Bałaban, "Averaging Operations for Lattice Gauge Theories",
--   Communications in Mathematical Physics 98 (1985), 17--51.
--   DOI: 10.1007/BF01211042.
--
-- DASHI contribution (all proofs below are constructed directly on the
-- repository's actual SU(N) periodic Wilson measure and dyadic tower, with
-- zero new postulates and no Peter--Weyl / representation-theory oracle):
--   1. Exact SU(N) link-field site reflection Theta on arbitrary periodic
--      4-tori, with exact plaquette trace invariance across all 6 planes.
--   2. Exact Boltzmann weight factorization W(U) = W0(U0) * W+(U+,U0) *
--      W+(Theta U-, U0) on EVERY even-side periodic lattice L = 2*(k+1).
--   3. Exact proof-directed product-Haar reordering onto the three-way
--      split (bonds0, bondsPlus, bondsMinus), Fubini product factorization,
--      and coordinatewise selective Haar inversion invariance.
--   4. Unconditional finite site-reflection positivity:
--        0 <= E_{2(k+1)}[ F(Theta U) * F(U) ]
--      for every observable F supported on non-negative-time bonds.
--   5. Exact all-depth dyadic reflection intertwining:
--        Block(Theta fine) = Theta(Block fine),
--        iteratedWord root (reflectWord w) stage U = iteratedWord root w stage (Theta U),
--      plus dyadic stability of positive-time plaquette words.
--   6. Direct attachment to YMClayE1D1NativeDyadicWilsonWordPhysicalSourceExact:
--      discharges the finite reflected-Gram positivity input for every even-side
--      root lattice (root = 1 + 2r), every finite marked family of positive-time
--      Wilson words, and every dyadic stage n >= 0, yielding continuum selected
--      real-word OS2 reflection positivity from word-moment convergence alone.
--
-- Explicit scope boundary:
--   - Relies on existing RealAnalysisAxioms and the three standard single-link /
--     scalar laws bundled in SiteReflectionOneLinkLaws (exp(a+b)=exp(a)*exp(b),
--     Re Tr(U^-1) = Re Tr(U), and compact-group one-link Haar unimodularity).
--   - Does NOT prove nonconstant word-moment convergence, full complex
--     distributional OS axioms, continuum mass gap, or Clay promotion.
------------------------------------------------------------------------

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Sigma using (Σ)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Nat.Base using (_≤_; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Data.Product using (_×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
import Data.Vec.Base as Vec
open import Relation.Binary.PropositionalEquality using (cong; cong₂; sym; trans; subst)

open import DASHI.Foundations.RealAnalysisAxioms using
  (ℝ; 0ℝ; 1ℝ; _+ℝ_; _-ℝ_; _*ℝ_; -ℝ_; _≤ℝ_; _<ℝ_;
   ≤ℝ-refl; ≤ℝ-trans; ≤ℝ-total; strictToNonnegative;
   +-comm; +-assoc; +-identityˡ; +-identityʳ;
   *-comm; *-assoc; *-distribˡ-+; *-distribʳ-+; mulOneʳ; mulZeroˡ; mulZeroʳ;
   negℝ-add; negℝ-order; negℝ-mul-neg; negEqSubZero; subSelf;
   mulNonnegative; addNonnegative)

import DASHI.Physics.YangMills.SUNMatrixCarrier as SUN
import DASHI.Physics.YangMills.YMClaySUNMatrixWilsonTraceGaugeExact as Trace
import DASHI.Physics.YangMills.YMClayFiniteProductHaarPermutationExact as Haar
import DASHI.Physics.YangMills.YMClayFiniteProductHaarOrderedAlgebraExact as Ordered
import DASHI.Physics.YangMills.YMClaySUNProductHaarGaugeFromOneLinkExact as Bilateral
import DASHI.Physics.Foundations.CMP119AntigravityRealGibbsDensityPositiveExact as Exp
import DASHI.Physics.YangMills.YMClayStrictPositiveRealExponentialCoreExact as CoreExp
import DASHI.Physics.YangMills.BalabanRealSequenceLimitByVanishingErrorExact as Seq
import DASHI.Physics.YangMills.BalabanCanonicalRealLimitAlgebraExact as RealLimit
import DASHI.Physics.YangMills.BalabanNormalizedExpectationConvergenceExact as Quotient
import DASHI.Physics.YangMills.BalabanNormalizedCylinderExpectationLimitExact as Division
import DASHI.Physics.YangMills.YangMillsClayPinnedPhysicalCarriersExact as Physical
import DASHI.Physics.YangMills.YangMillsPhysicalFiniteMeasureCylinderAlgebraExact as Finite
import DASHI.Physics.YangMills.YangMillsFinitePhysicalMeasureLimitExact as Limit
import DASHI.Physics.YangMills.YMClayOriginalVariableWilsonCovarianceSourceExact as Wilson

import DASHI.Physics.YangMills.BalabanPeriodicTorus4Carrier as Torus
import DASHI.Physics.YangMills.BalabanFiniteEnumerationDistinctExact as Unique
import DASHI.Physics.YangMills.BalabanClayT2PeriodicAdjacencyBFSExact as Adjacency
import DASHI.Physics.YangMills.BalabanClayGate4PeriodicCoordinateClosureExact as Closure
import DASHI.Physics.YangMills.BalabanClayGate4PeriodicBondPathBianchiExact as Bond
import DASHI.Physics.YangMills.BalabanClayGate4LiteralPeriodicPlaquetteWitnessExact as Plaquette
import DASHI.Physics.YangMills.YMClayNativePositiveBondEnumerationVectorExact as Codec
import DASHI.Physics.YangMills.YMClaySUNPeriodicWilsonDensityCoreExact as Density
import DASHI.Physics.YangMills.YMClaySUNVariablePeriodicGibbsGaugeExact as Variable
import DASHI.Physics.YangMills.YMClaySUNVariablePhysicalCutoffFamilyExact as Family
import DASHI.Physics.YangMills.YMClaySUNNativeBlockedPositiveHolonomyExact as Block
import DASHI.Physics.YangMills.YMClayNativeBlockedPositiveHolonomyGaugeExact as NativeBlock
import DASHI.Physics.YangMills.YMClayD1OriginalWilsonPathSupportExtensionalExact as Path
import DASHI.Physics.YangMills.YMClayE1OriginalSUNFiniteCylinderLawsExact as E1
import DASHI.Physics.YangMills.YMClayE1OriginalDyadicRefinementSourceExact as DRef
import DASHI.Physics.YangMills.YMClayE1D1NativeDyadicWilsonWordPhysicalSourceExact as WordSrc
import DASHI.Physics.YangMills.YMClayNativeEvenSiteReflectionGeometryExact as Geo

------------------------------------------------------------------------
-- 0. Elementary scalar & Vec/List permutation helpers (lightweight)
------------------------------------------------------------------------

squareNonnegative : ∀ (x : ℝ) → 0ℝ ≤ℝ (x *ℝ x)
squareNonnegative x with ≤ℝ-total 0ℝ x
... | inj₁ nonneg = mulNonnegative nonneg nonneg
... | inj₂ nonpos =
  let
    negZero : -ℝ 0ℝ ≡ 0ℝ
    negZero = trans (negEqSubZero 0ℝ) (subSelf 0ℝ)
    negXNonneg : 0ℝ ≤ℝ (-ℝ x)
    negXNonneg = subst (_≤ℝ (-ℝ x)) negZero (negℝ-order nonpos)
  in
  subst (0ℝ ≤ℝ_) (negℝ-mul-neg x x) (mulNonnegative negXNonneg negXNonneg)

-- Real sum permutation over DuplicateFree lists with identical membership.
realSumAppend : ∀ {A : Set} (xs ys : List A) (f : A → ℝ) →
  Variable.realSumMap (Torus._++_ xs ys) f
  ≡ Variable.realSumMap xs f +ℝ Variable.realSumMap ys f
realSumAppend [] ys f = sym (+-identityˡ (Variable.realSumMap ys f))
realSumAppend (x ∷ xs) ys f =
  trans (cong (f x +ℝ_) (realSumAppend xs ys f))
    (sym (+-assoc (f x) (Variable.realSumMap xs f) (Variable.realSumMap ys f)))

realSumMap : ∀ {A B : Set} (g : A → B) (xs : List A) (f : B → ℝ) →
  Variable.realSumMap (Torus.map g xs) f
  ≡ Variable.realSumMap xs (λ x → f (g x))
realSumMap g [] f = refl
realSumMap g (x ∷ xs) f = cong (f (g x) +ℝ_) (realSumMap g xs f)

realSumCong : ∀ {A : Set} (xs : List A) (f g : A → ℝ) →
  (∀ x → x Torus.∈ xs → f x ≡ g x) →
  Variable.realSumMap xs f ≡ Variable.realSumMap xs g
realSumCong [] f g _ = refl
realSumCong (x ∷ xs) f g same =
  cong₂ _+ℝ_ (same x Torus.here) (realSumCong xs f g (λ y m → same y (Torus.there m)))

realSumRemove : ∀ {A : Set} {x : A} (xs : List A) (m : x Torus.∈ xs) (f : A → ℝ) →
  Variable.realSumMap xs f
  ≡ f x +ℝ Variable.realSumMap (Geo.removeElem xs m) f
realSumRemove (x ∷ xs) Torus.here f = refl
realSumRemove (y ∷ xs) (Torus.there m) f =
  trans (cong (f y +ℝ_) (realSumRemove xs m f))
    (trans (sym (+-assoc (f y) (f _) (Variable.realSumMap (Geo.removeElem xs m) f)))
      (trans (cong (_+ℝ Variable.realSumMap (Geo.removeElem xs m) f) (+-comm (f y) (f _)))
        (+-assoc (f _) (f y) (Variable.realSumMap (Geo.removeElem xs m) f))))

realSumPermutation : ∀ {A : Set} (xs ys : List A) →
  Unique.DuplicateFree xs → Unique.DuplicateFree ys →
  (∀ {z} → z Torus.∈ xs → z Torus.∈ ys) →
  (∀ {z} → z Torus.∈ ys → z Torus.∈ xs) →
  (f : A → ℝ) →
  Variable.realSumMap xs f ≡ Variable.realSumMap ys f
realSumPermutation [] [] _ _ _ _ f = refl
realSumPermutation [] (y ∷ ys) _ _ _ ys⊆xs f with ys⊆xs Torus.here
... | ()
realSumPermutation (x ∷ xs) ys (Unique._∷-free_ x∉xs dfx) dfy xs⊆ys ys⊆xs f =
  trans
    (cong (f x +ℝ_) (realSumPermutation xs ys' dfx dfy' sub1 sub2 f))
    (sym (realSumRemove ys m f))
  where
    m = xs⊆ys Torus.here
    ys' = Geo.removeElem ys m
    dfy' = Geo.removeDuplicateFree ys m dfy
    sub1 : ∀ {z} → z Torus.∈ xs → z Torus.∈ ys'
    sub1 {z} z∈xs =
      Geo.removeOther ys m (xs⊆ys (Torus.there z∈xs))
        (λ eq → x∉xs (subst (Torus._∈ xs) eq z∈xs))
    sub2 : ∀ {z} → z Torus.∈ ys' → z Torus.∈ xs
    sub2 {z} z∈ys' with Unique.hereEq (ys⊆xs (Geo.removeMember ys m z∈ys'))
    ... | inj₁ eq = ⊥-elim (Geo.notInRemove ys m dfy (subst (Torus._∈ ys') eq z∈ys'))
    ... | inj₂ z∈xs = z∈xs

realSumCartesian : ∀ {A B : Set} (xs : List A) (ys : List B) (f : Torus.Product A B → ℝ) →
  Variable.realSumMap xs (λ x → Variable.realSumMap (Torus.map (Torus.pair x) ys) f)
  ≡ Variable.realSumMap (Torus.cartesian xs ys) f
realSumCartesian [] ys f = refl
realSumCartesian (x ∷ xs) ys f =
  trans (cong (Variable.realSumMap (Torus.map (Torus.pair x) ys) f +ℝ_)
          (realSumCartesian xs ys f))
    (sym (realSumAppend (Torus.map (Torus.pair x) ys) (Torus.cartesian xs ys) f))

-- Lightweight proof-directed Vec permutation (avoids side-four import cone).
labelsOf : ∀ {A : Set} {n} → Vec.Vec A n → List A
labelsOf Vec.[] = []
labelsOf (x Vec.∷ xs) = x ∷ labelsOf xs

labelsOfListValues : ∀ {A : Set} (xs : List A) →
  labelsOf (Codec.listValues xs (λ x → x)) ≡ xs
labelsOfListValues [] = refl
labelsOfListValues (x ∷ xs) = cong (x ∷_) (labelsOfListValues xs)

labelsOfCast : ∀ {A : Set} {n m} (eq : n ≡ m) (xs : Vec.Vec A n) →
  labelsOf (subst (Vec.Vec A) eq xs) ≡ labelsOf xs
labelsOfCast refl xs = refl

pullMember : ∀ {A : Set} {n} {x : A} (source : Vec.Vec A n) →
  x Torus.∈ labelsOf source → Haar.LinkPermutation n
pullMember Vec.[] ()
pullMember (h Vec.∷ tail) Torus.here = Haar.identity
pullMember (h Vec.∷ Vec.[]) (Torus.there ())
pullMember (h Vec.∷ (j Vec.∷ tail)) (Torus.there member) =
  Haar.compose Haar.swapHead (Haar.fixHead (pullMember (j Vec.∷ tail) member))

pullMemberHead : ∀ {A : Set} {n} {x : A}
    (source : Vec.Vec A (suc n)) (member : x Torus.∈ labelsOf source) →
  Vec.head (Haar.permuteLinks (pullMember source member) source) ≡ x
pullMemberHead (h Vec.∷ tail) Torus.here = refl
pullMemberHead (h Vec.∷ Vec.[]) (Torus.there ())
pullMemberHead (h Vec.∷ (j Vec.∷ tail)) (Torus.there member)
  with Haar.permuteLinks (pullMember (j Vec.∷ tail) member) (j Vec.∷ tail)
     | pullMemberHead (j Vec.∷ tail) member
... | h' Vec.∷ tail' | eq = eq

permuteMemberForward : ∀ {A : Set} {n} {x : A}
    (program : Haar.LinkPermutation n) (source : Vec.Vec A n) →
  x Torus.∈ labelsOf source →
  x Torus.∈ labelsOf (Haar.permuteLinks program source)
permuteMemberForward Haar.identity source member = member
permuteMemberForward (Haar.compose p q) source member =
  permuteMemberForward p (Haar.permuteLinks q source)
    (permuteMemberForward q source member)
permuteMemberForward (Haar.fixHead p) (h Vec.∷ tail) Torus.here = Torus.here
permuteMemberForward (Haar.fixHead p) (h Vec.∷ tail) (Torus.there member) =
  Torus.there (permuteMemberForward p tail member)
permuteMemberForward Haar.swapHead (h Vec.∷ (j Vec.∷ tail)) Torus.here =
  Torus.there Torus.here
permuteMemberForward Haar.swapHead (h Vec.∷ (j Vec.∷ tail)) (Torus.there Torus.here) =
  Torus.here
permuteMemberForward Haar.swapHead (h Vec.∷ (j Vec.∷ tail))
  (Torus.there (Torus.there member)) = Torus.there (Torus.there member)

dropDifferentHead : ∀ {A : Set} {n} {x : A} (source : Vec.Vec A (suc n)) →
  (x ≡ Vec.head source → ⊥) → x Torus.∈ labelsOf source →
  x Torus.∈ labelsOf (Vec.tail source)
dropDifferentHead (h Vec.∷ tail) notHead Torus.here = ⊥-elim (notHead refl)
dropDifferentHead (h Vec.∷ tail) notHead (Torus.there member) = member

fixHeadActs : ∀ {A : Set} {n} (p : Haar.LinkPermutation n) (v : Vec.Vec A (suc n)) →
  Haar.permuteLinks (Haar.fixHead p) v ≡ Vec.head v Vec.∷ Haar.permuteLinks p (Vec.tail v)
fixHeadActs p (h Vec.∷ tail) = refl

record CertifiedReordering {A : Set} {n} (source target : Vec.Vec A n) : Set where
  field
    reorderProgram : Haar.LinkPermutation n
    reorderExact : Haar.permuteLinks reorderProgram source ≡ target
open CertifiedReordering public

certifiedReorder : ∀ {A : Set} {n} (target source : Vec.Vec A n) →
  Unique.DuplicateFree (labelsOf target) →
  (∀ {x} → x Torus.∈ labelsOf target → x Torus.∈ labelsOf source) →
  CertifiedReordering source target
certifiedReorder Vec.[] Vec.[] Unique.[]-free included =
  record { reorderProgram = Haar.identity ; reorderExact = refl }
certifiedReorder (desired Vec.∷ wantedTail) source
    (Unique._∷-free_ absent distinctTail) included =
  let
    selected = included Torus.here
    bubble = pullMember source selected
    moved = Haar.permuteLinks bubble source
    firstExact = pullMemberHead source selected
    tailIncluded : ∀ {x} → x Torus.∈ labelsOf wantedTail →
      x Torus.∈ labelsOf (Vec.tail moved)
    tailIncluded member = dropDifferentHead moved
      (λ eq → absent (subst (Torus._∈ labelsOf wantedTail) (trans eq firstExact) member))
      (permuteMemberForward bubble source (included (Torus.there member)))
    continuation = certifiedReorder wantedTail (Vec.tail moved) distinctTail tailIncluded
  in record
    { reorderProgram = Haar.compose (Haar.fixHead (reorderProgram continuation)) bubble
    ; reorderExact = trans (fixHeadActs (reorderProgram continuation) moved)
        (cong₂ Vec._∷_ firstExact (reorderExact continuation))
    }

mapListValues : ∀ {A B C : Set} (xs : List A) (f : B → C) (g : A → B) →
  Vec.map f (Codec.listValues xs g) ≡ Codec.listValues xs (λ x → f (g x))
mapListValues [] f g = refl
mapListValues (x ∷ xs) f g = cong (Vec._∷_ (f (g x))) (mapListValues xs f g)

mapCast : ∀ {A B : Set} {n m} (eq : n ≡ m) (f : A → B) (v : Vec.Vec A n) →
  Vec.map f (subst (Vec.Vec A) eq v) ≡ subst (Vec.Vec B) eq (Vec.map f v)
mapCast refl f v = refl

permuteLinksMap : ∀ {A B : Set} {n} (f : A → B)
    (p : Haar.LinkPermutation n) (v : Vec.Vec A n) →
  Vec.map f (Haar.permuteLinks p v) ≡ Haar.permuteLinks p (Vec.map f v)
permuteLinksMap f Haar.identity v = refl
permuteLinksMap f (Haar.compose p q) v =
  trans (permuteLinksMap f p (Haar.permuteLinks q v))
    (cong (Haar.permuteLinks p) (permuteLinksMap f q v))
permuteLinksMap f (Haar.fixHead p) (h Vec.∷ tail) =
  cong (Vec._∷_ (f h)) (permuteLinksMap f p tail)
permuteLinksMap f Haar.swapHead (a Vec.∷ (b Vec.∷ tail)) = refl

substCancelL : ∀ {A : Set} {n m} (eq : n ≡ m) (v : Vec.Vec A n) →
  subst (Vec.Vec A) (sym eq) (subst (Vec.Vec A) eq v) ≡ v
substCancelL refl v = refl

substCancelR : ∀ {A : Set} {n m} (eq : n ≡ m) (v : Vec.Vec A m) →
  subst (Vec.Vec A) eq (subst (Vec.Vec A) (sym eq) v) ≡ v
substCancelR refl v = refl

-- Product Haar helpers (congruence, cast, Vec._++_ splitting, Fubini product)
productIntegralCong : ∀ {Link : Set} {n} (source : Haar.OneLinkProductHaar Link)
    (f g : Vec.Vec Link n → ℝ) →
  (∀ v → f v ≡ g v) →
  Haar.productIntegral source f ≡ Haar.productIntegral source g
productIntegralCong {n = zero} source f g same = same Vec.[]
productIntegralCong {n = suc n} source f g same =
  Haar.integrateCongruent source _ _
    (λ u → productIntegralCong source (λ t → f (u Vec.∷ t)) (λ t → g (u Vec.∷ t))
      (λ t → same (u Vec.∷ t)))

productIntegralCast : ∀ {Link : Set} {n m} (eq : n ≡ m)
    (source : Haar.OneLinkProductHaar Link) (f : Vec.Vec Link m → ℝ) →
  Haar.productIntegral source (λ v → f (subst (Vec.Vec Link) eq v))
  ≡ Haar.productIntegral source f
productIntegralCast refl source f = refl

productIntegralAppend : ∀ {Link : Set} (n1 n2 : Nat)
    (source : Haar.OneLinkProductHaar Link) (f : Vec.Vec Link (n1 + n2) → ℝ) →
  Haar.productIntegral {n = n1 + n2} source f
  ≡ Haar.productIntegral {n = n1} source (λ (v1 : Vec.Vec Link n1) →
      Haar.productIntegral {n = n2} source (λ (v2 : Vec.Vec Link n2) → f (v1 Vec.++ v2)))
productIntegralAppend zero n2 source f = refl
productIntegralAppend (suc n1) n2 source f =
  Haar.integrateCongruent source _ _
    (λ u → productIntegralAppend n1 n2 source (λ tail → f (u Vec.∷ tail)))

productIntegralDisjointProduct : ∀ {Link : Set} {n1 n2}
    (source : Haar.OneLinkProductHaar Link)
    (ordered : Ordered.OneLinkOrderedHaarAlgebra source)
    (f : Vec.Vec Link n1 → ℝ) (g : Vec.Vec Link n2 → ℝ) →
  Haar.productIntegral source (λ v1 →
    Haar.productIntegral source (λ v2 → f v1 *ℝ g v2))
  ≡ Haar.productIntegral source f *ℝ Haar.productIntegral source g
productIntegralDisjointProduct source ordered f g =
  let G = Haar.productIntegral source g in
  trans
    (productIntegralCong source _ (λ v1 → f v1 *ℝ G)
      (λ v1 → Ordered.productIntegralScale source ordered (f v1) g))
    (trans
      (productIntegralCong source (λ v1 → f v1 *ℝ G) (λ v1 → G *ℝ f v1)
        (λ v1 → *-comm (f v1) G))
      (trans (Ordered.productIntegralScale source ordered G f)
        (*-comm G (Haar.productIntegral source f))))

-- memberValue under cast, append, and map:
memberValueCast : ∀ {A B : Set} {x : A} {xs : List A} {m : Nat}
    (eq : Codec.listLength xs ≡ m) (mem : x Torus.∈ xs) (v : Vec.Vec B m) →
  Codec.memberValue mem (subst (Vec.Vec B) (sym eq) v)
  ≡ Codec.memberValue mem (subst (Vec.Vec B) (sym eq) v)
memberValueCast eq mem v = refl

substCons : ∀ {B : Set} {m k : Nat} (eq : m ≡ k) (h : B) (v : Vec.Vec B k) →
  subst (Vec.Vec B) (sym (cong suc eq)) (h Vec.∷ v)
  ≡ h Vec.∷ subst (Vec.Vec B) (sym eq) v
substCons refl h v = refl

memberValueAppendLeft : ∀ {A B : Set} {x : A} {xs ys : List A}
    (mem : x Torus.∈ xs)
    (vx : Vec.Vec B (Codec.listLength xs)) (vy : Vec.Vec B (Codec.listLength ys)) →
  Codec.memberValue (Torus.appendMembershipLeft {ys = ys} mem)
    (subst (Vec.Vec B) (sym (Codec.listLengthAppend xs ys)) (vx Vec.++ vy))
  ≡ Codec.memberValue mem vx
memberValueAppendLeft {xs = x ∷ xs} {ys = ys} Torus.here (h Vec.∷ tx) vy =
  cong (Codec.memberValue {xs = x ∷ Torus._++_ xs ys} Torus.here)
    (substCons (Codec.listLengthAppend xs ys) h (tx Vec.++ vy))
memberValueAppendLeft {xs = y ∷ xs} {ys = ys} (Torus.there mem) (h Vec.∷ tx) vy =
  trans
    (cong (Codec.memberValue {xs = y ∷ Torus._++_ xs ys}
        (Torus.there (Torus.appendMembershipLeft {ys = ys} mem)))
      (substCons (Codec.listLengthAppend xs ys) h (tx Vec.++ vy)))
    (memberValueAppendLeft mem tx vy)

memberValueAppendRight : ∀ {A B : Set} {x : A} {xs ys : List A}
    (mem : x Torus.∈ ys)
    (vx : Vec.Vec B (Codec.listLength xs)) (vy : Vec.Vec B (Codec.listLength ys)) →
  Codec.memberValue (Torus.appendMembershipRight {xs = xs} mem)
    (subst (Vec.Vec B) (sym (Codec.listLengthAppend xs ys)) (vx Vec.++ vy))
  ≡ Codec.memberValue mem vy
memberValueAppendRight {xs = []} mem Vec.[] vy = refl
memberValueAppendRight {xs = y ∷ xs} {ys = ys} mem (h Vec.∷ tx) vy =
  trans
    (cong (Codec.memberValue {xs = y ∷ Torus._++_ xs ys}
        (Torus.there (Torus.appendMembershipRight {xs = xs} mem)))
      (substCons (Codec.listLengthAppend xs ys) h (tx Vec.++ vy)))
    (memberValueAppendRight {xs = xs} mem tx vy)

memberValueMap : ∀ {A B C : Set} {x : A} {xs : List A} (g : A → B)
    (mem : x Torus.∈ xs) (v : Vec.Vec C (Codec.listLength xs)) →
  Codec.memberValue (Torus.mapMembership g mem)
    (subst (Vec.Vec C) (sym (Codec.listLengthMap g xs)) v)
  ≡ Codec.memberValue mem v
memberValueMap {xs = x ∷ xs} g Torus.here (h Vec.∷ t) =
  cong (Codec.memberValue {xs = g x ∷ Torus.map g xs} Torus.here)
    (substCons (Codec.listLengthMap g xs) h t)
memberValueMap {xs = y ∷ xs} g (Torus.there mem) (h Vec.∷ t) =
  trans
    (cong (Codec.memberValue {xs = g y ∷ Torus.map g xs}
        (Torus.there (Torus.mapMembership g mem)))
      (substCons (Codec.listLengthMap g xs) h t))
    (memberValueMap g mem t)

------------------------------------------------------------------------
-- 1. Main physical-source module
------------------------------------------------------------------------

module _
    {Matrix Complex : Set} {N : Nat}
    (theory : SUN.CertifiedSUNMatrixTheory N Matrix Complex)
    (traceData : Trace.SUNMatrixRealTrace {Scalar = ℝ} theory)
    (exponential : Exp.StrictPositiveRealExponential)
    (beta : Nat → ℝ)
    (oneLink : Haar.OneLinkProductHaar (SUN.SUNMatrixElement theory))
    (bilateral : Bilateral.OneLinkSUNBilateralHaar theory oneLink)
    (ordered : Ordered.OneLinkOrderedHaarAlgebra oneLink)
    (strict : Ordered.OneLinkStrictlyPositiveIntegration oneLink)
    {sequenceLimit : Seq.RealSequenceLimitByVanishingError}
    (limitLaws : RealLimit.CanonicalRealLimitLaws sequenceLimit)
    (quotient :
      Quotient.RealQuotientConvergenceAuthority
        (RealLimit.Converges sequenceLimit))
    (division :
      Division.RealDivisionAlgebra
        (RealLimit.canonicalCylinderAlgebra limitLaws) quotient)
    (strictToNonzero : ∀ value → 0ℝ <ℝ value → Quotient.Nonzero quotient value)
  where

  Link : Set
  Link = SUN.SUNMatrixElement theory

  group : Bond.ExactLinkGroup Link
  group = Density.periodicSUNLinkGroup theory

  Links : Nat → Set
  Links = Variable.SUNPeriodicLinks theory

  -- Three standard single-link / scalar laws required by Osterwalder--Seiler
  -- site reflection positivity (not 4D lattice axioms):
  --   * multiplicative law of real exp: exp(a + b) = exp(a) * exp(b);
  --   * real trace of inverse SU(N) matrix: Re Tr(U^-1) = Re Tr(U);
  --   * unimodularity of one-link compact Haar: int f(U^-1) dU = int f(U) dU.
  record SiteReflectionOneLinkLaws : Set₁ where
    field
      expAdd : ∀ a b →
        Exp.expReal exponential (a +ℝ b)
        ≡ Exp.expReal exponential a *ℝ Exp.expReal exponential b
      traceInverse : ∀ (U : Link) →
        Trace.matrixWilsonValue traceData (SUN.sunInverse theory U)
        ≡ Trace.matrixWilsonValue traceData U
      oneInverseInvariant : ∀ (observable : Link → ℝ) →
        Haar.integrateOne oneLink (λ U → observable (SUN.sunInverse theory U))
        ≡ Haar.integrateOne oneLink observable

  open SiteReflectionOneLinkLaws public

  ----------------------------------------------------------------------
  -- 2. Link-field site reflection Theta & 6-plane plaquette trace law
  ----------------------------------------------------------------------

  reflectLinks : ∀ {n} → Links n → Links n
  reflectLinks links (Torus.pair site Torus.zeroᵢ) =
    SUN.sunInverse theory (links (Torus.pair (Geo.reflectTemporalStartSite site) Torus.zeroᵢ))
  reflectLinks links (Torus.pair site (Torus.sucᵢ a)) =
    links (Torus.pair (Geo.reflectSite site) (Torus.sucᵢ a))

  reflectLinksInvolutive : ∀ {n} (links : Links n) (b : Torus.PositiveBond (suc n)) →
    reflectLinks (reflectLinks links) b ≡ links b
  reflectLinksInvolutive links (Torus.pair site Torus.zeroᵢ) =
    trans
      (cong (SUN.sunInverse theory)
        (cong (SUN.sunInverse theory)
          (cong (λ s → links (Torus.pair s Torus.zeroᵢ))
            (Geo.reflectTemporalStartSiteInvolutive site))))
      (Bond.inverseInverse group (links (Torus.pair site Torus.zeroᵢ)))
  reflectLinksInvolutive links (Torus.pair site (Torus.sucᵢ a)) =
    cong (λ s → links (Torus.pair s (Torus.sucᵢ a)))
      (Geo.reflectSiteInvolutive site)

  -- Four-element group/trace cyclic-inverse identity for temporal plaquettes:
  -- Tr(a^-1 * (d * (c * (b^-1 * e)))) ≡ Tr(a * (b * (c^-1 * (d^-1 * e)))).
  traceCycleInv4 :
    (laws : SiteReflectionOneLinkLaws) →
    ∀ (a b c d : Link) →
    Trace.matrixWilsonValue traceData
      (Bond.multiply group (Bond.inverse group a)
        (Bond.multiply group d
          (Bond.multiply group c
            (Bond.multiply group (Bond.inverse group b) (Bond.identity group)))))
    ≡
    Trace.matrixWilsonValue traceData
      (Bond.multiply group a
        (Bond.multiply group b
          (Bond.multiply group (Bond.inverse group c)
            (Bond.multiply group (Bond.inverse group d) (Bond.identity group)))))
  traceCycleInv4 laws a b c d =
    let
      _*g_ = Bond.multiply group
      inv = Bond.inverse group
      idg = Bond.identity group
      rhsCore = a *g (b *g (inv c *g inv d))
      lhsCore = inv a *g (d *g (c *g inv b))
      -- Step 1: drop trailing *g idg on both sides.
      lhsDrop : inv a *g (d *g (c *g (inv b *g idg))) ≡ lhsCore
      lhsDrop = cong (λ v → inv a *g (d *g (c *g v))) (Bond.identityRight group (inv b))
      rhsDrop : a *g (b *g (inv c *g (inv d *g idg))) ≡ rhsCore
      rhsDrop = cong (λ v → a *g (b *g (inv c *g v))) (Bond.identityRight group (inv d))
      -- Step 2: compute inv rhsCore = (d *g (c *g inv b)) *g inv a.
      invRhs : inv rhsCore ≡ (d *g (c *g inv b)) *g inv a
      invRhs =
        trans (Bond.inverseProduct group a (b *g (inv c *g inv d)))
          (cong (_*g inv a)
            (trans (Bond.inverseProduct group b (inv c *g inv d))
              (trans
                (cong (_*g inv b)
                  (trans (Bond.inverseProduct group (inv c) (inv d))
                    (cong₂ _*g_ (Bond.inverseInverse group d) (Bond.inverseInverse group c))))
                (Bond.multiplyAssociative group d c (inv b)))))
    in
    trans (cong (Trace.matrixWilsonValue traceData) lhsDrop)
      (trans (Trace.sunTraceCyclic traceData (inv a) (d *g (c *g inv b)))
        (trans (cong (Trace.matrixWilsonValue traceData) (sym invRhs))
          (trans (traceInverse laws rhsCore)
            (cong (Trace.matrixWilsonValue traceData) (sym rhsDrop)))))

  -- Exact 6-plane plaquette trace reflection identity for ALL n and ALL links!
  plaquetteTraceReflected :
    (laws : SiteReflectionOneLinkLaws) →
    ∀ {n} (links : Links n) (p : Plaquette.PeriodicPlaquette n) →
    Trace.matrixWilsonValue traceData
      (Density.periodicSUNPositivePlaquette theory n (reflectLinks links) p)
    ≡
    Trace.matrixWilsonValue traceData
      (Density.periodicSUNPositivePlaquette theory n links (Geo.reflectPlaquette p))
  -- Spatial planes 3, 4, 5: spatial steps commute definitionally with reflectSite!
  plaquetteTraceReflected laws links (Torus.pair (Torus.pair (Torus.pair t x) (Torus.pair y z))
    (Torus.sucᵢ (Torus.sucᵢ (Torus.sucᵢ Torus.zeroᵢ)))) = refl
  plaquetteTraceReflected laws links (Torus.pair (Torus.pair (Torus.pair t x) (Torus.pair y z))
    (Torus.sucᵢ (Torus.sucᵢ (Torus.sucᵢ (Torus.sucᵢ Torus.zeroᵢ))))) = refl
  plaquetteTraceReflected laws links (Torus.pair (Torus.pair (Torus.pair t x) (Torus.pair y z))
    (Torus.sucᵢ (Torus.sucᵢ (Torus.sucᵢ (Torus.sucᵢ (Torus.sucᵢ Torus.zeroᵢ)))))) = refl
  -- Temporal plane 0: (axis0, axis1)
  plaquetteTraceReflected laws {n} links
    (Torus.pair (Torus.pair (Torus.pair t x) (Torus.pair y z)) Torus.zeroᵢ) =
    let
      s* = Torus.pair (Torus.pair (Geo.complement t) x) (Torus.pair y z)
      x' = Adjacency.cyclicSuccessor x
      t' = Adjacency.cyclicSuccessor (Geo.complement t)
      a = links (Torus.pair s* Plaquette.axis0)
      b = links (Torus.pair (Torus.pair (Torus.pair t' x) (Torus.pair y z)) Plaquette.axis1)
      c = links (Torus.pair (Torus.pair (Torus.pair (Geo.complement t) x') (Torus.pair y z)) Plaquette.axis0)
      d = links (Torus.pair s* Plaquette.axis1)
      lhsEq : Density.periodicSUNPositivePlaquette theory n (reflectLinks links)
                (Torus.pair (Torus.pair (Torus.pair t x) (Torus.pair y z)) Torus.zeroᵢ)
            ≡ Bond.multiply group (Bond.inverse group a)
                (Bond.multiply group d
                  (Bond.multiply group c
                    (Bond.multiply group (Bond.inverse group b) (Bond.identity group))))
      lhsEq =
        cong (Bond.multiply group (Bond.inverse group a))
          (cong₂ (Bond.multiply group)
            (cong (λ v → links (Torus.pair (Torus.pair (Torus.pair v x) (Torus.pair y z)) Plaquette.axis1))
              (Geo.reflectTimeSuccessor t))
            (cong₂ (Bond.multiply group)
              (trans
                (cong (λ v → Bond.inverse group (Bond.inverse group
                  (links (Torus.pair (Torus.pair (Torus.pair (Geo.complement v) x') (Torus.pair y z)) Plaquette.axis0))))
                  (Closure.predecessorAfterSuccessor t))
                (Bond.inverseInverse group c))
              (trans
                (cong (λ v → Bond.multiply group (Bond.inverse group
                  (links (Torus.pair (Torus.pair (Torus.pair (Geo.reflectTime (Adjacency.cyclicPredecessor (Adjacency.cyclicSuccessor t))) v) (Torus.pair y z)) Plaquette.axis1)))
                  (Bond.identity group))
                  (Closure.predecessorAfterSuccessor x))
                (cong (λ u → Bond.multiply group (Bond.inverse group
                  (links (Torus.pair (Torus.pair (Torus.pair (Geo.reflectTime u) x) (Torus.pair y z)) Plaquette.axis1)))
                  (Bond.identity group))
                  (Closure.predecessorAfterSuccessor t)))))
      rhsEq : Density.periodicSUNPositivePlaquette theory n links
                (Geo.reflectPlaquette (Torus.pair (Torus.pair (Torus.pair t x) (Torus.pair y z)) Torus.zeroᵢ))
            ≡ Bond.multiply group a
                (Bond.multiply group b
                  (Bond.multiply group (Bond.inverse group c)
                    (Bond.multiply group (Bond.inverse group d) (Bond.identity group))))
      rhsEq =
        cong (Bond.multiply group a)
          (cong (Bond.multiply group b)
            (cong₂ (Bond.multiply group)
              (cong (λ v → Bond.inverse group (links (Torus.pair (Torus.pair (Torus.pair v x') (Torus.pair y z)) Plaquette.axis0)))
                (Closure.predecessorAfterSuccessor (Geo.complement t)))
              (cong (λ v → Bond.multiply group (Bond.inverse group v) (Bond.identity group))
                (trans
                  (cong (λ u → links (Torus.pair (Torus.pair (Torus.pair u (Adjacency.cyclicPredecessor x')) (Torus.pair y z)) Plaquette.axis1))
                    (Closure.predecessorAfterSuccessor (Geo.complement t)))
                  (cong (λ u → links (Torus.pair (Torus.pair (Torus.pair (Geo.complement t) u) (Torus.pair y z)) Plaquette.axis1))
                    (Closure.predecessorAfterSuccessor x))))))
    in
    trans (cong (Trace.matrixWilsonValue traceData) lhsEq)
      (trans (traceCycleInv4 laws a b c d)
        (cong (Trace.matrixWilsonValue traceData) (sym rhsEq)))
  -- Temporal plane 1: (axis0, axis2)
  plaquetteTraceReflected laws {n} links
    (Torus.pair (Torus.pair (Torus.pair t x) (Torus.pair y z)) (Torus.sucᵢ Torus.zeroᵢ)) =
    let
      s* = Torus.pair (Torus.pair (Geo.complement t) x) (Torus.pair y z)
      y' = Adjacency.cyclicSuccessor y
      t' = Adjacency.cyclicSuccessor (Geo.complement t)
      a = links (Torus.pair s* Plaquette.axis0)
      b = links (Torus.pair (Torus.pair (Torus.pair t' x) (Torus.pair y z)) Plaquette.axis2)
      c = links (Torus.pair (Torus.pair (Torus.pair (Geo.complement t) x) (Torus.pair y' z)) Plaquette.axis0)
      d = links (Torus.pair s* Plaquette.axis2)
      lhsEq : Density.periodicSUNPositivePlaquette theory n (reflectLinks links)
                (Torus.pair (Torus.pair (Torus.pair t x) (Torus.pair y z)) (Torus.sucᵢ Torus.zeroᵢ))
            ≡ Bond.multiply group (Bond.inverse group a)
                (Bond.multiply group d
                  (Bond.multiply group c
                    (Bond.multiply group (Bond.inverse group b) (Bond.identity group))))
      lhsEq =
        cong (Bond.multiply group (Bond.inverse group a))
          (cong₂ (Bond.multiply group)
            (cong (λ v → links (Torus.pair (Torus.pair (Torus.pair v x) (Torus.pair y z)) Plaquette.axis2))
              (Geo.reflectTimeSuccessor t))
            (cong₂ (Bond.multiply group)
              (trans
                (cong (λ v → Bond.inverse group (Bond.inverse group
                  (links (Torus.pair (Torus.pair (Torus.pair (Geo.complement v) x) (Torus.pair y' z)) Plaquette.axis0))))
                  (Closure.predecessorAfterSuccessor t))
                (Bond.inverseInverse group c))
              (trans
                (cong (λ v → Bond.multiply group (Bond.inverse group
                  (links (Torus.pair (Torus.pair (Torus.pair (Geo.reflectTime (Adjacency.cyclicPredecessor (Adjacency.cyclicSuccessor t))) x) (Torus.pair v z)) Plaquette.axis2)))
                  (Bond.identity group))
                  (Closure.predecessorAfterSuccessor y))
                (cong (λ u → Bond.multiply group (Bond.inverse group
                  (links (Torus.pair (Torus.pair (Torus.pair (Geo.reflectTime u) x) (Torus.pair y z)) Plaquette.axis2)))
                  (Bond.identity group))
                  (Closure.predecessorAfterSuccessor t)))))
      rhsEq : Density.periodicSUNPositivePlaquette theory n links
                (Geo.reflectPlaquette (Torus.pair (Torus.pair (Torus.pair t x) (Torus.pair y z)) (Torus.sucᵢ Torus.zeroᵢ)))
            ≡ Bond.multiply group a
                (Bond.multiply group b
                  (Bond.multiply group (Bond.inverse group c)
                    (Bond.multiply group (Bond.inverse group d) (Bond.identity group))))
      rhsEq =
        cong (Bond.multiply group a)
          (cong (Bond.multiply group b)
            (cong₂ (Bond.multiply group)
              (cong (λ v → Bond.inverse group (links (Torus.pair (Torus.pair (Torus.pair v x) (Torus.pair y' z)) Plaquette.axis0)))
                (Closure.predecessorAfterSuccessor (Geo.complement t)))
              (cong (λ v → Bond.multiply group (Bond.inverse group v) (Bond.identity group))
                (trans
                  (cong (λ u → links (Torus.pair (Torus.pair (Torus.pair u x) (Torus.pair (Adjacency.cyclicPredecessor y') z)) Plaquette.axis2))
                    (Closure.predecessorAfterSuccessor (Geo.complement t)))
                  (cong (λ u → links (Torus.pair (Torus.pair (Torus.pair (Geo.complement t) x) (Torus.pair u z)) Plaquette.axis2))
                    (Closure.predecessorAfterSuccessor y))))))
    in
    trans (cong (Trace.matrixWilsonValue traceData) lhsEq)
      (trans (traceCycleInv4 laws a b c d)
        (cong (Trace.matrixWilsonValue traceData) (sym rhsEq)))
  -- Temporal plane 2: (axis0, axis3)
  plaquetteTraceReflected laws {n} links
    (Torus.pair (Torus.pair (Torus.pair t x) (Torus.pair y z)) (Torus.sucᵢ (Torus.sucᵢ Torus.zeroᵢ))) =
    let
      s* = Torus.pair (Torus.pair (Geo.complement t) x) (Torus.pair y z)
      z' = Adjacency.cyclicSuccessor z
      t' = Adjacency.cyclicSuccessor (Geo.complement t)
      a = links (Torus.pair s* Plaquette.axis0)
      b = links (Torus.pair (Torus.pair (Torus.pair t' x) (Torus.pair y z)) Plaquette.axis3)
      c = links (Torus.pair (Torus.pair (Torus.pair (Geo.complement t) x) (Torus.pair y z')) Plaquette.axis0)
      d = links (Torus.pair s* Plaquette.axis3)
      lhsEq : Density.periodicSUNPositivePlaquette theory n (reflectLinks links)
                (Torus.pair (Torus.pair (Torus.pair t x) (Torus.pair y z)) (Torus.sucᵢ (Torus.sucᵢ Torus.zeroᵢ)))
            ≡ Bond.multiply group (Bond.inverse group a)
                (Bond.multiply group d
                  (Bond.multiply group c
                    (Bond.multiply group (Bond.inverse group b) (Bond.identity group))))
      lhsEq =
        cong (Bond.multiply group (Bond.inverse group a))
          (cong₂ (Bond.multiply group)
            (cong (λ v → links (Torus.pair (Torus.pair (Torus.pair v x) (Torus.pair y z)) Plaquette.axis3))
              (Geo.reflectTimeSuccessor t))
            (cong₂ (Bond.multiply group)
              (trans
                (cong (λ v → Bond.inverse group (Bond.inverse group
                  (links (Torus.pair (Torus.pair (Torus.pair (Geo.complement v) x) (Torus.pair y z')) Plaquette.axis0))))
                  (Closure.predecessorAfterSuccessor t))
                (Bond.inverseInverse group c))
              (trans
                (cong (λ v → Bond.multiply group (Bond.inverse group
                  (links (Torus.pair (Torus.pair (Torus.pair (Geo.reflectTime (Adjacency.cyclicPredecessor (Adjacency.cyclicSuccessor t))) x) (Torus.pair y v)) Plaquette.axis3)))
                  (Bond.identity group))
                  (Closure.predecessorAfterSuccessor z))
                (cong (λ u → Bond.multiply group (Bond.inverse group
                  (links (Torus.pair (Torus.pair (Torus.pair (Geo.reflectTime u) x) (Torus.pair y z)) Plaquette.axis3)))
                  (Bond.identity group))
                  (Closure.predecessorAfterSuccessor t)))))
      rhsEq : Density.periodicSUNPositivePlaquette theory n links
                (Geo.reflectPlaquette (Torus.pair (Torus.pair (Torus.pair t x) (Torus.pair y z)) (Torus.sucᵢ (Torus.sucᵢ Torus.zeroᵢ))))
            ≡ Bond.multiply group a
                (Bond.multiply group b
                  (Bond.multiply group (Bond.inverse group c)
                    (Bond.multiply group (Bond.inverse group d) (Bond.identity group))))
      rhsEq =
        cong (Bond.multiply group a)
          (cong (Bond.multiply group b)
            (cong₂ (Bond.multiply group)
              (cong (λ v → Bond.inverse group (links (Torus.pair (Torus.pair (Torus.pair v x) (Torus.pair y z')) Plaquette.axis0)))
                (Closure.predecessorAfterSuccessor (Geo.complement t)))
              (cong (λ v → Bond.multiply group (Bond.inverse group v) (Bond.identity group))
                (trans
                  (cong (λ u → links (Torus.pair (Torus.pair (Torus.pair u x) (Torus.pair y (Adjacency.cyclicPredecessor z'))) Plaquette.axis3))
                    (Closure.predecessorAfterSuccessor (Geo.complement t)))
                  (cong (λ u → links (Torus.pair (Torus.pair (Torus.pair (Geo.complement t) x) (Torus.pair y u)) Plaquette.axis3))
                    (Closure.predecessorAfterSuccessor z))))))
    in
    trans (cong (Trace.matrixWilsonValue traceData) lhsEq)
      (trans (traceCycleInv4 laws a b c d)
        (cong (Trace.matrixWilsonValue traceData) (sym rhsEq)))

  ----------------------------------------------------------------------
  -- 3. Plaquette bond-support localization for plaquettes0 and plaquettesPlus
  ----------------------------------------------------------------------

  SupportedOn0 : (k : Nat) → (Links (Geo.evenTail k) → ℝ) → Set
  SupportedOn0 k F =
    ∀ (left right : Links (Geo.evenTail k)) →
    (∀ b → b Torus.∈ Geo.bonds0 k → left b ≡ right b) →
    F left ≡ F right

  SupportedOnNonNeg : (k : Nat) → (Links (Geo.evenTail k) → ℝ) → Set
  SupportedOnNonNeg k F =
    ∀ (left right : Links (Geo.evenTail k)) →
    (∀ b → Geo.NonNegTimeBond k b → left b ≡ right b) →
    F left ≡ F right

  plaquette0BondsIn0 : ∀ {k} (p : Plaquette.PeriodicPlaquette (Geo.evenTail k)) →
    p Torus.∈ Geo.plaquettes0 k →
    ∀ {b} → b Torus.∈ Path.sourcePlaquettePositiveBondSupport p →
    b Torus.∈ Geo.bonds0 k
  plaquette0BondsIn0 {k} (Torus.pair (Torus.pair (Torus.pair t x) (Torus.pair y z)) pl) p∈0 {b} b∈supp =
    go pl (Geo.cartesianSecond (Geo.sitesFromTimes (Geo.hyperplaneTimes k)) Geo.spatialPlanes p∈0) b∈supp
    where
      s = Torus.pair (Torus.pair t x) (Torus.pair y z)
      t∈hyp = Geo.siteTimeOfInSites (Geo.hyperplaneTimes k)
        (Geo.cartesianFirst (Geo.sitesFromTimes (Geo.hyperplaneTimes k)) Geo.spatialPlanes p∈0)
      mkBond : ∀ s' a → Geo.siteTime s' ≡ t → a Torus.∈ Geo.spatialAxes →
        Torus.pair s' a Torus.∈ Geo.bonds0 k
      mkBond s' a teq a∈sp =
        Torus.cartesianMembership
          (Geo.inSitesFromTimes s' (subst (Torus._∈ Geo.hyperplaneTimes k) (sym teq) t∈hyp))
          a∈sp
      go : ∀ pl' → pl' Torus.∈ Geo.spatialPlanes →
        b Torus.∈ Path.sourcePlaquettePositiveBondSupport (Torus.pair s pl') →
        b Torus.∈ Geo.bonds0 k
      go Torus.zeroᵢ (Torus.there (Torus.there (Torus.there ()))) _
      go (Torus.sucᵢ Torus.zeroᵢ) (Torus.there (Torus.there (Torus.there ()))) _
      go (Torus.sucᵢ (Torus.sucᵢ Torus.zeroᵢ)) (Torus.there (Torus.there (Torus.there ()))) _
      go (Torus.sucᵢ (Torus.sucᵢ (Torus.sucᵢ Torus.zeroᵢ))) _ Torus.here =
        mkBond _ Plaquette.axis1 refl Torus.here
      go (Torus.sucᵢ (Torus.sucᵢ (Torus.sucᵢ Torus.zeroᵢ))) _ (Torus.there Torus.here) =
        mkBond _ Plaquette.axis2 refl (Torus.there Torus.here)
      go (Torus.sucᵢ (Torus.sucᵢ (Torus.sucᵢ Torus.zeroᵢ))) _ (Torus.there (Torus.there Torus.here)) =
        mkBond _ Plaquette.axis1 refl Torus.here
      go (Torus.sucᵢ (Torus.sucᵢ (Torus.sucᵢ Torus.zeroᵢ))) _ (Torus.there (Torus.there (Torus.there Torus.here))) =
        mkBond _ Plaquette.axis2 refl (Torus.there Torus.here)
      go (Torus.sucᵢ (Torus.sucᵢ (Torus.sucᵢ Torus.zeroᵢ))) _ (Torus.there (Torus.there (Torus.there (Torus.there ()))))
      go (Torus.sucᵢ (Torus.sucᵢ (Torus.sucᵢ (Torus.sucᵢ Torus.zeroᵢ)))) _ Torus.here =
        mkBond _ Plaquette.axis1 refl Torus.here
      go (Torus.sucᵢ (Torus.sucᵢ (Torus.sucᵢ (Torus.sucᵢ Torus.zeroᵢ)))) _ (Torus.there Torus.here) =
        mkBond _ Plaquette.axis3 refl (Torus.there (Torus.there Torus.here))
      go (Torus.sucᵢ (Torus.sucᵢ (Torus.sucᵢ (Torus.sucᵢ Torus.zeroᵢ)))) _ (Torus.there (Torus.there Torus.here)) =
        mkBond _ Plaquette.axis1 refl Torus.here
      go (Torus.sucᵢ (Torus.sucᵢ (Torus.sucᵢ (Torus.sucᵢ Torus.zeroᵢ)))) _ (Torus.there (Torus.there (Torus.there Torus.here))) =
        mkBond _ Plaquette.axis3 refl (Torus.there (Torus.there Torus.here))
      go (Torus.sucᵢ (Torus.sucᵢ (Torus.sucᵢ (Torus.sucᵢ Torus.zeroᵢ)))) _ (Torus.there (Torus.there (Torus.there (Torus.there ()))))
      go (Torus.sucᵢ (Torus.sucᵢ (Torus.sucᵢ (Torus.sucᵢ (Torus.sucᵢ Torus.zeroᵢ))))) _ Torus.here =
        mkBond _ Plaquette.axis2 refl (Torus.there Torus.here)
      go (Torus.sucᵢ (Torus.sucᵢ (Torus.sucᵢ (Torus.sucᵢ (Torus.sucᵢ Torus.zeroᵢ))))) _ (Torus.there Torus.here) =
        mkBond _ Plaquette.axis3 refl (Torus.there (Torus.there Torus.here))
      go (Torus.sucᵢ (Torus.sucᵢ (Torus.sucᵢ (Torus.sucᵢ (Torus.sucᵢ Torus.zeroᵢ))))) _ (Torus.there (Torus.there Torus.here)) =
        mkBond _ Plaquette.axis2 refl (Torus.there Torus.here)
      go (Torus.sucᵢ (Torus.sucᵢ (Torus.sucᵢ (Torus.sucᵢ (Torus.sucᵢ Torus.zeroᵢ))))) _ (Torus.there (Torus.there (Torus.there Torus.here))) =
        mkBond _ Plaquette.axis3 refl (Torus.there (Torus.there Torus.here))
      go (Torus.sucᵢ (Torus.sucᵢ (Torus.sucᵢ (Torus.sucᵢ (Torus.sucᵢ Torus.zeroᵢ))))) _ (Torus.there (Torus.there (Torus.there (Torus.there ()))))

  plaquettePlusBondsInNonNeg : ∀ {k} (p : Plaquette.PeriodicPlaquette (Geo.evenTail k)) →
    p Torus.∈ Geo.plaquettesPlus k →
    ∀ {b} → b Torus.∈ Path.sourcePlaquettePositiveBondSupport p →
    Geo.NonNegTimeBond k b
  plaquettePlusBondsInNonNeg {k} (Torus.pair (Torus.pair (Torus.pair t x) (Torus.pair y z)) pl) p∈plus {b} b∈supp =
    caseSplit (Unique.splitAppendMembership {left = Geo.plaquettesPlusTemporal k} {right = Geo.plaquettesPlusSpatial k} p∈plus)
    where
      s = Torus.pair (Torus.pair t x) (Torus.pair y z)
      goTemp : ∀ pl' → pl' Torus.∈ Geo.temporalPlanes →
        suc (Geo.toNat t) ≤ suc k →
        b Torus.∈ Path.sourcePlaquettePositiveBondSupport (Torus.pair s pl') →
        Geo.NonNegTimeBond k b
      goTemp (Torus.sucᵢ (Torus.sucᵢ (Torus.sucᵢ _))) (Torus.there (Torus.there (Torus.there ()))) _ _
      -- Plane 0: (axis0, axis1)
      goTemp Torus.zeroᵢ _ lt Torus.here =
        Geo.nonNegTemporalOfBound s lt
      goTemp Torus.zeroᵢ _ lt (Torus.there Torus.here) =
        Geo.nonNegSpatialOfBound _ Plaquette.axis1 (Geo.succLowerBound t lt) Torus.here
      goTemp Torus.zeroᵢ _ lt (Torus.there (Torus.there Torus.here)) =
        Geo.nonNegTemporalOfBound _
          (subst (λ v → suc (Geo.toNat v) ≤ suc k)
            (sym (Closure.predecessorAfterSuccessor t)) lt)
      goTemp Torus.zeroᵢ _ lt (Torus.there (Torus.there (Torus.there Torus.here))) =
        Geo.nonNegSpatialOfBound _ Plaquette.axis1
          (subst (λ v → Geo.toNat v ≤ suc k)
            (sym (Closure.predecessorAfterSuccessor t))
            (ℕP.≤-trans (ℕP.n≤1+n (Geo.toNat t)) lt))
          Torus.here
      goTemp Torus.zeroᵢ _ _ (Torus.there (Torus.there (Torus.there (Torus.there ()))))
      -- Plane 1: (axis0, axis2)
      goTemp (Torus.sucᵢ Torus.zeroᵢ) _ lt Torus.here =
        Geo.nonNegTemporalOfBound s lt
      goTemp (Torus.sucᵢ Torus.zeroᵢ) _ lt (Torus.there Torus.here) =
        Geo.nonNegSpatialOfBound _ Plaquette.axis2 (Geo.succLowerBound t lt) (Torus.there Torus.here)
      goTemp (Torus.sucᵢ Torus.zeroᵢ) _ lt (Torus.there (Torus.there Torus.here)) =
        Geo.nonNegTemporalOfBound _
          (subst (λ v → suc (Geo.toNat v) ≤ suc k)
            (sym (Closure.predecessorAfterSuccessor t)) lt)
      goTemp (Torus.sucᵢ Torus.zeroᵢ) _ lt (Torus.there (Torus.there (Torus.there Torus.here))) =
        Geo.nonNegSpatialOfBound _ Plaquette.axis2
          (subst (λ v → Geo.toNat v ≤ suc k)
            (sym (Closure.predecessorAfterSuccessor t))
            (ℕP.≤-trans (ℕP.n≤1+n (Geo.toNat t)) lt))
          (Torus.there Torus.here)
      goTemp (Torus.sucᵢ Torus.zeroᵢ) _ _ (Torus.there (Torus.there (Torus.there (Torus.there ()))))
      -- Plane 2: (axis0, axis3)
      goTemp (Torus.sucᵢ (Torus.sucᵢ Torus.zeroᵢ)) _ lt Torus.here =
        Geo.nonNegTemporalOfBound s lt
      goTemp (Torus.sucᵢ (Torus.sucᵢ Torus.zeroᵢ)) _ lt (Torus.there Torus.here) =
        Geo.nonNegSpatialOfBound _ Plaquette.axis3 (Geo.succLowerBound t lt) (Torus.there (Torus.there Torus.here))
      goTemp (Torus.sucᵢ (Torus.sucᵢ Torus.zeroᵢ)) _ lt (Torus.there (Torus.there Torus.here)) =
        Geo.nonNegTemporalOfBound _
          (subst (λ v → suc (Geo.toNat v) ≤ suc k)
            (sym (Closure.predecessorAfterSuccessor t)) lt)
      goTemp (Torus.sucᵢ (Torus.sucᵢ Torus.zeroᵢ)) _ lt (Torus.there (Torus.there (Torus.there Torus.here))) =
        Geo.nonNegSpatialOfBound _ Plaquette.axis3
          (subst (λ v → Geo.toNat v ≤ suc k)
            (sym (Closure.predecessorAfterSuccessor t))
            (ℕP.≤-trans (ℕP.n≤1+n (Geo.toNat t)) lt))
          (Torus.there (Torus.there Torus.here))
      goTemp (Torus.sucᵢ (Torus.sucᵢ Torus.zeroᵢ)) _ _ (Torus.there (Torus.there (Torus.there (Torus.there ()))))

      goSp : ∀ pl' → pl' Torus.∈ Geo.spatialPlanes →
        Geo.toNat t ≤ suc k →
        b Torus.∈ Path.sourcePlaquettePositiveBondSupport (Torus.pair s pl') →
        Geo.NonNegTimeBond k b
      goSp Torus.zeroᵢ (Torus.there (Torus.there (Torus.there ()))) _ _
      goSp (Torus.sucᵢ Torus.zeroᵢ) (Torus.there (Torus.there (Torus.there ()))) _ _
      goSp (Torus.sucᵢ (Torus.sucᵢ Torus.zeroᵢ)) (Torus.there (Torus.there (Torus.there ()))) _ _
      goSp (Torus.sucᵢ (Torus.sucᵢ (Torus.sucᵢ Torus.zeroᵢ))) _ le Torus.here =
        Geo.nonNegSpatialOfBound _ Plaquette.axis1 le Torus.here
      goSp (Torus.sucᵢ (Torus.sucᵢ (Torus.sucᵢ Torus.zeroᵢ))) _ le (Torus.there Torus.here) =
        Geo.nonNegSpatialOfBound _ Plaquette.axis2 le (Torus.there Torus.here)
      goSp (Torus.sucᵢ (Torus.sucᵢ (Torus.sucᵢ Torus.zeroᵢ))) _ le (Torus.there (Torus.there Torus.here)) =
        Geo.nonNegSpatialOfBound _ Plaquette.axis1 le Torus.here
      goSp (Torus.sucᵢ (Torus.sucᵢ (Torus.sucᵢ Torus.zeroᵢ))) _ le (Torus.there (Torus.there (Torus.there Torus.here))) =
        Geo.nonNegSpatialOfBound _ Plaquette.axis2 le (Torus.there Torus.here)
      goSp (Torus.sucᵢ (Torus.sucᵢ (Torus.sucᵢ Torus.zeroᵢ))) _ _ (Torus.there (Torus.there (Torus.there (Torus.there ()))))
      goSp (Torus.sucᵢ (Torus.sucᵢ (Torus.sucᵢ (Torus.sucᵢ Torus.zeroᵢ)))) _ le Torus.here =
        Geo.nonNegSpatialOfBound _ Plaquette.axis1 le Torus.here
      goSp (Torus.sucᵢ (Torus.sucᵢ (Torus.sucᵢ (Torus.sucᵢ Torus.zeroᵢ)))) _ le (Torus.there Torus.here) =
        Geo.nonNegSpatialOfBound _ Plaquette.axis3 le (Torus.there (Torus.there Torus.here))
      goSp (Torus.sucᵢ (Torus.sucᵢ (Torus.sucᵢ (Torus.sucᵢ Torus.zeroᵢ)))) _ le (Torus.there (Torus.there Torus.here)) =
        Geo.nonNegSpatialOfBound _ Plaquette.axis1 le Torus.here
      goSp (Torus.sucᵢ (Torus.sucᵢ (Torus.sucᵢ (Torus.sucᵢ Torus.zeroᵢ)))) _ le (Torus.there (Torus.there (Torus.there Torus.here))) =
        Geo.nonNegSpatialOfBound _ Plaquette.axis3 le (Torus.there (Torus.there Torus.here))
      goSp (Torus.sucᵢ (Torus.sucᵢ (Torus.sucᵢ (Torus.sucᵢ Torus.zeroᵢ)))) _ _ (Torus.there (Torus.there (Torus.there (Torus.there ()))))
      goSp (Torus.sucᵢ (Torus.sucᵢ (Torus.sucᵢ (Torus.sucᵢ (Torus.sucᵢ Torus.zeroᵢ))))) _ le Torus.here =
        Geo.nonNegSpatialOfBound _ Plaquette.axis2 le (Torus.there Torus.here)
      goSp (Torus.sucᵢ (Torus.sucᵢ (Torus.sucᵢ (Torus.sucᵢ (Torus.sucᵢ Torus.zeroᵢ))))) _ le (Torus.there Torus.here) =
        Geo.nonNegSpatialOfBound _ Plaquette.axis3 le (Torus.there (Torus.there Torus.here))
      goSp (Torus.sucᵢ (Torus.sucᵢ (Torus.sucᵢ (Torus.sucᵢ (Torus.sucᵢ Torus.zeroᵢ))))) _ le (Torus.there (Torus.there Torus.here)) =
        Geo.nonNegSpatialOfBound _ Plaquette.axis2 le (Torus.there Torus.here)
      goSp (Torus.sucᵢ (Torus.sucᵢ (Torus.sucᵢ (Torus.sucᵢ (Torus.sucᵢ Torus.zeroᵢ))))) _ le (Torus.there (Torus.there (Torus.there Torus.here))) =
        Geo.nonNegSpatialOfBound _ Plaquette.axis3 le (Torus.there (Torus.there Torus.here))
      goSp (Torus.sucᵢ (Torus.sucᵢ (Torus.sucᵢ (Torus.sucᵢ (Torus.sucᵢ Torus.zeroᵢ))))) _ _ (Torus.there (Torus.there (Torus.there (Torus.there ()))))

      caseSplit :
        (Torus.pair s pl Torus.∈ Geo.plaquettesPlusTemporal k)
        ⊎ (Torus.pair s pl Torus.∈ Geo.plaquettesPlusSpatial k) →
        Geo.NonNegTimeBond k b
      caseSplit (inj₁ inT) =
        goTemp pl
          (Geo.cartesianSecond (Geo.sitesFromTimes (Geo.lowerTimes k)) Geo.temporalPlanes inT)
          (Geo.boundOfInLowerTimes {k}
            (Geo.siteTimeOfInSites (Geo.lowerTimes k)
              (Geo.cartesianFirst (Geo.sitesFromTimes (Geo.lowerTimes k)) Geo.temporalPlanes inT)))
          b∈supp
      caseSplit (inj₂ inS) =
        goSp pl
          (Geo.cartesianSecond (Geo.sitesFromTimes (Geo.strictlyPositiveTimes k)) Geo.spatialPlanes inS)
          (ℕP.≤-trans
            (ℕP.n≤1+n (Geo.toNat t))
            (Torus.second (Geo.inStrictlyPositiveBounds {k}
              (Geo.siteTimeOfInSites (Geo.strictlyPositiveTimes k)
                (Geo.cartesianFirst (Geo.sitesFromTimes (Geo.strictlyPositiveTimes k)) Geo.spatialPlanes inS)))))
          b∈supp

  ----------------------------------------------------------------------
  -- 4. Exact Boltzmann weight factorization on L = 2*(k+1)
  ----------------------------------------------------------------------

  plaquetteDeficit : ∀ {n} → Links n → Plaquette.PeriodicPlaquette n → ℝ
  plaquetteDeficit {n} links p =
    1ℝ -ℝ Trace.matrixWilsonValue traceData
      (Density.periodicSUNPositivePlaquette theory n links p)

  deficit0 : (k : Nat) → Links (Geo.evenTail k) → ℝ
  deficit0 k links = Variable.realSumMap (Geo.plaquettes0 k) (plaquetteDeficit links)

  deficitPlus : (k : Nat) → Links (Geo.evenTail k) → ℝ
  deficitPlus k links = Variable.realSumMap (Geo.plaquettesPlus k) (plaquetteDeficit links)

  deficitMinus : (k : Nat) → Links (Geo.evenTail k) → ℝ
  deficitMinus k links = Variable.realSumMap (Geo.plaquettesMinus k) (plaquetteDeficit links)

  deficit0SupportedOn0 : ∀ k → SupportedOn0 k (deficit0 k)
  deficit0SupportedOn0 k left right same0 =
    realSumCong (Geo.plaquettes0 k) (plaquetteDeficit left) (plaquetteDeficit right)
      (λ p p∈0 →
        cong (λ v → 1ℝ -ℝ v)
          (cong (Trace.matrixWilsonValue traceData)
            (Path.originalWilsonPlaquetteHolonomyExtensional
              (Density.periodicSUNRealization theory (Geo.evenTail k) left (λ _ → SUN.sunIdentity theory))
              (Density.periodicSUNRealization theory (Geo.evenTail k) right (λ _ → SUN.sunIdentity theory))
              p (λ b b∈p → same0 b (plaquette0BondsIn0 {k} p p∈0 b∈p)))))

  deficitPlusSupportedOnNonNeg : ∀ k → SupportedOnNonNeg k (deficitPlus k)
  deficitPlusSupportedOnNonNeg k left right sameNN =
    realSumCong (Geo.plaquettesPlus k) (plaquetteDeficit left) (plaquetteDeficit right)
      (λ p p∈P →
        cong (λ v → 1ℝ -ℝ v)
          (cong (Trace.matrixWilsonValue traceData)
            (Path.originalWilsonPlaquetteHolonomyExtensional
              (Density.periodicSUNRealization theory (Geo.evenTail k) left (λ _ → SUN.sunIdentity theory))
              (Density.periodicSUNRealization theory (Geo.evenTail k) right (λ _ → SUN.sunIdentity theory))
              p (λ b b∈p → sameNN b (plaquettePlusBondsInNonNeg {k} p p∈P b∈p)))))

  deficitMinusIsReflectedPlus :
    (laws : SiteReflectionOneLinkLaws) →
    ∀ k (links : Links (Geo.evenTail k)) →
    deficitMinus k links ≡ deficitPlus k (reflectLinks links)
  deficitMinusIsReflectedPlus laws k links =
    trans
      (realSumMap Geo.reflectPlaquette (Geo.plaquettesPlus k) (plaquetteDeficit links))
      (realSumCong (Geo.plaquettesPlus k)
        (λ p → plaquetteDeficit links (Geo.reflectPlaquette p))
        (plaquetteDeficit (reflectLinks links))
        (λ p _ → cong (λ v → 1ℝ -ℝ v) (sym (plaquetteTraceReflected laws links p))))

  sixDeficitAsCartesian : ∀ (n : Nat) (links : Links n) →
    Variable.periodicSUNSixDeficit theory traceData n links
    ≡ Variable.realSumMap
        (Torus.cartesian (Torus.elements (Torus.periodicTorus4Finite (suc n)))
          (Torus.allCyclicIndices Plaquette.six))
        (plaquetteDeficit links)
  sixDeficitAsCartesian n links =
    realSumCartesian (Torus.elements (Torus.periodicTorus4Finite (suc n)))
      (Torus.allCyclicIndices Plaquette.six) (plaquetteDeficit links)

  sixDeficitSplits :
    (laws : SiteReflectionOneLinkLaws) →
    ∀ k (links : Links (Geo.evenTail k)) →
    Variable.periodicSUNSixDeficit theory traceData (Geo.evenTail k) links
    ≡ deficit0 k links +ℝ (deficitPlus k links +ℝ deficitPlus k (reflectLinks links))
  sixDeficitSplits laws k links =
    let
      L = suc k * 2
      canonicalPlaquettes =
        Torus.cartesian (Torus.elements (Torus.periodicTorus4Finite L))
          (Torus.allCyclicIndices Plaquette.six)
      canonicalDF : Unique.DuplicateFree canonicalPlaquettes
      canonicalDF =
        Unique.cartesianDuplicateFree
          (Codec.originalSiteDistinct L)
          (Unique.allCyclicIndicesDuplicateFree Plaquette.six)
      canonicalComplete : ∀ (p : Plaquette.PeriodicPlaquette (Geo.evenTail k)) →
        p Torus.∈ canonicalPlaquettes
      canonicalComplete (Torus.pair s pl) =
        Torus.cartesianMembership
          (Torus.complete (Torus.periodicTorus4Finite L) s)
          (Torus.allCyclicIndicesComplete pl)
    in
    trans
      (sixDeficitAsCartesian (Geo.evenTail k) links)
      (trans
        (realSumPermutation canonicalPlaquettes (Geo.plaquettesAllSplit k)
          canonicalDF (Geo.plaquettesAllSplitDuplicateFree k)
          (λ {p} _ → Geo.plaquettesAllSplitComplete k p)
          (λ {p} _ → canonicalComplete p)
          (plaquetteDeficit links))
        (trans
          (realSumAppend (Geo.plaquettes0 k)
            (Torus._++_ (Geo.plaquettesPlus k) (Geo.plaquettesMinus k))
            (plaquetteDeficit links))
          (cong (deficit0 k links +ℝ_)
            (trans
              (realSumAppend (Geo.plaquettesPlus k) (Geo.plaquettesMinus k)
                (plaquetteDeficit links))
              (cong (deficitPlus k links +ℝ_)
                (deficitMinusIsReflectedPlus laws k links))))))

  weight0 : (k : Nat) → Links (Geo.evenTail k) → ℝ
  weight0 k links =
    Exp.expReal exponential (-ℝ (beta (Geo.evenTail k) *ℝ deficit0 k links))

  weightPlus : (k : Nat) → Links (Geo.evenTail k) → ℝ
  weightPlus k links =
    Exp.expReal exponential (-ℝ (beta (Geo.evenTail k) *ℝ deficitPlus k links))

  weight0Nonnegative : ∀ k links → 0ℝ ≤ℝ weight0 k links
  weight0Nonnegative k links =
    strictToNonnegative (Exp.expPositive exponential _)

  weight0SupportedOn0 : ∀ k → SupportedOn0 k (weight0 k)
  weight0SupportedOn0 k left right same0 =
    cong (λ v → Exp.expReal exponential (-ℝ (beta (Geo.evenTail k) *ℝ v)))
      (deficit0SupportedOn0 k left right same0)

  weightPlusSupportedOnNonNeg : ∀ k → SupportedOnNonNeg k (weightPlus k)
  weightPlusSupportedOnNonNeg k left right sameNN =
    cong (λ v → Exp.expReal exponential (-ℝ (beta (Geo.evenTail k) *ℝ v)))
      (deficitPlusSupportedOnNonNeg k left right sameNN)

  gibbsDensityFactorizes :
    (laws : SiteReflectionOneLinkLaws) →
    ∀ k (links : Links (Geo.evenTail k)) →
    Variable.periodicSUNGibbsDensity theory traceData
      (E1.coreExponential theory traceData exponential beta oneLink bilateral
        {sequenceLimit = sequenceLimit} limitLaws quotient division)
      (Geo.evenTail k) (beta (Geo.evenTail k)) links
    ≡ weight0 k links *ℝ (weightPlus k links *ℝ weightPlus k (reflectLinks links))
  gibbsDensityFactorizes laws k links =
    let
      b = beta (Geo.evenTail k)
      d0 = deficit0 k links
      dp = deficitPlus k links
      dm = deficitPlus k (reflectLinks links)
      actEq : -ℝ (b *ℝ Variable.periodicSUNSixDeficit theory traceData (Geo.evenTail k) links)
            ≡ (-ℝ (b *ℝ d0)) +ℝ ((-ℝ (b *ℝ dp)) +ℝ (-ℝ (b *ℝ dm)))
      actEq =
        trans
          (cong (λ v → -ℝ (b *ℝ v)) (sixDeficitSplits laws k links))
          (trans
            (cong -ℝ_
              (trans (*-distribˡ-+ b d0 (dp +ℝ dm))
                (cong ((b *ℝ d0) +ℝ_) (*-distribˡ-+ b dp dm))))
            (trans (negℝ-add (b *ℝ d0) ((b *ℝ dp) +ℝ (b *ℝ dm)))
              (cong ((-ℝ (b *ℝ d0)) +ℝ_) (negℝ-add (b *ℝ dp) (b *ℝ dm)))))
    in
    trans (cong (Exp.expReal exponential) actEq)
      (trans (expAdd laws (-ℝ (b *ℝ d0)) ((-ℝ (b *ℝ dp)) +ℝ (-ℝ (b *ℝ dm))))
        (cong (weight0 k links *ℝ_)
          (expAdd laws (-ℝ (b *ℝ dp)) (-ℝ (b *ℝ dm)))))

  ----------------------------------------------------------------------
  -- 5. Product-Haar reordering to (v0, vPlus, vMinus) & selective inversion
  ----------------------------------------------------------------------

  -- Abstract-length generic 3-way split combiner & lookup (zero symbolic unrolling!).
  combineSplit3Gen : ∀ {A : Set} (xs0 xsP : List A) (g : A → A) →
    Vec.Vec Link (Codec.listLength xs0) →
    Vec.Vec Link (Codec.listLength xsP) →
    Vec.Vec Link (Codec.listLength xsP) →
    Vec.Vec Link (Codec.listLength (Torus._++_ xs0 (Torus._++_ xsP (Torus.map g xsP))))
  combineSplit3Gen xs0 xsP g v0 vP vM =
    subst (Vec.Vec Link)
      (sym (Codec.listLengthAppend xs0 (Torus._++_ xsP (Torus.map g xsP))))
      (v0 Vec.++
        subst (Vec.Vec Link)
          (sym (Codec.listLengthAppend xsP (Torus.map g xsP)))
          (vP Vec.++
            subst (Vec.Vec Link)
              (sym (Codec.listLengthMap g xsP))
              vM))

  decodeSplit3Gen : ∀ {A : Set} (xs0 xsP : List A) (g : A → A)
      (completeSplit : ∀ a → a Torus.∈ Torus._++_ xs0 (Torus._++_ xsP (Torus.map g xsP))) →
    Vec.Vec Link (Codec.listLength xs0) →
    Vec.Vec Link (Codec.listLength xsP) →
    Vec.Vec Link (Codec.listLength xsP) →
    A → Link
  decodeSplit3Gen xs0 xsP g completeSplit v0 vP vM =
    Codec.decodeField
      (record { elements = Torus._++_ xs0 (Torus._++_ xsP (Torus.map g xsP))
              ; complete = completeSplit })
      (combineSplit3Gen xs0 xsP g v0 vP vM)

  decodeSplit3GenOn0 : ∀ {A : Set} (xs0 xsP : List A) (g : A → A)
      (completeSplit : ∀ a → a Torus.∈ Torus._++_ xs0 (Torus._++_ xsP (Torus.map g xsP)))
      (distinctSplit : Unique.DuplicateFree (Torus._++_ xs0 (Torus._++_ xsP (Torus.map g xsP))))
      v0 vP vM {a} (m0 : a Torus.∈ xs0) →
    decodeSplit3Gen xs0 xsP g completeSplit v0 vP vM a ≡ Codec.memberValue m0 v0
  decodeSplit3GenOn0 xs0 xsP g completeSplit distinctSplit v0 vP vM {a} m0 =
    trans
      (cong (λ m → Codec.memberValue m (combineSplit3Gen xs0 xsP g v0 vP vM))
        (Codec.membershipUnique distinctSplit
          (completeSplit a)
          (Torus.appendMembershipLeft {ys = Torus._++_ xsP (Torus.map g xsP)} m0)))
      (memberValueAppendLeft m0 v0 _)

  decodeSplit3GenOnPlus : ∀ {A : Set} (xs0 xsP : List A) (g : A → A)
      (completeSplit : ∀ a → a Torus.∈ Torus._++_ xs0 (Torus._++_ xsP (Torus.map g xsP)))
      (distinctSplit : Unique.DuplicateFree (Torus._++_ xs0 (Torus._++_ xsP (Torus.map g xsP))))
      v0 vP vM {a} (mP : a Torus.∈ xsP) →
    decodeSplit3Gen xs0 xsP g completeSplit v0 vP vM a ≡ Codec.memberValue mP vP
  decodeSplit3GenOnPlus xs0 xsP g completeSplit distinctSplit v0 vP vM {a} mP =
    trans
      (cong (λ m → Codec.memberValue m (combineSplit3Gen xs0 xsP g v0 vP vM))
        (Codec.membershipUnique distinctSplit
          (completeSplit a)
          (Torus.appendMembershipRight {xs = xs0}
            (Torus.appendMembershipLeft {ys = Torus.map g xsP} mP))))
      (trans
        (memberValueAppendRight {xs = xs0}
          (Torus.appendMembershipLeft {ys = Torus.map g xsP} mP) v0 _)
        (memberValueAppendLeft mP vP _))

  decodeSplit3GenOnMinus : ∀ {A : Set} (xs0 xsP : List A) (g : A → A)
      (completeSplit : ∀ a → a Torus.∈ Torus._++_ xs0 (Torus._++_ xsP (Torus.map g xsP)))
      (distinctSplit : Unique.DuplicateFree (Torus._++_ xs0 (Torus._++_ xsP (Torus.map g xsP))))
      v0 vP vM {a} (mP : a Torus.∈ xsP) →
    decodeSplit3Gen xs0 xsP g completeSplit v0 vP vM (g a) ≡ Codec.memberValue mP vM
  decodeSplit3GenOnMinus xs0 xsP g completeSplit distinctSplit v0 vP vM {a} mP =
    trans
      (cong (λ m → Codec.memberValue m (combineSplit3Gen xs0 xsP g v0 vP vM))
        (Codec.membershipUnique distinctSplit
          (completeSplit (g a))
          (Torus.appendMembershipRight {xs = xs0}
            (Torus.appendMembershipRight {xs = xsP}
              (Torus.mapMembership g mP)))))
      (trans
        (memberValueAppendRight {xs = xs0}
          (Torus.appendMembershipRight {xs = xsP}
            (Torus.mapMembership g mP)) v0 _)
        (trans
          (memberValueAppendRight {xs = xsP}
            (Torus.mapMembership g mP) vP _)
          (memberValueMap g mP vM)))

  decodeSplit3 : (k : Nat) →
    Vec.Vec Link (Codec.listLength (Geo.bonds0 k)) →
    Vec.Vec Link (Codec.listLength (Geo.bondsPlus k)) →
    Vec.Vec Link (Codec.listLength (Geo.bondsPlus k)) →
    Links (Geo.evenTail k)
  decodeSplit3 k =
    decodeSplit3Gen (Geo.bonds0 k) (Geo.bondsPlus k) Geo.reflectBond (Geo.bondsAllSplitComplete k)

  PointwiseExtensional : ∀ {n} → (Links n → ℝ) → Set
  PointwiseExtensional {n} obs =
    ∀ (left right : Links n) → (∀ b → left b ≡ right b) → obs left ≡ obs right

  productIntegralReindexSplit3 :
    ∀ {A : Set}
      (finiteCanon : Torus.FiniteEnumeration A)
      (distinctCanon : Unique.DuplicateFree (Torus.elements finiteCanon))
      (xs0 xsP : List A) (g : A → A)
      (completeSplit : ∀ a → a Torus.∈ Torus._++_ xs0 (Torus._++_ xsP (Torus.map g xsP)))
      (distinctSplit : Unique.DuplicateFree (Torus._++_ xs0 (Torus._++_ xsP (Torus.map g xsP))))
      (eqLen : Codec.listLength (Torus._++_ xs0 (Torus._++_ xsP (Torus.map g xsP)))
               ≡ Codec.listLength (Torus.elements finiteCanon))
      (obs : (A → Link) → ℝ)
      (obsExt : ∀ l r → (∀ a → l a ≡ r a) → obs l ≡ obs r) →
    Haar.productIntegral oneLink (λ v → obs (Codec.decodeField finiteCanon v))
    ≡
    Haar.productIntegral oneLink (λ v0 →
      Haar.productIntegral oneLink (λ vP →
        Haar.productIntegral oneLink (λ vM →
          obs (decodeSplit3Gen xs0 xsP g completeSplit v0 vP vM))))
  productIntegralReindexSplit3 {A} finiteCanon distinctCanon xs0 xsP g
      completeSplit distinctSplit eqLen obs obsExt =
    let
      xsAll = Torus._++_ xs0 (Torus._++_ xsP (Torus.map g xsP))
      finSplit : Torus.FiniteEnumeration A
      finSplit = record { elements = xsAll ; complete = completeSplit }
      C = Codec.listLength (Torus.elements finiteCanon)
      eqApp0 = Codec.listLengthAppend xs0 (Torus._++_ xsP (Torus.map g xsP))
      eqAppPM = Codec.listLengthAppend xsP (Torus.map g xsP)
      eqMapM = Codec.listLengthMap g xsP
      canonLabels : Vec.Vec A C
      canonLabels = Codec.encodeField finiteCanon (λ a → a)
      splitLabels : Vec.Vec A C
      splitLabels = subst (Vec.Vec A) eqLen (Codec.encodeField finSplit (λ a → a))
      canonListEq : labelsOf canonLabels ≡ Torus.elements finiteCanon
      canonListEq = labelsOfListValues (Torus.elements finiteCanon)
      splitListEq : labelsOf splitLabels ≡ xsAll
      splitListEq = trans (labelsOfCast eqLen (Codec.encodeField finSplit (λ a → a)))
        (labelsOfListValues xsAll)
      splitDF : Unique.DuplicateFree (labelsOf splitLabels)
      splitDF = subst Unique.DuplicateFree (sym splitListEq) distinctSplit
      splitInCanon : ∀ {a} → a Torus.∈ labelsOf splitLabels → a Torus.∈ labelsOf canonLabels
      splitInCanon {a} _ = subst (a Torus.∈_) (sym canonListEq) (Torus.complete finiteCanon a)
      cert = certifiedReorder splitLabels canonLabels splitDF splitInCanon
      prog = reorderProgram cert
      sortedObs : Vec.Vec Link C → ℝ
      sortedObs w = obs (Codec.decodeField finSplit (subst (Vec.Vec Link) (sym eqLen) w))
      progActs : ∀ (v : Vec.Vec Link C) →
        Haar.permuteLinks prog v
        ≡ subst (Vec.Vec Link) eqLen (Codec.encodeField finSplit (Codec.decodeField finiteCanon v))
      progActs v =
        let
          recon : Vec.map (Codec.decodeField finiteCanon v) canonLabels ≡ v
          recon = trans
            (mapListValues (Torus.elements finiteCanon) (Codec.decodeField finiteCanon v) (λ a → a))
            (Codec.encodeDecodeExactly finiteCanon distinctCanon v)
          reconSplit : Vec.map (Codec.decodeField finiteCanon v) splitLabels
                     ≡ subst (Vec.Vec Link) eqLen
                         (Codec.encodeField finSplit (Codec.decodeField finiteCanon v))
          reconSplit = trans
            (mapCast eqLen (Codec.decodeField finiteCanon v) (Codec.encodeField finSplit (λ a → a)))
            (cong (subst (Vec.Vec Link) eqLen)
              (mapListValues xsAll (Codec.decodeField finiteCanon v) (λ a → a)))
        in
        trans (cong (Haar.permuteLinks prog) (sym recon))
          (trans (sym (permuteLinksMap (Codec.decodeField finiteCanon v) prog canonLabels))
            (trans (cong (Vec.map (Codec.decodeField finiteCanon v)) (reorderExact cert))
              reconSplit))
      step1 : Haar.productIntegral oneLink (λ v → obs (Codec.decodeField finiteCanon v))
            ≡ Haar.productIntegral oneLink sortedObs
      step1 =
        trans
          (productIntegralCong oneLink
            (λ v → obs (Codec.decodeField finiteCanon v))
            (λ v → sortedObs (Haar.permuteLinks prog v))
            (λ v →
              let
                vEq : subst (Vec.Vec Link) (sym eqLen) (Haar.permuteLinks prog v)
                    ≡ Codec.encodeField finSplit (Codec.decodeField finiteCanon v)
                vEq = trans (cong (subst (Vec.Vec Link) (sym eqLen)) (progActs v))
                        (substCancelL eqLen (Codec.encodeField finSplit (Codec.decodeField finiteCanon v)))
              in
              trans
                (obsExt (Codec.decodeField finiteCanon v)
                  (Codec.decodeField finSplit
                    (Codec.encodeField finSplit (Codec.decodeField finiteCanon v)))
                  (λ a → sym (Codec.decodeEncodeAt finSplit (Codec.decodeField finiteCanon v) a)))
                (cong (λ u → obs (Codec.decodeField finSplit u)) (sym vEq))))
          (Haar.productHaarPermutationInvariant oneLink prog sortedObs)
      step2 : Haar.productIntegral oneLink sortedObs
            ≡ Haar.productIntegral oneLink (λ w → obs (Codec.decodeField finSplit w))
      step2 = productIntegralCast (sym eqLen) oneLink (λ w → obs (Codec.decodeField finSplit w))
      step3 : Haar.productIntegral oneLink (λ w → obs (Codec.decodeField finSplit w))
            ≡ Haar.productIntegral oneLink (λ v0 →
                Haar.productIntegral oneLink (λ vP →
                  Haar.productIntegral oneLink (λ vM →
                    obs (Codec.decodeField finSplit (combineSplit3Gen xs0 xsP g v0 vP vM)))))
      step3 =
        trans
          (sym (productIntegralCast (sym eqApp0) oneLink (λ w → obs (Codec.decodeField finSplit w))))
          (trans
            (productIntegralAppend (Codec.listLength xs0)
              (Codec.listLength (Torus._++_ xsP (Torus.map g xsP))) oneLink
              (λ u → obs (Codec.decodeField finSplit (subst (Vec.Vec Link) (sym eqApp0) u))))
            (productIntegralCong oneLink _ _ (λ v0 →
              trans
                (sym (productIntegralCast (sym eqAppPM) oneLink
                  (λ uPM → obs (Codec.decodeField finSplit
                    (subst (Vec.Vec Link) (sym eqApp0) (v0 Vec.++ uPM))))))
                (trans
                  (productIntegralAppend (Codec.listLength xsP)
                    (Codec.listLength (Torus.map g xsP)) oneLink
                    (λ uPM → obs (Codec.decodeField finSplit
                      (subst (Vec.Vec Link) (sym eqApp0)
                        (v0 Vec.++ subst (Vec.Vec Link) (sym eqAppPM) uPM)))))
                  (productIntegralCong oneLink _ _ (λ vP →
                    sym (productIntegralCast (sym eqMapM) oneLink
                      (λ uM → obs (Codec.decodeField finSplit
                        (subst (Vec.Vec Link) (sym eqApp0)
                          (v0 Vec.++ subst (Vec.Vec Link) (sym eqAppPM) (vP Vec.++ uM))))))))))))
    in
    trans step1 (trans step2 step3)

  -- Exact lookup identities on decodeSplit3 (delegated to abstract-list helpers):
  decodeSplit3On0 : ∀ {k} v0 vP vM {b} (m0 : b Torus.∈ Geo.bonds0 k) →
    decodeSplit3 k v0 vP vM b ≡ Codec.memberValue m0 v0
  decodeSplit3On0 {k} =
    decodeSplit3GenOn0 (Geo.bonds0 k) (Geo.bondsPlus k) Geo.reflectBond
      (Geo.bondsAllSplitComplete k) (Geo.bondsAllSplitDuplicateFree k)

  decodeSplit3OnPlus : ∀ {k} v0 vP vM {b} (mP : b Torus.∈ Geo.bondsPlus k) →
    decodeSplit3 k v0 vP vM b ≡ Codec.memberValue mP vP
  decodeSplit3OnPlus {k} =
    decodeSplit3GenOnPlus (Geo.bonds0 k) (Geo.bondsPlus k) Geo.reflectBond
      (Geo.bondsAllSplitComplete k) (Geo.bondsAllSplitDuplicateFree k)

  decodeSplit3OnMinus : ∀ {k} v0 vP vM {b} (mP : b Torus.∈ Geo.bondsPlus k) →
    decodeSplit3 k v0 vP vM (Geo.reflectBond b) ≡ Codec.memberValue mP vM
  decodeSplit3OnMinus {k} =
    decodeSplit3GenOnMinus (Geo.bonds0 k) (Geo.bondsPlus k) Geo.reflectBond
      (Geo.bondsAllSplitComplete k) (Geo.bondsAllSplitDuplicateFree k)

  -- Selective coordinatewise Haar inversion on temporal slots of bondsPlus:
  isTemporalBond : ∀ {L} → Torus.PositiveBond L → Bool
  isTemporalBond (Torus.pair _ Torus.zeroᵢ) = true
  isTemporalBond (Torus.pair _ (Torus.sucᵢ _)) = false

  invertIf : Bool → Link → Link
  invertIf true u = SUN.sunInverse theory u
  invertIf false u = u

  invertByMask : ∀ {n} → Vec.Vec Bool n → Vec.Vec Link n → Vec.Vec Link n
  invertByMask Vec.[] Vec.[] = Vec.[]
  invertByMask (flag Vec.∷ flags) (u Vec.∷ us) =
    invertIf flag u Vec.∷ invertByMask flags us

  plusTemporalMask : (k : Nat) → Vec.Vec Bool (Codec.listLength (Geo.bondsPlus k))
  plusTemporalMask k = Codec.listValues (Geo.bondsPlus k) isTemporalBond

  productIntegralMaskInverse :
    (laws : SiteReflectionOneLinkLaws) →
    ∀ {n} (mask : Vec.Vec Bool n) (f : Vec.Vec Link n → ℝ) →
    Haar.productIntegral oneLink (λ v → f (invertByMask mask v))
    ≡ Haar.productIntegral oneLink f
  productIntegralMaskInverse laws Vec.[] f = refl
  productIntegralMaskInverse laws (false Vec.∷ ms) f =
    Haar.integrateCongruent oneLink _ _
      (λ u → productIntegralMaskInverse laws ms (λ t → f (u Vec.∷ t)))
  productIntegralMaskInverse laws (true Vec.∷ ms) f =
    trans
      (Haar.integrateCongruent oneLink _ _
        (λ u → productIntegralMaskInverse laws ms (λ t → f (SUN.sunInverse theory u Vec.∷ t))))
      (oneInverseInvariant laws
        (λ u → Haar.productIntegral oneLink (λ t → f (u Vec.∷ t))))

  memberValueInvertMask : ∀ {L} {b : Torus.PositiveBond L} {xs : List (Torus.PositiveBond L)}
      (m : b Torus.∈ xs) (v : Vec.Vec Link (Codec.listLength xs)) →
    Codec.memberValue m (invertByMask (Codec.listValues xs isTemporalBond) v)
    ≡ invertIf (isTemporalBond b) (Codec.memberValue m v)
  memberValueInvertMask Torus.here (u Vec.∷ us) = refl
  memberValueInvertMask (Torus.there m) (u Vec.∷ us) = memberValueInvertMask m us

  -- Crucial Osterwalder--Seiler separation identities on decodeSplit3:
  -- 1. On bonds0, decodeSplit3 depends only on v0.
  decodeSplit3AgreesOn0 : ∀ {k} v0 vP1 vM1 vP2 vM2 {b} →
    b Torus.∈ Geo.bonds0 k →
    decodeSplit3 k v0 vP1 vM1 b ≡ decodeSplit3 k v0 vP2 vM2 b
  decodeSplit3AgreesOn0 v0 vP1 vM1 vP2 vM2 m0 =
    trans (decodeSplit3On0 v0 vP1 vM1 m0) (sym (decodeSplit3On0 v0 vP2 vM2 m0))

  -- 2. On NonNegTimeBond (bonds0 ++ bondsPlus), decodeSplit3 depends only on (v0, vP).
  decodeSplit3AgreesOnNonNeg : ∀ {k} v0 vP vM1 vM2 {b} →
    Geo.NonNegTimeBond k b →
    decodeSplit3 k v0 vP vM1 b ≡ decodeSplit3 k v0 vP vM2 b
  decodeSplit3AgreesOnNonNeg {k} v0 vP vM1 vM2 {b} b∈nn
    with Unique.splitAppendMembership {left = Geo.bonds0 k} {right = Geo.bondsPlus k} b∈nn
  ... | inj₁ m0 = decodeSplit3AgreesOn0 v0 vP vM1 vP vM2 m0
  ... | inj₂ mP =
    trans (decodeSplit3OnPlus v0 vP vM1 mP) (sym (decodeSplit3OnPlus v0 vP vM2 mP))

  -- 3. After applying selective temporal inversion to vM, reflectLinks on NonNegTimeBond
  --    equals decodeSplit3 k v0 vM vM (depends ONLY on v0 and vM)!
  reflectDecodeSplit3OnNonNeg : ∀ {k} v0 vP vM {b} →
    Geo.NonNegTimeBond k b →
    reflectLinks (decodeSplit3 k v0 vP (invertByMask (plusTemporalMask k) vM)) b
    ≡ decodeSplit3 k v0 vM vM b
  reflectDecodeSplit3OnNonNeg {k} v0 vP vM {b} b∈nn
    with Unique.splitAppendMembership {left = Geo.bonds0 k} {right = Geo.bondsPlus k} b∈nn
  ... | inj₁ m0 = go0 b m0
    where
      vM' = invertByMask (plusTemporalMask k) vM
      go0 : ∀ x (mx : x Torus.∈ Geo.bonds0 k) →
        reflectLinks (decodeSplit3 k v0 vP vM') x ≡ decodeSplit3 k v0 vM vM x
      go0 (Torus.pair s Torus.zeroᵢ) mx =
        ⊥-elim (Geo.axis0NotSpatial (Geo.cartesianSecond (Geo.sitesFromTimes (Geo.hyperplaneTimes k)) Geo.spatialAxes mx))
      go0 (Torus.pair s (Torus.sucᵢ a)) mx =
        trans
          (cong (decodeSplit3 k v0 vP vM') (Geo.reflectBondFixes0 {k} mx))
          (decodeSplit3AgreesOn0 v0 vP vM' vM vM mx)
  ... | inj₂ mP = goP b mP
    where
      vM' = invertByMask (plusTemporalMask k) vM
      goP : ∀ x (mx : x Torus.∈ Geo.bondsPlus k) →
        reflectLinks (decodeSplit3 k v0 vP vM') x ≡ decodeSplit3 k v0 vM vM x
      goP (Torus.pair s Torus.zeroᵢ) mx =
        trans
          (cong (SUN.sunInverse theory) (decodeSplit3OnMinus v0 vP vM' mx))
          (trans
            (cong (SUN.sunInverse theory) (memberValueInvertMask mx vM))
            (trans
              (Bond.inverseInverse group (Codec.memberValue mx vM))
              (sym (decodeSplit3OnPlus v0 vM vM mx))))
      goP (Torus.pair s (Torus.sucᵢ a)) mx =
        trans
          (decodeSplit3OnMinus v0 vP vM' mx)
          (trans
            (memberValueInvertMask mx vM)
            (sym (decodeSplit3OnPlus v0 vM vM mx)))

  ----------------------------------------------------------------------
  -- 6. Unconditional Finite Site-Reflection Positivity on L = 2*(k+1)
  ----------------------------------------------------------------------

  rearrange4 : ∀ (a b c d : ℝ) →
    (a *ℝ b) *ℝ (c *ℝ d) ≡ (d *ℝ a) *ℝ (c *ℝ b)
  rearrange4 a b c d =
    trans
      (cong ((a *ℝ b) *ℝ_) (*-comm c d))
      (trans (*-assoc a b (d *ℝ c))
        (trans (cong (a *ℝ_) (*-comm b (d *ℝ c)))
          (trans (cong (a *ℝ_) (*-assoc d c b))
            (trans (sym (*-assoc a d (c *ℝ b)))
              (cong (_*ℝ (c *ℝ b)) (*-comm a d))))))

  gibbsDensityPointwise : ∀ {n} →
    PointwiseExtensional
      (Variable.periodicSUNGibbsDensity theory traceData
        (E1.coreExponential theory traceData exponential beta oneLink bilateral
          {sequenceLimit = sequenceLimit} limitLaws quotient division)
        n (beta n))
  gibbsDensityPointwise {n} left right same =
    cong (λ v → Exp.expReal exponential (-ℝ (beta n *ℝ v)))
      (realSumCong (Torus.elements (Torus.periodicTorus4Finite (suc n))) _ _ (λ s _ →
        realSumCong (Plaquette.ownedPeriodicPlaquettes s) _ _ (λ p _ →
          cong (λ v → 1ℝ -ℝ v)
            (cong (Trace.matrixWilsonValue traceData)
              (Path.originalWilsonPlaquetteHolonomyExtensional
                (Density.periodicSUNRealization theory n left (λ _ → SUN.sunIdentity theory))
                (Density.periodicSUNRealization theory n right (λ _ → SUN.sunIdentity theory))
                p (λ b _ → same b))))))

  reflectLinksPointwise : ∀ {n} {left right : Links n} →
    (∀ b → left b ≡ right b) →
    ∀ b → reflectLinks left b ≡ reflectLinks right b
  reflectLinksPointwise same (Torus.pair s Torus.zeroᵢ) =
    cong (SUN.sunInverse theory) (same (Torus.pair (Geo.reflectTemporalStartSite s) Torus.zeroᵢ))
  reflectLinksPointwise same (Torus.pair s (Torus.sucᵢ a)) =
    same (Torus.pair (Geo.reflectSite s) (Torus.sucᵢ a))

  -- Abstract-length factorized reflection-positivity integral (zero symbolic unrolling!).
  factorizedSplit3Nonnegative :
    (laws : SiteReflectionOneLinkLaws) →
    ∀ {n0 nP : Nat}
      (mask : Vec.Vec Bool nP)
      (integrand3 : Vec.Vec Link n0 → Vec.Vec Link nP → Vec.Vec Link nP → ℝ)
      (W0 : Vec.Vec Link n0 → ℝ)
      (G : Vec.Vec Link n0 → Vec.Vec Link nP → ℝ) →
    (∀ v0 → 0ℝ ≤ℝ W0 v0) →
    (∀ v0 vP vM → integrand3 v0 vP (invertByMask mask vM) ≡ W0 v0 *ℝ (G v0 vP *ℝ G v0 vM)) →
    0ℝ ≤ℝ Haar.productIntegral oneLink (λ v0 →
             Haar.productIntegral oneLink (λ vP →
               Haar.productIntegral oneLink (λ vM →
                 integrand3 v0 vP vM)))
  factorizedSplit3Nonnegative laws mask integrand3 W0 G w0Nonneg factorEq =
    let
      eq : Haar.productIntegral oneLink (λ v0 →
             Haar.productIntegral oneLink (λ vP →
               Haar.productIntegral oneLink (λ vM →
                 integrand3 v0 vP vM)))
         ≡ Haar.productIntegral oneLink (λ v0 →
             W0 v0 *ℝ (Haar.productIntegral oneLink (G v0) *ℝ Haar.productIntegral oneLink (G v0)))
      eq =
        productIntegralCong oneLink _ _ (λ v0 →
          trans
            (productIntegralCong oneLink _ _ (λ vP →
              trans
                (sym (productIntegralMaskInverse laws mask (λ uM → integrand3 v0 vP uM)))
                (trans
                  (productIntegralCong oneLink _ _ (factorEq v0 vP))
                  (Ordered.productIntegralScale oneLink ordered (W0 v0)
                    (λ vM → G v0 vP *ℝ G v0 vM)))))
            (trans
              (Ordered.productIntegralScale oneLink ordered (W0 v0)
                (λ vP → Haar.productIntegral oneLink (λ vM → G v0 vP *ℝ G v0 vM)))
              (cong (W0 v0 *ℝ_)
                (productIntegralDisjointProduct oneLink ordered (G v0) (G v0)))))
    in
    subst (0ℝ ≤ℝ_) (sym eq)
      (Ordered.productIntegralPositive oneLink ordered _ (λ v0 →
        mulNonnegative (w0Nonneg v0) (squareNonnegative (Haar.productIntegral oneLink (G v0)))))

  -- Abstract-n, abstract-split sourceNumerator nonnegativity (zero Haar unrolling!).
  sourceNumeratorNonnegativeFromSplit3 :
    (laws : SiteReflectionOneLinkLaws) →
    ∀ (n : Nat)
      (xs0 xsP : List (Torus.PositiveBond (suc n)))
      (g : Torus.PositiveBond (suc n) → Torus.PositiveBond (suc n))
      (completeSplit : ∀ b → b Torus.∈ Torus._++_ xs0 (Torus._++_ xsP (Torus.map g xsP)))
      (distinctSplit : Unique.DuplicateFree (Torus._++_ xs0 (Torus._++_ xsP (Torus.map g xsP))))
      (eqLen : Codec.listLength (Torus._++_ xs0 (Torus._++_ xsP (Torus.map g xsP)))
               ≡ Codec.originalPositiveBondCount (suc n))
      (mask : Vec.Vec Bool (Codec.listLength xsP))
      (test : Links n → ℝ)
      (W0 : Vec.Vec Link (Codec.listLength xs0) → ℝ)
      (G : Vec.Vec Link (Codec.listLength xs0) → Vec.Vec Link (Codec.listLength xsP) → ℝ) →
    PointwiseExtensional test →
    (∀ v0 → 0ℝ ≤ℝ W0 v0) →
    (∀ v0 vP vM →
      let
        coreExp = E1.coreExponential theory traceData exponential beta oneLink bilateral
          {sequenceLimit = sequenceLimit} limitLaws quotient division
        U = decodeSplit3Gen xs0 xsP g completeSplit v0 vP (invertByMask mask vM)
      in
      Variable.periodicSUNGibbsDensity theory traceData coreExp n (beta n) U *ℝ test U
      ≡ W0 v0 *ℝ (G v0 vP *ℝ G v0 vM)) →
    0ℝ ≤ℝ DRef.sourceNumerator theory traceData exponential beta oneLink bilateral
             {sequenceLimit = sequenceLimit} limitLaws quotient division n test
  sourceNumeratorNonnegativeFromSplit3 laws n xs0 xsP g completeSplit distinctSplit eqLen
      mask test W0 G testExt w0Nonneg factorEq =
    let
      coreExp = E1.coreExponential theory traceData exponential beta oneLink bilateral
        {sequenceLimit = sequenceLimit} limitLaws quotient division
      integrand : Links n → ℝ
      integrand U = Variable.periodicSUNGibbsDensity theory traceData coreExp n (beta n) U *ℝ test U
      integrandExt : PointwiseExtensional integrand
      integrandExt l r same = cong₂ _*ℝ_ (gibbsDensityPointwise l r same) (testExt l r same)
      reindexEq = productIntegralReindexSplit3
        (Codec.originalPositiveBondFinite (suc n))
        (Codec.originalPositiveBondDistinct (suc n))
        xs0 xsP g completeSplit distinctSplit eqLen integrand integrandExt
    in
    subst (0ℝ ≤ℝ_) (sym reindexEq)
      (factorizedSplit3Nonnegative laws mask
        (λ v0 vP vM → integrand (decodeSplit3Gen xs0 xsP g completeSplit v0 vP vM))
        W0 G w0Nonneg factorEq)

  -- Exact unnormalized Osterwalder--Seiler site-reflection positivity:
  --   0 <= int_Haar W(U) * (F(Theta U) * F(U)) dU
  -- for EVERY even side L = 2*(k+1) and EVERY F supported on NonNegTimeBond k!
  siteReflectionPositivityNumerator :
    (laws : SiteReflectionOneLinkLaws) →
    (k : Nat) (F : Links (Geo.evenTail k) → ℝ) →
    SupportedOnNonNeg k F →
    0ℝ ≤ℝ DRef.sourceNumerator theory traceData exponential beta oneLink bilateral
             {sequenceLimit = sequenceLimit} limitLaws quotient division
             (Geo.evenTail k) (λ U → F (reflectLinks U) *ℝ F U)
  siteReflectionPositivityNumerator laws k F Fsupp =
    let
      idPlus : Vec.Vec Link (Codec.listLength (Geo.bondsPlus k))
      idPlus = Codec.listValues (Geo.bondsPlus k) (λ _ → Bond.identity group)
      W0 : Vec.Vec Link (Codec.listLength (Geo.bonds0 k)) → ℝ
      W0 v0 = weight0 k (decodeSplit3 k v0 idPlus idPlus)
      G : Vec.Vec Link (Codec.listLength (Geo.bonds0 k)) →
          Vec.Vec Link (Codec.listLength (Geo.bondsPlus k)) → ℝ
      G v0 v = F (decodeSplit3 k v0 v v) *ℝ weightPlus k (decodeSplit3 k v0 v v)
      testExt : PointwiseExtensional (λ U → F (reflectLinks U) *ℝ F U)
      testExt l r same =
        cong₂ _*ℝ_
          (Fsupp (reflectLinks l) (reflectLinks r) (λ b _ → reflectLinksPointwise same b))
          (Fsupp l r (λ b _ → same b))
      pointwiseFactor : ∀ v0 vP vM →
        Variable.periodicSUNGibbsDensity theory traceData
          (E1.coreExponential theory traceData exponential beta oneLink bilateral
            {sequenceLimit = sequenceLimit} limitLaws quotient division)
          (Geo.evenTail k) (beta (Geo.evenTail k))
          (decodeSplit3 k v0 vP (invertByMask (plusTemporalMask k) vM))
        *ℝ (F (reflectLinks (decodeSplit3 k v0 vP (invertByMask (plusTemporalMask k) vM)))
            *ℝ F (decodeSplit3 k v0 vP (invertByMask (plusTemporalMask k) vM)))
        ≡ W0 v0 *ℝ (G v0 vP *ℝ G v0 vM)
      pointwiseFactor v0 vP vM =
        let
          vM' = invertByMask (plusTemporalMask k) vM
          U = decodeSplit3 k v0 vP vM'
          w0Eq : weight0 k U ≡ W0 v0
          w0Eq = weight0SupportedOn0 k U (decodeSplit3 k v0 idPlus idPlus)
            (λ b m0 → decodeSplit3AgreesOn0 v0 vP vM' idPlus idPlus m0)
          wPEq : weightPlus k U ≡ weightPlus k (decodeSplit3 k v0 vP vP)
          wPEq = weightPlusSupportedOnNonNeg k U (decodeSplit3 k v0 vP vP)
            (λ b nn → decodeSplit3AgreesOnNonNeg v0 vP vM' vP nn)
          fPEq : F U ≡ F (decodeSplit3 k v0 vP vP)
          fPEq = Fsupp U (decodeSplit3 k v0 vP vP)
            (λ b nn → decodeSplit3AgreesOnNonNeg v0 vP vM' vP nn)
          wMEq : weightPlus k (reflectLinks U) ≡ weightPlus k (decodeSplit3 k v0 vM vM)
          wMEq = weightPlusSupportedOnNonNeg k (reflectLinks U) (decodeSplit3 k v0 vM vM)
            (λ b nn → reflectDecodeSplit3OnNonNeg v0 vP vM nn)
          fMEq : F (reflectLinks U) ≡ F (decodeSplit3 k v0 vM vM)
          fMEq = Fsupp (reflectLinks U) (decodeSplit3 k v0 vM vM)
            (λ b nn → reflectDecodeSplit3OnNonNeg v0 vP vM nn)
        in
        trans
          (cong (_*ℝ (F (reflectLinks U) *ℝ F U)) (gibbsDensityFactorizes laws k U))
          (trans
            (*-assoc (weight0 k U) (weightPlus k U *ℝ weightPlus k (reflectLinks U))
              (F (reflectLinks U) *ℝ F U))
            (trans
              (cong (weight0 k U *ℝ_)
                (rearrange4 (weightPlus k U) (weightPlus k (reflectLinks U))
                  (F (reflectLinks U)) (F U)))
              (cong₂ _*ℝ_ w0Eq
                (cong₂ _*ℝ_ (cong₂ _*ℝ_ fPEq wPEq) (cong₂ _*ℝ_ fMEq wMEq)))))
    in
    sourceNumeratorNonnegativeFromSplit3 laws (Geo.evenTail k)
      (Geo.bonds0 k) (Geo.bondsPlus k) Geo.reflectBond
      (Geo.bondsAllSplitComplete k) (Geo.bondsAllSplitDuplicateFree k)
      (Geo.bondsAllSplitLength k) (plusTemporalMask k)
      (λ U → F (reflectLinks U) *ℝ F U) W0 G testExt
      (λ v0 → weight0Nonnegative k (decodeSplit3 k v0 idPlus idPlus))
      pointwiseFactor

  -- Exact normalized Osterwalder--Seiler site-reflection positivity on the
  -- native SU(N) Wilson measure at EVERY even side L = 2*(k+1)!
  siteReflectionPositivity :
    (laws : SiteReflectionOneLinkLaws) →
    (k : Nat) (F : Links (Geo.evenTail k) → ℝ) →
    SupportedOnNonNeg k F →
    0ℝ ≤ℝ DRef.sourceMoment theory traceData exponential beta oneLink bilateral
             {sequenceLimit = sequenceLimit} limitLaws quotient division
             (Geo.evenTail k) (λ U → F (reflectLinks U) *ℝ F U)
  siteReflectionPositivity laws k F Fsupp =
    let
      coreExp = E1.coreExponential theory traceData exponential beta oneLink bilateral
        {sequenceLimit = sequenceLimit} limitLaws quotient division
      zPos = Family.physicalFinitePartitionPositive theory traceData coreExp beta
        oneLink bilateral (Quotient.divide quotient) strict (Geo.evenTail k)
    in
    Division.dividePreservesNonnegative division
      (DRef.sourceNumerator theory traceData exponential beta oneLink bilateral
        {sequenceLimit = sequenceLimit} limitLaws quotient division
        (Geo.evenTail k) (λ U → F (reflectLinks U) *ℝ F U))
      (DRef.sourcePartition theory traceData exponential beta oneLink bilateral
        {sequenceLimit = sequenceLimit} limitLaws quotient division
        (Geo.evenTail k))
      (siteReflectionPositivityNumerator laws k F Fsupp)
      (strictToNonzero _ zPos)

  ----------------------------------------------------------------------
  -- 7. All-depth dyadic reflection intertwining & attachment to WordSrc
  ----------------------------------------------------------------------

  WordAt : Nat → Set
  WordAt = WordSrc.Word theory traceData exponential beta oneLink bilateral
    {sequenceLimit = sequenceLimit} limitLaws quotient division

  MarkedWordAt : Nat → Set
  MarkedWordAt = WordSrc.MarkedWord theory traceData exponential beta oneLink bilateral
    {sequenceLimit = sequenceLimit} limitLaws quotient division

  wordVal = WordSrc.wordValue theory traceData exponential beta oneLink bilateral
    {sequenceLimit = sequenceLimit} limitLaws quotient division

  wordSupp = WordSrc.wordSupport theory traceData exponential beta oneLink bilateral
    {sequenceLimit = sequenceLimit} limitLaws quotient division

  refBondSupp = WordSrc.refineBondSupport theory traceData exponential beta oneLink bilateral
    {sequenceLimit = sequenceLimit} limitLaws quotient division

  refSupp = WordSrc.refineSupport theory traceData exponential beta oneLink bilateral
    {sequenceLimit = sequenceLimit} limitLaws quotient division

  iterWord = WordSrc.iteratedWord theory traceData exponential beta oneLink bilateral
    {sequenceLimit = sequenceLimit} limitLaws quotient division

  iterWordSupp = WordSrc.iteratedWordSupport theory traceData exponential beta oneLink bilateral
    {sequenceLimit = sequenceLimit} limitLaws quotient division

  iterWordLocal = WordSrc.iteratedWordLocal theory traceData exponential beta oneLink bilateral
    {sequenceLimit = sequenceLimit} limitLaws quotient division

  iterWordProd = WordSrc.iteratedWordProduct theory traceData exponential beta oneLink bilateral
    {sequenceLimit = sequenceLimit} limitLaws quotient division

  nativeMom = WordSrc.nativeWordMoment theory traceData exponential beta oneLink bilateral
    {sequenceLimit = sequenceLimit} limitLaws quotient division

  srcMom = DRef.sourceMoment theory traceData exponential beta oneLink bilateral
    {sequenceLimit = sequenceLimit} limitLaws quotient division

  sumM : ∀ {A : Set} → List A → (A → ℝ) → ℝ
  sumM = WordSrc.sumMarks theory traceData exponential beta oneLink bilateral
    {sequenceLimit = sequenceLimit} limitLaws quotient division

  mWord : ∀ {root} → MarkedWordAt root → WordAt root
  mWord = WordSrc.markWord theory traceData exponential beta oneLink bilateral
    {sequenceLimit = sequenceLimit} limitLaws quotient division

  mCoeff : ∀ {root} → MarkedWordAt root → ℝ
  mCoeff = WordSrc.markCoefficient theory traceData exponential beta oneLink bilateral
    {sequenceLimit = sequenceLimit} limitLaws quotient division

  reflWordPair = WordSrc.reflectedWord theory traceData exponential beta oneLink bilateral
    {sequenceLimit = sequenceLimit} limitLaws quotient division

  wordGram = WordSrc.nativeWordGram theory traceData exponential beta oneLink bilateral
    {sequenceLimit = sequenceLimit} limitLaws quotient division

  limitWordGram = WordSrc.selectedLimitWordGram theory traceData exponential beta oneLink bilateral
    {sequenceLimit = sequenceLimit} limitLaws quotient division

  WTopology : Set₁
  WTopology = WordSrc.Topology theory traceData exponential beta oneLink bilateral
    {sequenceLimit = sequenceLimit} limitLaws quotient division

  WConverges : (Nat → ℝ) → ℝ → Set
  WConverges = WordSrc.Converges theory traceData exponential beta oneLink bilateral
    {sequenceLimit = sequenceLimit} limitLaws quotient division

  -- Exact intertwining of native dyadic blocking with site-reflection Theta!
  -- Works for EVERY coarse cutoff m (not just even m).
  spatialStepCommReflect : ∀ {n} (s : Torus.periodicTorus4Definition (suc n))
      (a : Torus.CyclicIndex 3) →
    Geo.reflectSite (Bond.positiveStep s (Torus.sucᵢ a))
    ≡ Bond.positiveStep (Geo.reflectSite s) (Torus.sucᵢ a)
  spatialStepCommReflect (Torus.pair (Torus.pair _ _) (Torus.pair _ _)) Torus.zeroᵢ = refl
  spatialStepCommReflect (Torus.pair (Torus.pair _ _) (Torus.pair _ _)) (Torus.sucᵢ Torus.zeroᵢ) = refl
  spatialStepCommReflect (Torus.pair (Torus.pair _ _) (Torus.pair _ _)) (Torus.sucᵢ (Torus.sucᵢ Torus.zeroᵢ)) = refl

  blockReflectIntertwine : ∀ {m} (fine : Links (DRef.nextCutoff m))
      (b : Torus.PositiveBond (suc m)) →
    Block.nativeSUNBlockLinks {m = m} {l = 1} theory (reflectLinks fine) b
    ≡ reflectLinks (Block.nativeSUNBlockLinks {m = m} {l = 1} theory fine) b
  -- Temporal bond: fine blocking reverses order and inverts both links!
  blockReflectIntertwine {m} fine (Torus.pair site Torus.zeroᵢ) =
    let
      _*g_ = Bond.multiply group
      inv = Bond.inverse group
      idg = Bond.identity group
      orig = NativeBlock.fineBlockOrigin {m = m} {l = 1} group site
      orig1 = Bond.positiveStep orig Plaquette.axis0
      rOrig = NativeBlock.fineBlockOrigin {m = m} {l = 1} group (Geo.reflectTemporalStartSite site)
      rOrig1 = Bond.positiveStep rOrig Plaquette.axis0
      u1 = fine (Torus.pair rOrig Plaquette.axis0)
      u2 = fine (Torus.pair rOrig1 Plaquette.axis0)
      eq1 : fine (Torus.pair (Geo.reflectTemporalStartSite orig) Plaquette.axis0) ≡ u2
      eq1 = cong (λ s → fine (Torus.pair s Plaquette.axis0))
        (Geo.reflectTemporalFineBond1 {m = m} group site)
      eq2 : fine (Torus.pair (Geo.reflectTemporalStartSite orig1) Plaquette.axis0) ≡ u1
      eq2 = cong (λ s → fine (Torus.pair s Plaquette.axis0))
        (Geo.reflectTemporalFineBond2 {m = m} group site)
    in
    trans
      (cong₂ _*g_ (cong inv eq1)
        (trans (cong (λ v → inv v *g idg) eq2) (Bond.identityRight group (inv u1))))
      (trans
        (sym (Bond.inverseProduct group u1 u2))
        (cong inv (cong (u1 *g_) (sym (Bond.identityRight group u2)))))
  -- Spatial bonds: reflectSite commutes with spatial positiveStep and fineBlockOrigin!
  blockReflectIntertwine {m} fine (Torus.pair site (Torus.sucᵢ a)) =
    let
      _*g_ = Bond.multiply group
      idg = Bond.identity group
      origEq = Geo.reflectSiteFineBlockOrigin {m = m} group site
    in
    cong₂ _*g_
      (cong (λ s → fine (Torus.pair s (Torus.sucᵢ a))) origEq)
      (cong (λ v → v *g idg)
        (trans
          (cong (λ s → fine (Torus.pair s (Torus.sucᵢ a)))
            (spatialStepCommReflect (NativeBlock.fineBlockOrigin {m = m} {l = 1} group site) a))
          (cong (λ s → fine (Torus.pair (Bond.positiveStep s (Torus.sucᵢ a)) (Torus.sucᵢ a))) origEq)))

  -- Plaquette-word reflection on any lattice size n:
  reflectWord : ∀ {n} → WordAt n → WordAt n
  reflectWord w = Torus.map Geo.reflectPlaquette w

  rootWordReflect :
    (laws : SiteReflectionOneLinkLaws) →
    ∀ {n} (w : WordAt n) (links : Links n) →
    wordVal n (reflectWord w) links ≡ wordVal n w (reflectLinks links)
  rootWordReflect laws [] links = refl
  rootWordReflect laws (p ∷ ps) links =
    cong₂ _*ℝ_
      (sym (plaquetteTraceReflected laws links p))
      (rootWordReflect laws ps links)

  -- Exact all-depth dyadic reflection law for ANY Wilson word at ANY stage >= 0:
  iteratedWordReflect :
    (laws : SiteReflectionOneLinkLaws) →
    ∀ (root : Nat) (w : WordAt root) (stage : Nat)
      (links : Links (DRef.dyadicCutoff root stage)) →
    iterWord root (reflectWord w) stage links
    ≡ iterWord root w stage (reflectLinks links)
  iteratedWordReflect laws root w zero links = rootWordReflect laws w links
  iteratedWordReflect laws root w (suc stage) links =
    let
      n = DRef.dyadicCutoff root stage
      blk = Block.nativeSUNBlockLinks {m = n} {l = 1} theory
    in
    trans
      (iteratedWordReflect laws root w stage (blk links))
      (iterWordLocal root w stage
        (reflectLinks (blk links)) (blk (reflectLinks links))
        (λ b _ → sym (blockReflectIntertwine links b)))

  -- Positive-time root Wilson words on any even root lattice L_0 = 2*(r+1):
  PositiveTimePlaquette : (r : Nat) → Plaquette.PeriodicPlaquette (Geo.evenTail r) → Set
  PositiveTimePlaquette r p =
    p Torus.∈ Torus._++_ (Geo.plaquettes0 r) (Geo.plaquettesPlus r)

  PositiveTimeWord : (r : Nat) → WordAt (Geo.evenTail r) → Set
  PositiveTimeWord r w = ∀ {p} → p Torus.∈ w → PositiveTimePlaquette r p

  -- Definitional even-tail index at every dyadic refinement stage:
  -- Geo.evenTail (dyadicEvenTail r stage) ≡ DRef.dyadicCutoff (Geo.evenTail r) stage by refl!
  dyadicEvenTail : Nat → Nat → Nat
  dyadicEvenTail r zero = r
  dyadicEvenTail r (suc stage) = DRef.dyadicCutoff (Geo.evenTail r) stage

  positivePlaquetteBondsNonNeg : ∀ {r} {p : Plaquette.PeriodicPlaquette (Geo.evenTail r)} →
    PositiveTimePlaquette r p →
    ∀ {b} → b Torus.∈ Path.sourcePlaquettePositiveBondSupport p →
    Geo.NonNegTimeBond r b
  positivePlaquetteBondsNonNeg {r} {p} p∈pos b∈supp
    with Unique.splitAppendMembership {left = Geo.plaquettes0 r} {right = Geo.plaquettesPlus r} p∈pos
  ... | inj₁ p∈0 =
    Torus.appendMembershipLeft {ys = Geo.bondsPlus r} (plaquette0BondsIn0 {r} p p∈0 b∈supp)
  ... | inj₂ p∈P = plaquettePlusBondsInNonNeg {r} p p∈P b∈supp

  positiveWordSupportNonNeg : ∀ {r} {w : WordAt (Geo.evenTail r)} →
    PositiveTimeWord r w →
    ∀ {b} → b Torus.∈ wordSupp (Geo.evenTail r) w →
    Geo.NonNegTimeBond r b
  positiveWordSupportNonNeg {w = []} _ ()
  positiveWordSupportNonNeg {r} {w = p ∷ ps} posW {b} b∈supp
    with Unique.splitAppendMembership
           {left = Path.sourcePlaquettePositiveBondSupport p}
           {right = wordSupp (Geo.evenTail r) ps}
           b∈supp
  ... | inj₁ b∈p = positivePlaquetteBondsNonNeg (posW Torus.here) b∈p
  ... | inj₂ b∈ps = positiveWordSupportNonNeg (λ m → posW (Torus.there m)) b∈ps

  -- Single dyadic refinement preserves NonNegTimeBond!
  refineBondSupportNonNeg : ∀ {k} {b : Torus.PositiveBond (suc k * 2)} →
    Geo.NonNegTimeBond k b →
    ∀ {fine} → fine Torus.∈ refBondSupp (Geo.evenTail k) b →
    Geo.NonNegTimeBond (Geo.evenTail k) fine
  refineBondSupportNonNeg {k} {Torus.pair (Torus.pair (Torus.pair t x) (Torus.pair y z)) a} b∈nn {fine} fineIn
    with Geo.nonNegBondTimeBound b∈nn
  ... | inj₁ (refl , tLt) = goTemp fineIn
    where
      s = Torus.pair (Torus.pair t x) (Torus.pair y z)
      start = NativeBlock.fineBlockOrigin {m = Geo.evenTail k} {l = 1} group s
      goTemp : fine Torus.∈ (Torus.pair start Plaquette.axis0 ∷
                             Torus.pair (Bond.positiveStep start Plaquette.axis0) Plaquette.axis0 ∷ []) →
        Geo.NonNegTimeBond (Geo.evenTail k) fine
      goTemp Torus.here =
        Geo.nonNegTemporalOfBound start
          (subst (λ v → suc (Geo.toNat v) ≤ suc (Geo.evenTail k))
            (sym (Geo.evenPhaseCombine t))
            (Geo.evenPhaseNonNegTemporal t tLt))
      goTemp (Torus.there Torus.here) =
        Geo.nonNegTemporalOfBound (Bond.positiveStep start Plaquette.axis0)
          (subst (λ v → suc (Geo.toNat v) ≤ suc (Geo.evenTail k))
            (trans (sym (Geo.successorEvenPhase t))
              (cong Adjacency.cyclicSuccessor (sym (Geo.evenPhaseCombine t))))
            (Geo.oddPhaseNonNegTemporal t tLt))
      goTemp (Torus.there (Torus.there ()))
  ... | inj₂ (a∈sp , tLe) = goSp a a∈sp fineIn
    where
      s = Torus.pair (Torus.pair t x) (Torus.pair y z)
      start = NativeBlock.fineBlockOrigin {m = Geo.evenTail k} {l = 1} group s
      startSpatialLe : Geo.toNat (Geo.siteTime start) ≤ suc (Geo.evenTail k)
      startSpatialLe = subst (λ v → Geo.toNat v ≤ suc (Geo.evenTail k))
        (sym (Geo.evenPhaseCombine t))
        (Geo.evenPhaseNonNegSpatial t tLe)
      goSp : ∀ a' → a' Torus.∈ Geo.spatialAxes →
        fine Torus.∈ (Torus.pair start a' ∷
                      Torus.pair (Bond.positiveStep start a') a' ∷ []) →
        Geo.NonNegTimeBond (Geo.evenTail k) fine
      goSp Torus.zeroᵢ a'∈sp _ = ⊥-elim (Geo.axis0NotSpatial a'∈sp)
      goSp (Torus.sucᵢ a') a'∈sp Torus.here =
        Geo.nonNegSpatialOfBound start (Torus.sucᵢ a') startSpatialLe a'∈sp
      goSp (Torus.sucᵢ Torus.zeroᵢ) a'∈sp (Torus.there Torus.here) =
        Geo.nonNegSpatialOfBound (Bond.positiveStep start Plaquette.axis1) Plaquette.axis1
          startSpatialLe a'∈sp
      goSp (Torus.sucᵢ (Torus.sucᵢ Torus.zeroᵢ)) a'∈sp (Torus.there Torus.here) =
        Geo.nonNegSpatialOfBound (Bond.positiveStep start Plaquette.axis2) Plaquette.axis2
          startSpatialLe a'∈sp
      goSp (Torus.sucᵢ (Torus.sucᵢ (Torus.sucᵢ Torus.zeroᵢ))) a'∈sp (Torus.there Torus.here) =
        Geo.nonNegSpatialOfBound (Bond.positiveStep start Plaquette.axis3) Plaquette.axis3
          startSpatialLe a'∈sp
      goSp (Torus.sucᵢ _) _ (Torus.there (Torus.there ()))

  refineSupportNonNeg : ∀ {k} (supp : List (Torus.PositiveBond (suc k * 2))) →
    (∀ {b} → b Torus.∈ supp → Geo.NonNegTimeBond k b) →
    ∀ {fine} → fine Torus.∈ refSupp (Geo.evenTail k) supp →
    Geo.NonNegTimeBond (Geo.evenTail k) fine
  refineSupportNonNeg [] _ ()
  refineSupportNonNeg {k} (b ∷ bs) allNN {fine} fineIn
    with Unique.splitAppendMembership
           {left = refBondSupp (Geo.evenTail k) b}
           {right = refSupp (Geo.evenTail k) bs}
           fineIn
  ... | inj₁ inB = refineBondSupportNonNeg (allNN Torus.here) inB
  ... | inj₂ inBs = refineSupportNonNeg bs (λ m → allNN (Torus.there m)) inBs

  -- All-depth positive-time support stability!
  -- At stage 0, the cutoff is Geo.evenTail r (side 2*(r+1)).
  -- At stage suc s, DRef.dyadicCutoff (Geo.evenTail r) (suc s) is definitionally
  -- Geo.evenTail (DRef.dyadicCutoff (Geo.evenTail r) s), so zero subst is needed!
  iteratedPositiveWordSupportNonNegSuc :
    ∀ {r} {w : WordAt (Geo.evenTail r)} → PositiveTimeWord r w →
    ∀ s {b} → b Torus.∈ iterWordSupp (Geo.evenTail r) w (suc s) →
    Geo.NonNegTimeBond (DRef.dyadicCutoff (Geo.evenTail r) s) b
  iteratedPositiveWordSupportNonNegSuc {r} {w} posW zero b∈supp =
    refineSupportNonNeg {k = r}
      (iterWordSupp (Geo.evenTail r) w zero)
      (positiveWordSupportNonNeg posW) b∈supp
  iteratedPositiveWordSupportNonNegSuc {r} {w} posW (suc s) b∈supp =
    refineSupportNonNeg {k = DRef.dyadicCutoff (Geo.evenTail r) s}
      (iterWordSupp (Geo.evenTail r) w (suc s))
      (iteratedPositiveWordSupportNonNegSuc posW s) b∈supp

  iteratedPositiveWordSupportedOnNonNegZero :
    ∀ {r} {w : WordAt (Geo.evenTail r)} → PositiveTimeWord r w →
    SupportedOnNonNeg r (iterWord (Geo.evenTail r) w zero)
  iteratedPositiveWordSupportedOnNonNegZero {r} {w} posW left right same =
    iterWordLocal (Geo.evenTail r) w zero left right
      (λ b b∈s → same b (positiveWordSupportNonNeg posW b∈s))

  iteratedPositiveWordSupportedOnNonNegSuc :
    ∀ {r} {w : WordAt (Geo.evenTail r)} → PositiveTimeWord r w →
    ∀ s →
    SupportedOnNonNeg (DRef.dyadicCutoff (Geo.evenTail r) s)
      (iterWord (Geo.evenTail r) w (suc s))
  iteratedPositiveWordSupportedOnNonNegSuc {r} {w} posW s left right same =
    iterWordLocal (Geo.evenTail r) w (suc s) left right
      (λ b b∈s → same b (iteratedPositiveWordSupportNonNegSuc posW s b∈s))

  -- Finite linear combination observable for a marked family of root words:
  familyObservable : (root : Nat) → List (MarkedWordAt root) → (stage : Nat) →
    Links (DRef.dyadicCutoff root stage) → ℝ
  familyObservable root [] stage links = 0ℝ
  familyObservable root ((w , c) ∷ rest) stage links =
    (c *ℝ iterWord root w stage links) +ℝ familyObservable root rest stage links

  familyObservableSupportedOnNonNegZero :
    ∀ {r} (family : List (MarkedWordAt (Geo.evenTail r))) →
    (∀ {m} → m Torus.∈ family → PositiveTimeWord r (mWord m)) →
    SupportedOnNonNeg r (familyObservable (Geo.evenTail r) family zero)
  familyObservableSupportedOnNonNegZero [] _ left right same = refl
  familyObservableSupportedOnNonNegZero {r} ((w , c) ∷ rest) allPos left right same =
    cong₂ _+ℝ_
      (cong (c *ℝ_)
        (iteratedPositiveWordSupportedOnNonNegZero (allPos Torus.here) left right same))
      (familyObservableSupportedOnNonNegZero rest (λ m → allPos (Torus.there m)) left right same)

  familyObservableSupportedOnNonNegSuc :
    ∀ {r} (family : List (MarkedWordAt (Geo.evenTail r))) →
    (∀ {m} → m Torus.∈ family → PositiveTimeWord r (mWord m)) →
    ∀ s →
    SupportedOnNonNeg (DRef.dyadicCutoff (Geo.evenTail r) s)
      (familyObservable (Geo.evenTail r) family (suc s))
  familyObservableSupportedOnNonNegSuc [] _ s left right same = refl
  familyObservableSupportedOnNonNegSuc {r} ((w , c) ∷ rest) allPos s left right same =
    cong₂ _+ℝ_
      (cong (c *ℝ_)
        (iteratedPositiveWordSupportedOnNonNegSuc (allPos Torus.here) s left right same))
      (familyObservableSupportedOnNonNegSuc rest (λ m → allPos (Torus.there m)) s left right same)

  -- Source-moment linearity helpers (constructed from existing E1 finite laws):
  private
    finiteIntegration :
      E1.ActualNativeFiniteIntegration theory traceData exponential beta oneLink bilateral
        {sequenceLimit = sequenceLimit} limitLaws quotient division
    finiteIntegration =
      E1.constructActualNativeFiniteIntegration theory traceData exponential beta oneLink bilateral
        {sequenceLimit = sequenceLimit} limitLaws quotient division
        ordered strictToNonnegative strict strictToNonzero

    fixedLaws : (n : Nat) → _
    fixedLaws n =
      E1.fixedCutoffFiniteLaws theory traceData exponential beta oneLink bilateral
        {sequenceLimit = sequenceLimit} limitLaws quotient division
        finiteIntegration n

    momentZero : ∀ n → srcMom n (λ _ → 0ℝ) ≡ 0ℝ
    momentZero n = Limit.finiteExpectationZero (fixedLaws n) zero

    momentAdd : ∀ n (f g : Links n → ℝ) →
      srcMom n (λ U → f U +ℝ g U) ≡ srcMom n f +ℝ srcMom n g
    momentAdd n f g = Limit.finiteExpectationAdd (fixedLaws n) zero f g

    momentScale : ∀ n (c : ℝ) (f : Links n → ℝ) →
      srcMom n (λ U → c *ℝ f U) ≡ c *ℝ srcMom n f
    momentScale n c f = Limit.finiteExpectationScale (fixedLaws n) zero c f

    momentExt : ∀ n (f g : Links n → ℝ) →
      (∀ U → f U ≡ g U) →
      srcMom n f ≡ srcMom n g
    momentExt n f g same =
      Wilson.originalWilsonExpectationExtensional theory traceData exponential beta
        oneLink bilateral (Quotient.divide quotient) n f g same

  -- Exact identification of WordSrc.nativeWordGram with E[ F(Theta U) * F(U) ]:
  gramRowLinear :
    (laws : SiteReflectionOneLinkLaws) →
    (root : Nat) (wL : WordAt root) (cL : ℝ)
    (ys : List (MarkedWordAt root)) (stage : Nat) →
    sumM ys
      (λ right →
        (cL *ℝ mCoeff right)
        *ℝ nativeMom root (Torus._++_ (reflectWord wL) (mWord right)) stage)
    ≡ srcMom (DRef.dyadicCutoff root stage)
        (λ U → (cL *ℝ iterWord root wL stage (reflectLinks U))
               *ℝ familyObservable root ys stage U)
  gramRowLinear laws root wL cL [] stage =
    sym (trans
      (momentExt (DRef.dyadicCutoff root stage)
        (λ U → (cL *ℝ iterWord root wL stage (reflectLinks U)) *ℝ 0ℝ)
        (λ _ → 0ℝ)
        (λ U → mulZeroʳ (cL *ℝ iterWord root wL stage (reflectLinks U))))
      (momentZero (DRef.dyadicCutoff root stage)))
  gramRowLinear laws root wL cL ((wR , cR) ∷ ys) stage =
    let
      n = DRef.dyadicCutoff root stage
      fL : Links n → ℝ
      fL U = cL *ℝ iterWord root wL stage (reflectLinks U)
      gHead : Links n → ℝ
      gHead U = cR *ℝ iterWord root wR stage U
      gTail : Links n → ℝ
      gTail U = familyObservable root ys stage U
      termEq : (cL *ℝ cR) *ℝ srcMom n (iterWord root (Torus._++_ (reflectWord wL) wR) stage)
             ≡ srcMom n (λ U → fL U *ℝ gHead U)
      termEq =
        trans
          (sym (momentScale n (cL *ℝ cR) (iterWord root (Torus._++_ (reflectWord wL) wR) stage)))
          (momentExt n _ _ (λ U →
            trans
              (cong ((cL *ℝ cR) *ℝ_)
                (trans
                  (iterWordProd root (reflectWord wL) wR stage U)
                  (cong (_*ℝ iterWord root wR stage U) (iteratedWordReflect laws root wL stage U))))
              (trans
                (cong ((cL *ℝ cR) *ℝ_) (*-comm (iterWord root wL stage (reflectLinks U)) (iterWord root wR stage U)))
                (trans
                  (rearrange4 cL cR (iterWord root wR stage U) (iterWord root wL stage (reflectLinks U)))
                  (cong₂ _*ℝ_
                    (*-comm (iterWord root wL stage (reflectLinks U)) cL)
                    (*-comm (iterWord root wR stage U) cR))))))
    in
    trans
      (cong₂ _+ℝ_ termEq (gramRowLinear laws root wL cL ys stage))
      (trans
        (sym (momentAdd n (λ U → fL U *ℝ gHead U) (λ U → fL U *ℝ gTail U)))
        (momentExt n
          (λ U → (fL U *ℝ gHead U) +ℝ (fL U *ℝ gTail U))
          (λ U → fL U *ℝ (gHead U +ℝ gTail U))
          (λ U → sym (*-distribˡ-+ (fL U) (gHead U) (gTail U)))))

  gramBilinear :
    (laws : SiteReflectionOneLinkLaws) →
    (root : Nat) (xs ys : List (MarkedWordAt root)) (stage : Nat) →
    sumM xs
      (λ left →
        sumM ys
          (λ right →
            (mCoeff left *ℝ mCoeff right)
            *ℝ nativeMom root (reflWordPair root reflectWord left right) stage))
    ≡ srcMom (DRef.dyadicCutoff root stage)
        (λ U → familyObservable root xs stage (reflectLinks U) *ℝ familyObservable root ys stage U)
  gramBilinear laws root [] ys stage =
    sym (trans
      (momentExt (DRef.dyadicCutoff root stage)
        (λ U → 0ℝ *ℝ familyObservable root ys stage U)
        (λ _ → 0ℝ)
        (λ U → mulZeroˡ (familyObservable root ys stage U)))
      (momentZero (DRef.dyadicCutoff root stage)))
  gramBilinear laws root ((wL , cL) ∷ xs) ys stage =
    let
      n = DRef.dyadicCutoff root stage
      fHead : Links n → ℝ
      fHead U = cL *ℝ iterWord root wL stage (reflectLinks U)
      fTail : Links n → ℝ
      fTail U = familyObservable root xs stage (reflectLinks U)
      gY : Links n → ℝ
      gY U = familyObservable root ys stage U
    in
    trans
      (cong₂ _+ℝ_
        (gramRowLinear laws root wL cL ys stage)
        (gramBilinear laws root xs ys stage))
      (trans
        (sym (momentAdd n (λ U → fHead U *ℝ gY U) (λ U → fTail U *ℝ gY U)))
        (momentExt n
          (λ U → (fHead U *ℝ gY U) +ℝ (fTail U *ℝ gY U))
          (λ U → (fHead U +ℝ fTail U) *ℝ gY U)
          (λ U → sym (*-distribʳ-+ (fHead U) (fTail U) (gY U)))))

  -- HEADLINE THEOREM 1:
  -- Unconditional finite reflected-Gram positivity on the native SU(N) Wilson
  -- dyadic tower at EVERY even-side root lattice L_0 = 2*(r+1), EVERY finite
  -- marked family of positive-time root Wilson words, and EVERY dyadic stage >= 0!
  dyadicPositiveWordFiniteReflectionPositivity :
    (laws : SiteReflectionOneLinkLaws) →
    (r : Nat) →
    (family : List (MarkedWordAt (Geo.evenTail r))) →
    (∀ {m} → m Torus.∈ family → PositiveTimeWord r (mWord m)) →
    ∀ stage →
    0ℝ ≤ℝ wordGram (Geo.evenTail r) reflectWord family stage
  dyadicPositiveWordFiniteReflectionPositivity laws r family allPos zero =
    subst (0ℝ ≤ℝ_) (sym (gramBilinear laws (Geo.evenTail r) family family zero))
      (siteReflectionPositivity laws r
        (familyObservable (Geo.evenTail r) family zero)
        (familyObservableSupportedOnNonNegZero family (λ m → allPos m)))
  dyadicPositiveWordFiniteReflectionPositivity laws r family allPos (suc s) =
    subst (0ℝ ≤ℝ_) (sym (gramBilinear laws (Geo.evenTail r) family family (suc s)))
      (siteReflectionPositivity laws (DRef.dyadicCutoff (Geo.evenTail r) s)
        (familyObservable (Geo.evenTail r) family (suc s))
        (familyObservableSupportedOnNonNegSuc family (λ m → allPos m) s))

  -- HEADLINE THEOREM 2:
  -- Direct attachment to YMClayE1D1NativeDyadicWilsonWordPhysicalSourceExact:
  -- genuine convergence of the selected native Wilson word moments implies
  -- continuum selected real-word OS2 reflection positivity for EVERY finite
  -- marked family of positive-time root Wilson words!
  dyadicPositiveWordContinuumOS2FromConvergence :
    (laws : SiteReflectionOneLinkLaws) →
    (topology : WTopology) →
    (r : Nat) →
    (limit : WordAt (Geo.evenTail r) → ℝ) →
    (∀ word → WConverges (nativeMom (Geo.evenTail r) word) (limit word)) →
    (family : List (MarkedWordAt (Geo.evenTail r))) →
    (∀ {m} → m Torus.∈ family → PositiveTimeWord r (mWord m)) →
    0ℝ ≤ℝ limitWordGram (Geo.evenTail r) reflectWord limit family
  dyadicPositiveWordContinuumOS2FromConvergence laws topology r limit wordConverges family allPos =
    WordSrc.nativeWordLimitGramNonnegative theory traceData exponential beta oneLink bilateral
      {sequenceLimit = sequenceLimit} limitLaws quotient division
      topology (Geo.evenTail r) reflectWord limit wordConverges family
      (dyadicPositiveWordFiniteReflectionPositivity laws r family allPos)
