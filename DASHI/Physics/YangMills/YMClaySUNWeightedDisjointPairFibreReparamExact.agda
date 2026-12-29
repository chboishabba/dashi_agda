module DASHI.Physics.YangMills.YMClaySUNWeightedDisjointPairFibreReparamExact where

------------------------------------------------------------------------
-- R445.F18: ALL FINITE DISJOINT NONCOMMUTATIVE PAIRS, ARBITRARY WEIGHT.
--
-- The prior single-pair fibre theorem F17 has now been generalized to
-- any finite number of independent pairs U_j,V_j and any arbitrary
-- spectator configuration, WITHOUT factoring the selected fine weight.
--
-- Source integration variables are the ORIGINAL oneLink SU(N) matrix
-- Haar variables. A single Fubini + RIGHT Haar translation proves
--
--  int_U int_V f(U,V)
--    = int_W int_V f(W V^-1, V).
--
-- Repeating this finite exact identity under the existing product Haar
-- gives one original reparametrized fibre integration per native link
-- pair, in the SAME order as the selected original native path product.
-- The weight may couple ALL pairs and ALL original spectator links.
--
-- The original side4 -> side2 lattice has 64 coarse bonds (128 pair
-- links) + 896 spectator links. The final specialization instantiates
-- EXACTLY these arities with no additional abstract probability law.
-- The original *1024-link codec reordering* is still a separate open
-- kernel obligation, so this does not silently declare the selected
-- original Wilson-Gibbs measure to be this nested integral.
--
-- No physical measurable Haar construction, continuous density, bare
-- Wilson closure, volume/cutoff estimates, OS spectral gap or Clay claim.
-- Original attribution: Haar, Wilson, Balaban, original DASHI owners.
-- SOURCE WRITTEN; Agda typechecking and transitive trust PENDING.
------------------------------------------------------------------------

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Sigma using (fst; snd)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; sym; trans; subst)
open import DASHI.Foundations.RealAnalysisAxioms using (ℝ; 0ℝ; _*ℝ_; _+ℝ_; _-ℝ_; _≤ℝ_; _<ℝ_; *-comm; addSubCancel; subAddCancel; subSelf; mulNonnegative)

import DASHI.Physics.YangMills.SUNMatrixCarrier as SUN
import DASHI.Physics.YangMills.BalabanPeriodicTorus4Carrier as Torus
import DASHI.Physics.YangMills.BalabanClayGate4PeriodicBondPathBianchiExact as Bond
import DASHI.Physics.YangMills.CompactLieGroupCore as Core
import DASHI.Physics.YangMills.CompactLieAnalyticPackage as Analytic
import DASHI.Physics.YangMills.YMClaySUNConcreteUnitaryTraceRangeExact as Concrete
import DASHI.Physics.YangMills.CompactLieGroupDerived as Derived
import DASHI.Physics.YangMills.YMClayFiniteProductHaarPermutationExact as Product
import DASHI.Physics.YangMills.YMClaySUNProductHaarGaugeFromOneLinkExact as Bilateral
import DASHI.Physics.YangMills.YMClayFiniteProductHaarOrderedAlgebraExact as Ordered
import DASHI.Physics.YangMills.YMClaySUNMatrixProductHaarC3Exact as IntegralCongruence

-- Arbitrary actual compact group, same full fine-weight and spectator
-- disintegration, including arbitrary-length axial paths. No use of
-- matrix coordinates in any of these algebraic proof bodies.
module GroupFibre
    {Carrier : Set}
    (groupHere : Core.Group Carrier)
    (source : Product.OneLinkProductHaar Carrier)
    (bilateral : Bilateral.OneLinkGroupBilateralHaar groupHere source)
  where

  Link : Set
  Link = Carrier

  Pair : Set
  Pair = Torus.Product Link Link

  group : Core.Group Link
  group = groupHere

  inverseOfProduct : ∀ x y →
    Core.inverse group (Core.multiply group x y)
      ≡ Core.multiply group (Core.inverse group y) (Core.inverse group x)
  inverseOfProduct x y =
    sym (Derived.rightInverseUnique group
      (Core.multiply group (Core.inverse group y) (Core.inverse group x))
      (trans
        (Core.multiplyAssociative group x y
          (Core.multiply group (Core.inverse group y) (Core.inverse group x)))
        (trans
          (cong (Core.multiply group x)
            (sym (Core.multiplyAssociative group y
              (Core.inverse group y) (Core.inverse group x))))
          (trans
            (cong (Core.multiply group x)
              (cong (λ z → Core.multiply group z (Core.inverse group x))
                (Core.inverseRight group y)))
            (trans
              (cong (Core.multiply group x)
                (Core.identityLeft group (Core.inverse group x)))
              (Core.inverseRight group x))))))

  originalGroup : Bond.ExactLinkGroup Link
  originalGroup = record
    { identity = Core.identity group
    ; multiply = Core.multiply group
    ; inverse = Core.inverse group
    ; multiplyAssociative = Core.multiplyAssociative group
    ; identityLeft = Core.identityLeft group
    ; identityRight = Core.identityRight group
    ; inverseLeft = Core.inverseLeft group
    ; inverseRight = Core.inverseRight group
    ; inverseProduct = inverseOfProduct
    ; inverseInverse = Derived.inverseInvolutive group
    }

  multiply : Link → Link → Link
  multiply = Core.multiply groupHere

  inverse : Link → Link
  inverse = Core.inverse groupHere

  actualPairBlock : Pair → Link
  actualPairBlock pair =
    multiply (Torus.first pair) (Torus.second pair)

  actualPairBlockVector :
    ∀ {n} → Vec Pair n → Vec Link n
  actualPairBlockVector [] = []
  actualPairBlockVector (pair ∷ pairs) =
    actualPairBlock pair ∷ actualPairBlockVector pairs

  -- Inverse of the original U,V -> W=U·V block, with fibre V held
  -- fixed. Both multiplication and inverse are the selected SUN group.
  pairFromCoarseAndFibre : Link → Link → Pair
  pairFromCoarseAndFibre block fibre =
    Torus.pair (multiply block (inverse fibre)) fibre

  selectedBlockAfterPairReparam :
    ∀ block fibre →
    actualPairBlock (pairFromCoarseAndFibre block fibre) ≡ block
  selectedBlockAfterPairReparam block fibre =
    trans
      (Bond.multiplyAssociative originalGroup
        block (inverse fibre) fibre)
      (trans
        (cong (multiply block)
          (Bond.inverseLeft originalGroup fibre))
        (Bond.identityRight originalGroup block))

  pairVectorFromCoarseAndFibre :
    ∀ {n} → Vec Link n → Vec Link n → Vec Pair n
  pairVectorFromCoarseAndFibre [] [] = []
  pairVectorFromCoarseAndFibre (block ∷ blocks) (fibre ∷ fibres) =
    pairFromCoarseAndFibre block fibre
      ∷ pairVectorFromCoarseAndFibre blocks fibres

  -- No function extensionality: this is a proof on arbitrary Vec values.
  pairVectorReparamHasOriginalCoarseHolonomy :
    ∀ {n} (blocks fibres : Vec Link n) →
    actualPairBlockVector (pairVectorFromCoarseAndFibre blocks fibres)
    ≡ blocks
  pairVectorReparamHasOriginalCoarseHolonomy [] [] = refl
  pairVectorReparamHasOriginalCoarseHolonomy
      (block ∷ blocks) (fibre ∷ fibres) =
    cong₂ _∷_
      (selectedBlockAfterPairReparam block fibre)
      (pairVectorReparamHasOriginalCoarseHolonomy blocks fibres)

  -- This uses the ORIGINAL product-Haar order, U outer and V inner.
  finePairsIntegral :
    ∀ {n} → (Vec Pair n → ℝ) → ℝ
  finePairsIntegral {n = zero} integrand = integrand []
  finePairsIntegral {n = suc n} integrand =
    Product.integrateOne source
      (λ first →
        Product.integrateOne source
          (λ second →
            finePairsIntegral {n = n}
              (λ remainder →
                integrand (Torus.pair first second ∷ remainder))))

  -- Exact per-pair reparametrization: W outer, V inner, preserving
  -- all subsequent independent link coordinates under the original
  -- recursively defined integral. No factorization of integrand.
  reparametrizedPairsIntegral :
    ∀ {n} → (Vec Pair n → ℝ) → ℝ
  reparametrizedPairsIntegral {n = zero} integrand = integrand []
  reparametrizedPairsIntegral {n = suc n} integrand =
    Product.integrateOne source
      (λ block →
        Product.integrateOne source
          (λ fibre →
            reparametrizedPairsIntegral {n = n}
              (λ remainder →
                integrand
                  (pairFromCoarseAndFibre block fibre ∷ remainder))))

  -- Core exact one-pair, ANY possibly nonfactorizing fine integrand.
  -- Original Fubini exchanges U,V, original right-invariance changes
  -- U to W·V^-1 at fixed V, then Fubini exchanges W,V back.
  originalOnePairGeneralWeightedChange :
    (integrand : Link → Link → ℝ) →
    Product.integrateOne source
      (λ first →
        Product.integrateOne source (λ second → integrand first second))
    ≡
    Product.integrateOne source
      (λ block →
        Product.integrateOne source
          (λ fibre →
            integrand (multiply block (inverse fibre)) fibre))
  originalOnePairGeneralWeightedChange integrand =
    trans
      (Product.integrateTwoSwap source integrand)
      (trans
        (Product.integrateCongruent source _ _
          (λ fibre →
            sym (Bilateral.groupRightInvariant
              bilateral (inverse fibre)
              (λ first → integrand first fibre))))
        (sym (Product.integrateTwoSwap source
          (λ block fibre →
            integrand (multiply block (inverse fibre)) fibre))))

  -- Induction on the selected number of independent link pairs.
  -- Arbitrary coupling across all original pairs is allowed because
  -- the induction hypothesis is quantified over EVERY integrand.
  originalAllPairsGeneralWeightedChange :
    ∀ {n} (integrand : Vec Pair n → ℝ) →
    finePairsIntegral integrand
    ≡ reparametrizedPairsIntegral integrand
  originalAllPairsGeneralWeightedChange {n = zero} integrand = refl
  originalAllPairsGeneralWeightedChange {n = suc n} integrand =
    trans
      (Product.integrateCongruent source _ _
        (λ first →
          Product.integrateCongruent source _ _
            (λ second →
              originalAllPairsGeneralWeightedChange {n = n}
                (λ tail →
                  integrand (Torus.pair first second ∷ tail)))))
      (originalOnePairGeneralWeightedChange
        (λ first second →
          reparametrizedPairsIntegral {n = n}
            (λ tail →
              integrand (Torus.pair first second ∷ tail))))

  -- A selected original spectator vector may enter the arbitrary
  -- fine weight and the arbitrary cylinder observable. Its entire
  -- Haar integration is left WITHIN the integrand; no independence
  -- or spectator decoupling is asserted for the fine Wilson density.
  originalAllPairsWithArbitrarySpectatorWeight :
    ∀ {n spectators}
      (integrand : Vec Pair n → Vec Link spectators → ℝ) →
    finePairsIntegral
      (λ pairs →
        Product.productIntegral source
          (λ spectator → integrand pairs spectator))
    ≡
    reparametrizedPairsIntegral
      (λ pairs →
        Product.productIntegral source
          (λ spectator → integrand pairs spectator))
  originalAllPairsWithArbitrarySpectatorWeight {n = n} {spectators = spectators}
      integrand =
    originalAllPairsGeneralWeightedChange {n = n} _

  -- Specific arities of the native periodic side-four -> side-two
  -- fine-bond partition from F15/F16; linking THIS vector integral
  -- to the selected original Codec.decodeOriginalBonds 4 is still
  -- unpaid R445 coordinate reindex/theory construction.
  selectedSideFour64Pair896SpectatorChange :
    (integrand : Vec Pair 64 → Vec Link 896 → ℝ) →
    finePairsIntegral
      (λ pairs →
        Product.productIntegral source
          (λ spectator → integrand pairs spectator))
    ≡
    reparametrizedPairsIntegral
      (λ pairs →
        Product.productIntegral source
          (λ spectator → integrand pairs spectator))
  selectedSideFour64Pair896SpectatorChange integrand =
    originalAllPairsWithArbitrarySpectatorWeight integrand


  ----------------------------------------------------------------------
  -- R445.F19: explicit ALL-PAIR COARSE EFFECTIVE DENSITY from the
  -- ORIGINAL one-link Haar and selected noncommutative link product.
  -- Retain the FULL arbitrary fine weight; no bare-Wilson promotion.
  ----------------------------------------------------------------------

  -- Exact Fubini: commute one original one-link Haar integral across
  -- any existing finite ordered product Haar vector of link variables.
  -- This is DERIVED from integrateTwoSwap, not a new n-link theorem.
  oneLinkAcrossProductFubini :
    ∀ {n} (integrand : Link → Vec Link n → ℝ) →
    Product.integrateOne source
      (λ first →
        Product.productIntegral source
          (λ rest → integrand first rest))
    ≡
    Product.productIntegral source
      (λ rest →
        Product.integrateOne source
          (λ first → integrand first rest))
  oneLinkAcrossProductFubini {n = zero} integrand = refl
  oneLinkAcrossProductFubini {n = suc n} integrand =
    trans
      (Product.integrateTwoSwap source
        (λ first head →
          Product.productIntegral source
            (λ tail → integrand first (head ∷ tail))))
      (Product.integrateCongruent source _ _
        (λ head →
          oneLinkAcrossProductFubini {n = n}
            (λ first tail → integrand first (head ∷ tail))))

  ----------------------------------------------------------------------
  -- Extend the SAME F18/F19 change of variables from length two to
  -- arbitrary positive axial path length (in particular CMP98 side 13).
  -- This is exact for arbitrary coupled integrands, including fine marks
  -- and the original spectators. It is not an equality of the straight
  -- holonomy with the nonlinear printed average.
  ----------------------------------------------------------------------

  tailHolonomy : ∀ {n} → Vec Link n → Link
  tailHolonomy [] = Core.identity group
  tailHolonomy (x ∷ xs) = multiply x (tailHolonomy xs)

  axialPathFromBlockAndTail : ∀ {n} → Link → Vec Link n → Vec Link (suc n)
  axialPathFromBlockAndTail block tail =
    multiply block (inverse (tailHolonomy tail)) ∷ tail

  axialPathReopensBlock : ∀ {n} (block : Link) (tail : Vec Link n) →
    tailHolonomy (axialPathFromBlockAndTail block tail) ≡ block
  axialPathReopensBlock block tail =
    selectedBlockAfterPairReparam block (tailHolonomy tail)

  originalOnePathGeneralWeightedChange :
    ∀ {n} (integrand : Vec Link (suc n) → ℝ) →
    Product.productIntegral source integrand
    ≡ Product.integrateOne source
        (λ block → Product.productIntegral source
          (λ tail → integrand (axialPathFromBlockAndTail block tail)))
  originalOnePathGeneralWeightedChange {n} integrand =
    trans
      (oneLinkAcrossProductFubini {n = n}
        (λ first tail → integrand (first ∷ tail)))
      (trans
        (IntegralCongruence.productIntegralCongruent source _ _
          (λ tail →
            sym (Bilateral.groupRightInvariant bilateral
              (inverse (tailHolonomy tail))
              (λ first → integrand (first ∷ tail)))))
        (sym (oneLinkAcrossProductFubini {n = n}
          (λ block tail → integrand (axialPathFromBlockAndTail block tail)))))

  fineAxialPathsIntegral :
    ∀ {n count} → (Vec (Vec Link (suc n)) count → ℝ) → ℝ
  fineAxialPathsIntegral {count = zero} integrand = integrand []
  fineAxialPathsIntegral {count = suc count} integrand =
    Product.productIntegral source
      (λ path → fineAxialPathsIntegral {count = count}
        (λ remaining → integrand (path ∷ remaining)))

  reopenedAxialPathsIntegral :
    ∀ {n count} → (Vec (Vec Link (suc n)) count → ℝ) → ℝ
  reopenedAxialPathsIntegral {count = zero} integrand = integrand []
  reopenedAxialPathsIntegral {count = suc count} integrand =
    Product.integrateOne source
      (λ block → Product.productIntegral source
        (λ tail → reopenedAxialPathsIntegral {count = count}
          (λ remaining →
            integrand (axialPathFromBlockAndTail block tail ∷ remaining))))

  originalAllAxialPathsWeightedChange :
    ∀ {n count} (integrand : Vec (Vec Link (suc n)) count → ℝ) →
    fineAxialPathsIntegral integrand ≡ reopenedAxialPathsIntegral integrand
  originalAllAxialPathsWeightedChange {count = zero} integrand = refl
  originalAllAxialPathsWeightedChange {count = suc count} integrand =
    trans
      (IntegralCongruence.productIntegralCongruent source _ _
        (λ path → originalAllAxialPathsWeightedChange {count = count}
          (λ remaining → integrand (path ∷ remaining))))
      (originalOnePathGeneralWeightedChange
        (λ path → reopenedAxialPathsIntegral {count = count}
          (λ remaining → integrand (path ∷ remaining))))

  originalAllAxialPathsWithSpectators :
    ∀ {n count spectators}
      (integrand : Vec (Vec Link (suc n)) count → Vec Link spectators → ℝ) →
    fineAxialPathsIntegral
      (λ paths → Product.productIntegral source (integrand paths))
    ≡ reopenedAxialPathsIntegral
      (λ paths → Product.productIntegral source (integrand paths))
  originalAllAxialPathsWithSpectators integrand =
    originalAllAxialPathsWeightedChange
      (λ paths → Product.productIntegral source (integrand paths))

  -- The true fibre V_j at each coarse group value W_j is integrated
  -- conditionally at fixed W_j; ALL other fibre variables are retained.
  -- It is the explicit finite Haar Radon--Nikodym candidate density.
  actualAllPairsFibreIntegral :
    ∀ {n} (integrand : Vec Pair n → ℝ) →
    Vec Link n → ℝ
  actualAllPairsFibreIntegral {n = zero} integrand [] =
    integrand []
  actualAllPairsFibreIntegral {n = suc n}
      integrand (block ∷ blocks) =
    Product.integrateOne source
      (λ fibre →
        actualAllPairsFibreIntegral {n = n}
          (λ tail →
            integrand
              (pairFromCoarseAndFibre block fibre ∷ tail))
          blocks)

  -- Convert the interleaved Haar integral
  --   int dW1 dV1 ... dWn dVn f
  -- to the exact coarse-then-fibre order
  --   int dW1 ... dWn [int dV1 ... dVn f].
  -- Does not require any integrand factorization or positivity.
  originalInterleavedIntegralIsCoarseFibre :
    ∀ {n} (integrand : Vec Pair n → ℝ) →
    reparametrizedPairsIntegral integrand
    ≡
    Product.productIntegral source
      (actualAllPairsFibreIntegral integrand)
  originalInterleavedIntegralIsCoarseFibre
      {n = zero} integrand = refl
  originalInterleavedIntegralIsCoarseFibre
      {n = suc n} integrand =
    trans
      (Product.integrateCongruent source _ _
        (λ block →
          Product.integrateCongruent source _ _
            (λ fibre →
              originalInterleavedIntegralIsCoarseFibre
                {n = n}
                (λ tail →
                  integrand
                    (pairFromCoarseAndFibre block fibre ∷ tail)))))
      (Product.integrateCongruent source _ _
        (λ block →
          oneLinkAcrossProductFubini {n = n}
            (λ fibre blocks →
              actualAllPairsFibreIntegral
                (λ tail →
                  integrand
                    (pairFromCoarseAndFibre block fibre ∷ tail))
                blocks)))

  -- Actual arbitrary-weight SOURCE-WIDE coarse density, not an
  -- independently chosen coarse Wilson action or second Haar measure.
  originalAllPairsEffectiveDensity :
    ∀ {n} → (Vec Pair n → ℝ) → Vec Link n → ℝ
  originalAllPairsEffectiveDensity = actualAllPairsFibreIntegral

  actualAllPairsWeightedCoarseNumerator :
    ∀ {n}
      (weight : Vec Pair n → ℝ)
      (observable : Vec Link n → ℝ) → ℝ
  actualAllPairsWeightedCoarseNumerator weight observable =
    Product.productIntegral source
      (λ blocks →
        originalAllPairsEffectiveDensity weight blocks
          *ℝ observable blocks)

  -- Constructive strict positivity from the EXISTING original
  -- one-link strict-positive integration input, not a separate
  -- postulate that the coarse Wilson-Gibbs partition is nonzero.
  originalAllPairsFibreDensityStrictlyPositive :
    (strict : Ordered.OneLinkStrictlyPositiveIntegration source) →
    ∀ {n : Nat}
    (weight : Vec Pair n → ℝ) →
    (∀ pairs → 0ℝ <ℝ weight pairs) →
    ∀ blocks →
    0ℝ <ℝ originalAllPairsEffectiveDensity weight blocks
  originalAllPairsFibreDensityStrictlyPositive
      strict {n = zero} weight positive [] =
    positive []
  originalAllPairsFibreDensityStrictlyPositive
      strict {n = suc n} weight positive (block ∷ blocks) =
    Ordered.oneStrictPositive strict _
      (λ fibre →
        originalAllPairsFibreDensityStrictlyPositive strict
          (λ tail →
            weight (pairFromCoarseAndFibre block fibre ∷ tail))
          (λ tail →
            positive (pairFromCoarseAndFibre block fibre ∷ tail))
          blocks)

  -- The same original N-link Haar strict integration gives a
  -- nonzero selected effective coarse partition whenever the chosen
  -- original fine weight is pointwise strictly positive.
  -- The numerical value is the SAME unnormalized fine partition by
  -- F19; this does not construct the physical Borel Haar itself.
  originalAllPairsEffectivePartitionStrictlyPositive :
    (strict : Ordered.OneLinkStrictlyPositiveIntegration source) →
    ∀ {n : Nat}
    (weight : Vec Pair n → ℝ) →
    (∀ pairs → 0ℝ <ℝ weight pairs) →
    0ℝ <ℝ Product.productIntegral source
      (originalAllPairsEffectiveDensity weight)
  originalAllPairsEffectivePartitionStrictlyPositive
      strict weight positive =
    Ordered.productIntegralStrictlyPositive source strict
      (originalAllPairsEffectiveDensity weight)
      (originalAllPairsFibreDensityStrictlyPositive
        strict weight positive)

  -- The actual coarse effective density must remain INSIDE the
  -- original coarse Haar. Pulling an arbitrary observable through
  -- fibre integration requires the ORIGINAL oneScale and real
  -- multiplication commutativity, not a new action density axiom.
  module _ (linear : Ordered.OneLinkOrderedHaarAlgebra source) where

    oneLinkScaleOnRight :
      (observable : Link → ℝ) (scalar : ℝ) →
      Product.integrateOne source
        (λ fibre → observable fibre *ℝ scalar)
      ≡ Product.integrateOne source observable *ℝ scalar
    oneLinkScaleOnRight observable scalar =
      trans
        (Product.integrateCongruent source _ _
          (λ fibre → *-comm (observable fibre) scalar))
        (trans
          (Ordered.oneScale linear scalar observable)
          (*-comm scalar (Product.integrateOne source observable)))

    originalFibreIntegralCongruent :
      ∀ {n}
        (left right : Vec Pair n → ℝ) →
        (∀ pairs → left pairs ≡ right pairs) →
        ∀ blocks →
        actualAllPairsFibreIntegral left blocks
        ≡ actualAllPairsFibreIntegral right blocks
    originalFibreIntegralCongruent {n = zero}
        left right pointwise [] = pointwise []
    originalFibreIntegralCongruent {n = suc n}
        left right pointwise (block ∷ blocks) =
      Product.integrateCongruent source _ _
        (λ fibre →
          originalFibreIntegralCongruent
            (λ tail →
              left (pairFromCoarseAndFibre block fibre ∷ tail))
            (λ tail →
              right (pairFromCoarseAndFibre block fibre ∷ tail))
            (λ tail →
              pointwise
                (pairFromCoarseAndFibre block fibre ∷ tail))
            blocks)

    originalFibreIntegralPullsCoarseObservable :
      ∀ {n}
        (weight : Vec Pair n → ℝ)
        (observable : Vec Link n → ℝ)
        (blocks : Vec Link n) →
      actualAllPairsFibreIntegral
        (λ pairs →
          weight pairs
            *ℝ observable (actualPairBlockVector pairs))
        blocks
      ≡
      actualAllPairsFibreIntegral weight blocks
        *ℝ observable blocks
    originalFibreIntegralPullsCoarseObservable
        {n = zero} weight observable [] = refl
    originalFibreIntegralPullsCoarseObservable
        {n = suc n} weight observable (block ∷ blocks) =
      let
        originalHeadWeight :
          Link → Vec Pair n → ℝ
        originalHeadWeight fibre tail =
          weight (pairFromCoarseAndFibre block fibre ∷ tail)

        -- The original group cancellation is EXACT, not a heuristic
        -- replacement of the noncommutative link product.
        originalHeadObservable :
          Link → Vec Pair n → ℝ
        originalHeadObservable fibre tail =
          observable
            (actualPairBlock
              (pairFromCoarseAndFibre block fibre)
              ∷ actualPairBlockVector tail)

        selectedHeadObservable :
          Vec Pair n → ℝ
        selectedHeadObservable tail =
          observable (block ∷ actualPairBlockVector tail)

        integratedPointwise :
          ∀ fibre →
          actualAllPairsFibreIntegral
            (λ tail →
              originalHeadWeight fibre tail
                *ℝ originalHeadObservable fibre tail)
            blocks
          ≡
          actualAllPairsFibreIntegral
            (originalHeadWeight fibre)
            blocks *ℝ observable (block ∷ blocks)
        integratedPointwise fibre =
          trans
            (originalFibreIntegralCongruent
              (λ tail →
                originalHeadWeight fibre tail
                  *ℝ originalHeadObservable fibre tail)
              (λ tail →
                originalHeadWeight fibre tail
                  *ℝ selectedHeadObservable tail)
              (λ tail →
                cong
                  (λ value →
                    originalHeadWeight fibre tail
                      *ℝ observable (value ∷ actualPairBlockVector tail))
                  (selectedBlockAfterPairReparam block fibre))
              blocks)
            (originalFibreIntegralPullsCoarseObservable
              (originalHeadWeight fibre)
              (λ rest → observable (block ∷ rest))
              blocks)
      in
      trans
        (Product.integrateCongruent source _ _
          integratedPointwise)
        (oneLinkScaleOnRight
          (λ fibre →
            actualAllPairsFibreIntegral
              (originalHeadWeight fibre) blocks)
          (observable (block ∷ blocks)))

    -- The ALL-pair WEIGHTED effective density theorem. Unweighted
    -- path Haar is a corollary, but the actual Wilson Gibbs density
    -- is NOT assumed to be constant or independent of spectators.
    originalAllPairsWeightedHaarDisintegration :
      ∀ {n}
        (weight : Vec Pair n → ℝ)
        (observable : Vec Link n → ℝ) →
      finePairsIntegral
        (λ pairs →
          weight pairs *ℝ observable (actualPairBlockVector pairs))
      ≡ actualAllPairsWeightedCoarseNumerator weight observable
    originalAllPairsWeightedHaarDisintegration {n = n}
        weight observable =
      trans
        (originalAllPairsGeneralWeightedChange {n = n} _)
        (trans
          (originalInterleavedIntegralIsCoarseFibre {n = n} _)
          (IntegralCongruence.productIntegralCongruent {n = n} source _ _
            (originalFibreIntegralPullsCoarseObservable
              weight observable)))

    -- The selected original 64 coarse-link/896 spectator arities:
    -- arbitrary fine Gibbs weight can couple all 128 block-selected
    -- fine links and all 896 spectators. The spectators are INTEGRATED,
    -- not silently dropped as in an invalid bare-Wilson argument.
    originalSelected64Pair896SpectatorEffectiveDensity :
      (fineWeight : Vec Pair 64 → Vec Link 896 → ℝ) →
      Vec Link 64 → ℝ
    originalSelected64Pair896SpectatorEffectiveDensity fineWeight =
      originalAllPairsEffectiveDensity
        (λ pairs →
          Product.productIntegral source
            (λ spectators → fineWeight pairs spectators))

    selected64Pair896SpectatorWeightedDisintegration :
      (fineWeight : Vec Pair 64 → Vec Link 896 → ℝ)
      (coarseObservable : Vec Link 64 → ℝ) →
      finePairsIntegral
        (λ pairs →
          Product.productIntegral source
            (λ spectators → fineWeight pairs spectators)
            *ℝ coarseObservable (actualPairBlockVector pairs))
      ≡
      Product.productIntegral source
        (λ blocks →
          originalSelected64Pair896SpectatorEffectiveDensity
            fineWeight blocks *ℝ coarseObservable blocks)
    selected64Pair896SpectatorWeightedDisintegration
        fineWeight observable =
      originalAllPairsWeightedHaarDisintegration
        (λ pairs →
          Product.productIntegral source
            (λ spectators → fineWeight pairs spectators))
        observable


-- Preserve the original SU(N) API as a specialization.
module _
    {Matrix Complex : Set} {N : Nat}
    (theory : SUN.CertifiedSUNMatrixTheory N Matrix Complex)
    (source : Product.OneLinkProductHaar
      (SUN.SUNMatrixElement theory))
    (bilateral : Bilateral.OneLinkSUNBilateralHaar theory source)
  where

  open GroupFibre (SUN.sunMatrixGroup theory) source
    (Bilateral.sunAsGroupBilateral theory source bilateral) public


------------------------------------------------------------------------
-- Domain-correct version of the original F18/F19 weighted axial change.
-- Every intermediate integrand is admitted to the SAME normalized Haar.
-- Continuous functions on finite compact products supply these witnesses.
-- No total positive functional or total limit enters this construction.
------------------------------------------------------------------------
module AdmittedFibre
    {Carrier : Set}
    (groupHere : Core.Group Carrier)
    (haar : Analytic.NormalizedHaarTheory groupHere)
  where

  private
    module H = Product.AdmittedHaarProduct haar

  admittedTailHolonomy : ∀ {n} → Vec Carrier n → Carrier
  admittedTailHolonomy [] = Core.identity groupHere
  admittedTailHolonomy (x ∷ xs) = Core.multiply groupHere x (admittedTailHolonomy xs)

  reopen : ∀ {n} → Vec Carrier (suc n) → Vec Carrier (suc n)
  reopen (w ∷ tail) =
    Core.multiply groupHere w (Core.inverse groupHere (admittedTailHolonomy tail)) ∷ tail

  reopenedBlock : ∀ {n} (w : Carrier) (tail : Vec Carrier n) →
    admittedTailHolonomy (reopen (w ∷ tail)) ≡ w
  reopenedBlock w tail =
    trans (Core.multiplyAssociative groupHere w
      (Core.inverse groupHere (admittedTailHolonomy tail)) (admittedTailHolonomy tail))
      (trans (cong (Core.multiply groupHere w)
        (Core.inverseLeft groupHere (admittedTailHolonomy tail)))
        (Core.identityRight groupHere w))

  admittedAxialChange :
    H.OneExtensional → H.OneSwap → H.OneBilateral →
    ∀ n (f rotated translated g : Vec Carrier (suc n) → ℝ)
      (pf : H.ProductAdmitted (suc n) f)
      (pr : H.ProductAdmitted (suc n) rotated)
      (pt : H.ProductAdmitted (suc n) translated)
      (pg : H.ProductAdmitted (suc n) g) →
    H.PermutationAdmission (H.moveLastFirst n) f pf rotated pr →
    (∀ v → translated v ≡ rotated
      (H.finalRightTranslate n (λ tail → Core.inverse groupHere (admittedTailHolonomy tail)) v)) →
    H.PermutationAdmission (H.moveFirstLast n) translated pt g pg →
    H.admittedIntegral (suc n) g pg ≡ H.admittedIntegral (suc n) f pf
  admittedAxialChange ext swap bilateral n f rotated translated g pf pr pt pg
      first middle last =
    trans (H.admittedPermutationInvariant ext swap last)
      (trans (H.admittedFinalRightInvariant ext bilateral n
        (λ tail → Core.inverse groupHere (admittedTailHolonomy tail))
        rotated translated pr pt middle)
        (H.admittedPermutationInvariant ext swap first))

  admittedAxialChangeIsOriginal :
    ∀ n (f rotated translated g : Vec Carrier (suc n) → ℝ)
      (pf : H.ProductAdmitted (suc n) f)
      (pr : H.ProductAdmitted (suc n) rotated)
      (pt : H.ProductAdmitted (suc n) translated)
      (pg : H.ProductAdmitted (suc n) g) →
    H.PermutationAdmission (H.moveLastFirst n) f pf rotated pr →
    (∀ v → translated v ≡ rotated
      (H.finalRightTranslate n (λ tail → Core.inverse groupHere (admittedTailHolonomy tail)) v)) →
    H.PermutationAdmission (H.moveFirstLast n) translated pt g pg →
    ∀ v → g v ≡ f (reopen v)
  admittedAxialChangeIsOriginal n f rotated translated g pf pr pt pg
      first middle last (w ∷ tail) =
    let r = λ t → Core.inverse groupHere (admittedTailHolonomy t)
        moved = H.snoc tail w
        shifted = H.snoc tail (Core.multiply groupHere w (r tail))
    in trans (H.admittedPermutationPointwise last (w ∷ tail))
      (trans (cong translated (H.moveFirstLastSnoc n w tail))
        (trans (middle moved)
          (trans (cong rotated (H.finalRightTranslateSnoc n r tail w))
            (trans (H.admittedPermutationPointwise first shifted)
              (cong f (H.moveLastFirstSnoc n tail
                (Core.multiply groupHere w (r tail))))))))

  -- Literal disjoint-pair reparametrization with an arbitrary interacting
  -- suffix (including the entire 896 spectators). For fixed v, translation
  -- of u changes only the first coordinate; the full suffix integral
  -- stays inside the function being translated.
  reopenHeadPair : ∀ {n} → Vec Carrier (suc (suc n)) → Vec Carrier (suc (suc n))
  reopenHeadPair (w ∷ v ∷ xs) =
    Core.multiply groupHere w (Core.inverse groupHere v) ∷ v ∷ xs

  admittedHeadPairChange :
    H.OneExtensional → H.OneSwap → H.OneBilateral →
    ∀ n (f g rotated shifted : Vec Carrier (suc (suc n)) → ℝ)
      (pf : H.ProductAdmitted (suc (suc n)) f)
      (pg : H.ProductAdmitted (suc (suc n)) g)
      (pr : H.ProductAdmitted (suc (suc n)) rotated)
      (ps : H.ProductAdmitted (suc (suc n)) shifted) →
    (∀ u v xs → rotated (v ∷ u ∷ xs) ≡ f (u ∷ v ∷ xs)) →
    (∀ w v xs → shifted (v ∷ w ∷ xs) ≡
      rotated (v ∷ Core.multiply groupHere w (Core.inverse groupHere v) ∷ xs)) →
    (∀ w v xs → g (w ∷ v ∷ xs) ≡ shifted (v ∷ w ∷ xs)) →
    H.admittedIntegral (suc (suc n)) g pg ≡
      H.admittedIntegral (suc (suc n)) f pf
  admittedHeadPairChange ext swap bilateral n f g rotated shifted
      pf pg pr ps first middle last =
    trans (H.admittedSwapHead ext swap n g shifted pg ps last)
      (trans
        (ext _ _ (snd ps) (snd pr) (λ v →
          H.admittedGaugeVectorInvariant bilateral (suc n)
            (Core.identity groupHere ∷ identityVector n)
            (Core.inverse groupHere v ∷ identityVector n)
            (λ xs → rotated (v ∷ xs)) (λ xs → shifted (v ∷ xs))
            (fst pr v) (fst ps v)
            (λ { (w ∷ xs) → trans (middle w v xs)
              (cong (λ ys → rotated (v ∷ ys))
                (sym (cong₂ _∷_
                  (cong (λ u → Core.multiply groupHere u (Core.inverse groupHere v))
                    (Core.identityLeft groupHere w))
                  (identityVectorActs n xs)))) })))
        (H.admittedSwapHead ext swap n rotated f pr pf
          (λ v u xs → first u v xs)))
    where
      identityVector : (k : Nat) → Vec Carrier k
      identityVector zero = []
      identityVector (suc k) = Core.identity groupHere ∷ identityVector k

      identityVectorActs : ∀ k (xs : Vec Carrier k) →
        H.translateVector (identityVector k) (identityVector k) xs ≡ xs
      identityVectorActs zero [] = refl
      identityVectorActs (suc k) (x ∷ xs) =
        cong₂ _∷_
          (trans (cong (λ y → Core.multiply groupHere y (Core.identity groupHere))
            (Core.identityLeft groupHere x)) (Core.identityRight groupHere x))
          (identityVectorActs k xs)


  pairSpectatorCount : Nat → Nat → Nat
  pairSpectatorCount zero spectators = spectators
  pairSpectatorCount (suc count) spectators = suc (suc (pairSpectatorCount count spectators))

  reopenAllPairs :
    ∀ count spectators → Vec Carrier (pairSpectatorCount count spectators) →
    Vec Carrier (pairSpectatorCount count spectators)
  reopenAllPairs zero spectators xs = xs
  reopenAllPairs (suc count) spectators (w ∷ v ∷ xs) =
    Core.multiply groupHere w (Core.inverse groupHere v) ∷ v ∷
      reopenAllPairs count spectators xs

  -- Witnesses of the finite change of variables, NOT an integral-equality
  -- premise. At a pair step the intermediate functions are the actual
  -- continuous pullbacks under two swaps and right translation.
  data PairAdmission (spectators : Nat) :
    ∀ count (f : Vec Carrier (pairSpectatorCount count spectators) → ℝ)
      (pf : H.ProductAdmitted (pairSpectatorCount count spectators) f)
      (g : Vec Carrier (pairSpectatorCount count spectators) → ℝ)
      (pg : H.ProductAdmitted (pairSpectatorCount count spectators) g) → Set where
    noPairs : ∀ {f g pf pg} → (∀ xs → g xs ≡ f xs) →
      PairAdmission spectators zero f pf g pg
    oneMorePair :
      ∀ {count} {f g h rotated shifted :
        Vec Carrier (pairSpectatorCount (suc count) spectators) → ℝ}
      {pf : H.ProductAdmitted (pairSpectatorCount (suc count) spectators) f}
      {pg : H.ProductAdmitted (pairSpectatorCount (suc count) spectators) g}
      {ph : H.ProductAdmitted (pairSpectatorCount (suc count) spectators) h}
      {pr : H.ProductAdmitted (pairSpectatorCount (suc count) spectators) rotated}
      {ps : H.ProductAdmitted (pairSpectatorCount (suc count) spectators) shifted} →
      (∀ u v xs → rotated (v ∷ u ∷ xs) ≡ f (u ∷ v ∷ xs)) →
      (∀ w v xs → shifted (v ∷ w ∷ xs) ≡
        rotated (v ∷ Core.multiply groupHere w (Core.inverse groupHere v) ∷ xs)) →
      (∀ w v xs → h (w ∷ v ∷ xs) ≡ shifted (v ∷ w ∷ xs)) →
      (∀ w v → PairAdmission spectators count
        (λ xs → h (w ∷ v ∷ xs)) (fst (fst ph w) v)
        (λ xs → g (w ∷ v ∷ xs)) (fst (fst pg w) v)) →
      PairAdmission spectators (suc count) f pf g pg

  allPairsPointwise :
    ∀ {spectators count f pf g pg} →
    PairAdmission spectators count f pf g pg →
    ∀ xs → g xs ≡ f (reopenAllPairs count spectators xs)
  allPairsPointwise (noPairs eq) xs = eq xs
  allPairsPointwise (oneMorePair first middle last rest) (w ∷ v ∷ xs) =
    trans (allPairsPointwise (rest w v) xs)
      (trans (last w v _)
        (trans (middle w v _) (first (Core.multiply groupHere w (Core.inverse groupHere v)) v _)))

  admittedAllPairsChange :
    H.OneExtensional → H.OneSwap → H.OneBilateral →
    ∀ {spectators count f pf g pg} →
    PairAdmission spectators count f pf g pg →
    H.admittedIntegral (pairSpectatorCount count spectators) g pg ≡
      H.admittedIntegral (pairSpectatorCount count spectators) f pf
  admittedAllPairsChange ext swap bilateral (noPairs eq) =
    H.admittedCongruent ext _ _ _ _ _ eq
  admittedAllPairsChange ext swap bilateral
      (oneMorePair {count = count} {f = f} {g = g} {h = h}
        {rotated = rotated} {shifted = shifted} {pf = pf} {pg = pg}
        {ph = ph} {pr = pr} {ps = ps} first middle last rest) =
    trans
      (ext _ _ (snd pg) (snd ph) (λ w →
        ext _ _ (snd (fst pg w)) (snd (fst ph w)) (λ v →
          admittedAllPairsChange ext swap bilateral (rest w v))))
      (admittedHeadPairChange ext swap bilateral _ f h rotated shifted
        pf ph pr ps first middle last)

  -- Concrete F19 arity: 64 original ordered products, 64 fibre links,
  -- 896 ORIGINAL spectators. The tail coordinates are not averaged away.
  admitted64Pair896SpectatorChange :
    H.OneExtensional → H.OneSwap → H.OneBilateral →
    ∀ {f pf g pg} → PairAdmission 896 64 f pf g pg →
    H.admittedIntegral 1024 g pg ≡ H.admittedIntegral 1024 f pf
  admitted64Pair896SpectatorChange ext swap bilateral =
    admittedAllPairsChange ext swap bilateral
      {spectators = 896} {count = 64}


  -- Coarse-first order expressed on the original flattened pair vector.
  -- A prefix move is the same adjacent-swap induction as moveFirstLast,
  -- but retains an untouched suffix, including all spectators.
  moveHeadAcross : ∀ prefix suffix → Product.LinkPermutation (suc (prefix + suffix))
  moveHeadAcross zero suffix = Product.identity
  moveHeadAcross (suc prefix) suffix =
    Product.compose (Product.fixHead (moveHeadAcross prefix suffix)) Product.swapHead

  prefixMove :
    ∀ {prefix suffix} (before : Vec Carrier prefix) (x : Carrier)
      (after : Vec Carrier suffix) → Vec Carrier (suc (prefix + suffix))
  prefixMove [] x after = x ∷ after
  prefixMove (y ∷ ys) x after = y ∷ prefixMove ys x after

  appendVector : ∀ {m n} → Vec Carrier m → Vec Carrier n → Vec Carrier (m + n)
  appendVector [] ys = ys
  appendVector (x ∷ xs) ys = x ∷ appendVector xs ys

  moveHeadAcrossCorrect :
    ∀ {prefix suffix} (before : Vec Carrier prefix) x (after : Vec Carrier suffix) →
    Product.permuteLinks (moveHeadAcross prefix suffix)
      (x ∷ appendVector before after) ≡ prefixMove before x after
  moveHeadAcrossCorrect [] x after = refl
  moveHeadAcrossCorrect (y ∷ ys) x after =
    cong (y ∷_) (moveHeadAcrossCorrect ys x after)

  -- Adjacent transposition at a specified prefix; suffix untouched.
  swapAt : ∀ i rest → Product.LinkPermutation (i + suc (suc rest))
  swapAt zero rest = Product.swapHead
  swapAt (suc i) rest = Product.fixHead (swapAt i rest)


  boundedSwapAt : (size index : Nat) → Product.LinkPermutation size
  boundedSwapAt zero index = Product.identity
  boundedSwapAt (suc zero) index = Product.identity
  boundedSwapAt (suc (suc rest)) zero = Product.swapHead
  boundedSwapAt (suc (suc rest)) (suc index) =
    Product.fixHead (boundedSwapAt (suc rest) index)

  bubbleLeft : (size position steps : Nat) → Product.LinkPermutation size
  bubbleLeft size zero steps = Product.identity
  bubbleLeft size (suc position) zero = Product.identity
  bubbleLeft size (suc position) (suc steps) =
    Product.compose (bubbleLeft size position steps) (boundedSwapAt size position)

  -- Process the next coarse coordinate at slot 2i, moving it left i
  -- times; all earlier coarse slots and all spectators remain fixed.
  coarseFirstLoop : (size remaining next : Nat) → Product.LinkPermutation size
  coarseFirstLoop size zero next = Product.identity
  coarseFirstLoop size (suc remaining) next =
    Product.compose (coarseFirstLoop size remaining (suc next))
      (bubbleLeft size (next + next) next)

  coarseFirst64 : Product.LinkPermutation 1024
  coarseFirst64 = coarseFirstLoop 1024 63 1

  -- Witnessed iterated marginal, using exactly the original admitted
  -- product integral and its slices. Admission of the resulting
  -- marginal is explicit, e.g. by compact continuous parameterization.
  prefixMarginal :
    ∀ prefix suffix (f : Vec Carrier (prefix + suffix) → ℝ) →
    H.ProductAdmitted (prefix + suffix) f → Vec Carrier prefix → ℝ
  prefixMarginal zero suffix f pf [] = H.admittedIntegral suffix f pf
  prefixMarginal (suc prefix) suffix f pf (x ∷ xs) =
    prefixMarginal prefix suffix (λ v → f (x ∷ v)) (fst pf x) xs

  admittedPrefixMarginalIntegral :
    H.OneExtensional →
    ∀ prefix suffix (f : Vec Carrier (prefix + suffix) → ℝ)
      (pf : H.ProductAdmitted (prefix + suffix) f)
      (marginal : Vec Carrier prefix → ℝ)
      (pm : H.ProductAdmitted prefix marginal) →
    (∀ prefixValues → marginal prefixValues ≡ prefixMarginal prefix suffix f pf prefixValues) →
    H.admittedIntegral prefix marginal pm ≡ H.admittedIntegral (prefix + suffix) f pf
  admittedPrefixMarginalIntegral ext zero suffix f pf marginal pm eq = eq []
  admittedPrefixMarginalIntegral ext (suc prefix) suffix f pf marginal pm eq =
    ext _ _ (snd pm) (snd pf) (λ x →
      admittedPrefixMarginalIntegral ext prefix suffix
        (λ v → f (x ∷ v)) (fst pf x)
        (λ xs → marginal (x ∷ xs)) (fst pm x) (λ xs → eq (x ∷ xs)))


  sliceAdmission :
    ∀ prefix suffix (f : Vec Carrier (prefix + suffix) → ℝ)
      (pf : H.ProductAdmitted (prefix + suffix) f)
      (xs : Vec Carrier prefix) →
    H.ProductAdmitted suffix (λ ys → f (appendVector xs ys))
  sliceAdmission zero suffix f pf [] = pf
  sliceAdmission (suc prefix) suffix f pf (x ∷ xs) =
    sliceAdmission prefix suffix (λ v → f (x ∷ v)) (fst pf x) xs

  prefixMarginalIsSlice :
    ∀ prefix suffix (f : Vec Carrier (prefix + suffix) → ℝ)
      (pf : H.ProductAdmitted (prefix + suffix) f) xs →
    prefixMarginal prefix suffix f pf xs ≡
      H.admittedIntegral suffix (λ ys → f (appendVector xs ys))
        (sliceAdmission prefix suffix f pf xs)
  prefixMarginalIsSlice zero suffix f pf [] = refl
  prefixMarginalIsSlice (suc prefix) suffix f pf (x ∷ xs) =
    prefixMarginalIsSlice prefix suffix (λ v → f (x ∷ v)) (fst pf x) xs

  -- Separation ONLY after the actual boundary/half factorization.
  -- This is the elementary admitted Fubini square used in site RP;
  -- it is not an assumption of independence for a full interacting law.
  admittedSeparatedProduct :
    H.OneExtensional → H.OneScale →
    ∀ prefix suffix (left : Vec Carrier prefix → ℝ)
      (right : Vec Carrier suffix → ℝ)
      (joined : Vec Carrier (prefix + suffix) → ℝ)
      (pl : H.ProductAdmitted prefix left)
      (pr : H.ProductAdmitted suffix right)
      (pj : H.ProductAdmitted (prefix + suffix) joined)
      (outer : H.ProductAdmitted prefix (λ xs → left xs *ℝ H.admittedIntegral suffix right pr)) →
    (∀ xs ys → joined (appendVector xs ys) ≡ left xs *ℝ right ys) →
    H.admittedIntegral (prefix + suffix) joined pj ≡
      H.admittedIntegral prefix left pl *ℝ H.admittedIntegral suffix right pr
  admittedSeparatedProduct ext scale prefix suffix left right joined pl pr pj outer eq =
    trans
      (sym (admittedPrefixMarginalIntegral ext prefix suffix joined pj
        (λ xs → left xs *ℝ H.admittedIntegral suffix right pr) outer
        (λ xs → sym (trans (prefixMarginalIsSlice prefix suffix joined pj xs)
          (H.admittedScale scale suffix (left xs) right
            (λ ys → joined (appendVector xs ys)) pr
            (sliceAdmission prefix suffix joined pj xs) (eq xs))))))
      commuteProduct
    where
      commuteProduct :
        H.admittedIntegral prefix (λ xs → left xs *ℝ H.admittedIntegral suffix right pr) outer
        ≡ H.admittedIntegral prefix left pl *ℝ H.admittedIntegral suffix right pr
      commuteProduct =
        trans
          (H.admittedScale scale prefix (H.admittedIntegral suffix right pr) left
            (λ xs → left xs *ℝ H.admittedIntegral suffix right pr) pl outer
            (λ xs → *-comm (left xs) (H.admittedIntegral suffix right pr)))
          (*-comm (H.admittedIntegral suffix right pr) (H.admittedIntegral prefix left pl))


  takePrefix : ∀ prefix {suffix} → Vec Carrier (prefix + suffix) → Vec Carrier prefix
  takePrefix zero v = []
  takePrefix (suc prefix) (x ∷ xs) = x ∷ takePrefix prefix xs

  dropPrefix : ∀ prefix {suffix} → Vec Carrier (prefix + suffix) → Vec Carrier suffix
  dropPrefix zero v = v
  dropPrefix (suc prefix) (x ∷ xs) = dropPrefix prefix xs

  takeAppend : ∀ {prefix suffix} (xs : Vec Carrier prefix) (ys : Vec Carrier suffix) →
    takePrefix prefix (appendVector xs ys) ≡ xs
  takeAppend [] ys = refl
  takeAppend (x ∷ xs) ys = cong (x ∷_) (takeAppend xs ys)

  dropAppend : ∀ {prefix suffix} (xs : Vec Carrier prefix) (ys : Vec Carrier suffix) →
    dropPrefix prefix (appendVector xs ys) ≡ ys
  dropAppend [] ys = refl
  dropAppend (x ∷ xs) ys = dropAppend xs ys

  halfProduct : ∀ m → (Vec Carrier m → ℝ) → (Vec Carrier m → ℝ) →
    Vec Carrier (m + m) → ℝ
  halfProduct m p q v = p (takePrefix m v) *ℝ q (dropPrefix m v)

  halfProductIntegral :
    H.OneExtensional → H.OneScale →
    ∀ m (p q : Vec Carrier m → ℝ)
      (pp : H.ProductAdmitted m p) (pq : H.ProductAdmitted m q)
      (joined : H.ProductAdmitted (m + m) (halfProduct m p q))
      (outer : H.ProductAdmitted m (λ x → p x *ℝ H.admittedIntegral m q pq)) →
    H.admittedIntegral (m + m) (halfProduct m p q) joined ≡
      H.admittedIntegral m p pp *ℝ H.admittedIntegral m q pq
  halfProductIntegral ext scale m p q pp pq joined outer =
    admittedSeparatedProduct ext scale m m p q (halfProduct m p q)
      pp pq joined outer (λ x y →
        cong₂ _*ℝ_ (cong p (takeAppend x y)) (cong q (dropAppend x y)))

  -- Real and imaginary components of the literal conjugated product
  -- of the weighted half-amplitudes p+i q, at fixed boundary links.
  -- Every component is admitted, rather than extending Haar to all tests.
  complexHalfReal : ∀ m → (Vec Carrier m → ℝ) → (Vec Carrier m → ℝ) →
    Vec Carrier (m + m) → ℝ
  complexHalfReal m p q v = halfProduct m p p v +ℝ halfProduct m q q v

  complexHalfImag : ∀ m → (Vec Carrier m → ℝ) → (Vec Carrier m → ℝ) →
    Vec Carrier (m + m) → ℝ
  complexHalfImag m p q v = halfProduct m p q v -ℝ halfProduct m q p v

  admittedComplexHalfRealValue :
    H.OneExtensional → H.OneScale → H.OneAdd →
    ∀ m (p q : Vec Carrier m → ℝ)
      (pp : H.ProductAdmitted m p) (pq : H.ProductAdmitted m q)
      (p2 : H.ProductAdmitted (m + m) (halfProduct m p p))
      (q2 : H.ProductAdmitted (m + m) (halfProduct m q q))
      (pr : H.ProductAdmitted (m + m) (complexHalfReal m p q))
      (outerP : H.ProductAdmitted m (λ x → p x *ℝ H.admittedIntegral m p pp))
      (outerQ : H.ProductAdmitted m (λ x → q x *ℝ H.admittedIntegral m q pq)) →
    H.admittedIntegral (m + m) (complexHalfReal m p q) pr ≡
      Concrete.C.normSqC (Concrete.C.complex
        (H.admittedIntegral m p pp) (H.admittedIntegral m q pq))
  admittedComplexHalfRealValue ext scale add m p q pp pq p2 q2 pr outerP outerQ =
    trans (H.admittedAdd add (m + m) _ _ _ p2 q2 pr (λ _ → refl))
      (cong₂ _+ℝ_
        (halfProductIntegral ext scale m p p pp pp p2 outerP)
        (halfProductIntegral ext scale m q q pq pq q2 outerQ))

  admittedComplexHalfRealPositive :
    H.OneExtensional → H.OneScale → H.OneAdd →
    ∀ m (p q : Vec Carrier m → ℝ)
      (pp : H.ProductAdmitted m p) (pq : H.ProductAdmitted m q)
      (p2 : H.ProductAdmitted (m + m) (halfProduct m p p))
      (q2 : H.ProductAdmitted (m + m) (halfProduct m q q))
      (pr : H.ProductAdmitted (m + m) (complexHalfReal m p q))
      (outerP : H.ProductAdmitted m (λ x → p x *ℝ H.admittedIntegral m p pp))
      (outerQ : H.ProductAdmitted m (λ x → q x *ℝ H.admittedIntegral m q pq)) →
    0ℝ ≤ℝ H.admittedIntegral (m + m) (complexHalfReal m p q) pr
  admittedComplexHalfRealPositive ext scale add m p q pp pq p2 q2 pr outerP outerQ =
    subst (λ a → 0ℝ ≤ℝ a)
      (sym (admittedComplexHalfRealValue ext scale add m p q pp pq p2 q2 pr outerP outerQ))
      (Concrete.normSqNonnegative (Concrete.C.complex
        (H.admittedIntegral m p pp) (H.admittedIntegral m q pq)))

  admittedComplexHalfImagZero :
    H.OneExtensional → H.OneScale → H.OneAdd →
    ∀ m (p q : Vec Carrier m → ℝ)
      (pp : H.ProductAdmitted m p) (pq : H.ProductAdmitted m q)
      (crossPQ : H.ProductAdmitted (m + m) (halfProduct m p q))
      (crossQP : H.ProductAdmitted (m + m) (halfProduct m q p))
      (pi : H.ProductAdmitted (m + m) (complexHalfImag m p q))
      (outerPQ : H.ProductAdmitted m (λ x → p x *ℝ H.admittedIntegral m q pq))
      (outerQP : H.ProductAdmitted m (λ x → q x *ℝ H.admittedIntegral m p pp)) →
    H.admittedIntegral (m + m) (complexHalfImag m p q) pi ≡ 0ℝ
  admittedComplexHalfImagZero ext scale add m p q pp pq crossPQ crossQP pi outerPQ outerQP =
    let a = H.admittedIntegral (m + m) (complexHalfImag m p q) pi
        b = H.admittedIntegral (m + m) (halfProduct m q p) crossQP
        c = H.admittedIntegral (m + m) (halfProduct m p q) crossPQ
        sumEq = sym (H.admittedAdd add (m + m) _ _ _ pi crossQP crossPQ
          (λ v → sym (subAddCancel (halfProduct m p q v) (halfProduct m q p v))))
        cb = trans (halfProductIntegral ext scale m p q pp pq crossPQ outerPQ)
          (trans (*-comm (H.admittedIntegral m p pp) (H.admittedIntegral m q pq))
            (sym (halfProductIntegral ext scale m q p pq pp crossQP outerQP)))
    in trans (sym (addSubCancel a b))
      (trans (cong (λ v → v -ℝ b) (trans sumEq cb)) (subSelf b))

  -- The actual site-plane outer boundary weight is nonnegative.
  -- Given the already evaluated half integrals, this is the literal
  -- nonnegative boundary integral, prior to division by the partition.
  admittedBoundaryNormSqPositive :
    H.OneNonnegative →
    ∀ count (boundaryWeight realAmplitude imagAmplitude : Vec Carrier count → ℝ)
      (proof : H.ProductAdmitted count (λ v → boundaryWeight v *ℝ
        Concrete.C.normSqC (Concrete.C.complex (realAmplitude v) (imagAmplitude v)))) →
    (∀ v → 0ℝ ≤ℝ boundaryWeight v) →
    0ℝ ≤ℝ H.admittedIntegral count _ proof
  admittedBoundaryNormSqPositive positive count boundaryWeight realAmplitude imagAmplitude proof nn =
    H.admittedNonnegative positive count _ proof (λ v →
      mulNonnegative (nn v)
        (Concrete.normSqNonnegative (Concrete.C.complex (realAmplitude v) (imagAmplitude v))))
