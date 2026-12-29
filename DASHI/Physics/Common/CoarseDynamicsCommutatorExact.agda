module DASHI.Physics.Common.CoarseDynamicsCommutatorExact where

import DASHI.Core.AttributedSourceCore as Source

------------------------------------------------------------------------
-- PRIMARY SOURCES / CONTEXT
--
-- Tosio Kato and Gustavo Ponce,
-- "Commutator Estimates and the Euler and Navier--Stokes Equations",
-- Communications on Pure and Applied Mathematics 41 (1988), 891--907.
-- DOI: 10.1002/cpa.3160410704.
--
-- Volker Bach, Thomas Chen, Jurg Frohlich and Israel Michael Sigal,
-- "Smooth Feshbach Map and Operator-Theoretic Renormalization Group
-- Methods", Journal of Functional Analysis 203 (2003), 44--92.
-- DOI: 10.1016/S0022-1236(03)00057-0.
--
-- DASHI CONTRIBUTION
--
-- Package the exact-versus-defective commuting square used throughout the
-- repository:
--
--   observe (fineStep x)
--     = applyResidual (residual x) (coarseStep (observe x)).
--
-- The residual can later be instantiated as a dyadic transport commutator, an
-- RG effective-action remainder, a hidden-path residue, or a coarse biological
-- observation defect.  The type alone supplies no norm estimate.
------------------------------------------------------------------------

open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; _+_)
open import Relation.Binary.PropositionalEquality using (cong; trans)

record DefectControlledSquare : Set₁ where
  constructor defectControlledSquare
  field
    FineState : Set
    CoarseState : Set
    Residual : Set
    observe : FineState → CoarseState
    fineStep : FineState → FineState
    coarseStep : CoarseState → CoarseState
    residual : FineState → Residual
    applyResidual : Residual → CoarseState → CoarseState
    neutralResidual : Residual
    neutralActs :
      (coarse : CoarseState) →
      applyResidual neutralResidual coarse ≡ coarse
    squareWithResidual :
      (fine : FineState) →
      observe (fineStep fine)
      ≡ applyResidual
          (residual fine)
          (coarseStep (observe fine))

open DefectControlledSquare public

ExactSemiconjugacy : DefectControlledSquare → Set
ExactSemiconjugacy square =
  (fine : FineState square) →
  observe square (fineStep square fine)
  ≡ coarseStep square (observe square fine)

neutralResidualImpliesExactAt :
  (square : DefectControlledSquare) →
  (fine : FineState square) →
  residual square fine ≡ neutralResidual square →
  observe square (fineStep square fine)
  ≡ coarseStep square (observe square fine)
neutralResidualImpliesExactAt square fine residualNeutral =
  trans
    (squareWithResidual square fine)
    (trans
      (cong
        (λ selected →
          applyResidual square selected
            (coarseStep square (observe square fine)))
        residualNeutral)
      (neutralActs square
        (coarseStep square (observe square fine))))

allResidualsNeutralImpliesExact :
  (square : DefectControlledSquare) →
  ((fine : FineState square) →
    residual square fine ≡ neutralResidual square) →
  ExactSemiconjugacy square
allResidualsNeutralImpliesExact square residualsNeutral fine =
  neutralResidualImpliesExactAt
    square fine (residualsNeutral fine)

------------------------------------------------------------------------
-- Complete additive rational witness: the hidden coordinate is exactly the
-- defect between evolve-then-observe and observe-then-evolve.
------------------------------------------------------------------------

rationalObserve : ℚ × ℚ → ℚ
rationalObserve = proj₁

rationalFineStep : ℚ × ℚ → ℚ × ℚ
rationalFineStep state =
  (proj₁ state + proj₂ state) , proj₂ state

rationalCoarseStep : ℚ → ℚ
rationalCoarseStep value = value

rationalResidual : ℚ × ℚ → ℚ
rationalResidual = proj₂

rationalApplyResidual : ℚ → ℚ → ℚ
rationalApplyResidual residualValue coarse = coarse + residualValue

rationalNeutralActs :
  (coarse : ℚ) →
  rationalApplyResidual 0ℚ coarse ≡ coarse
rationalNeutralActs coarse = refl

rationalSquareWithResidual :
  (state : ℚ × ℚ) →
  rationalObserve (rationalFineStep state)
  ≡ rationalApplyResidual
      (rationalResidual state)
      (rationalCoarseStep (rationalObserve state))
rationalSquareWithResidual state = refl

canonicalRationalDefectSquare : DefectControlledSquare
canonicalRationalDefectSquare =
  defectControlledSquare
    (ℚ × ℚ)
    ℚ
    ℚ
    rationalObserve
    rationalFineStep
    rationalCoarseStep
    rationalResidual
    rationalApplyResidual
    0ℚ
    rationalNeutralActs
    rationalSquareWithResidual

zeroHiddenCoordinateCommutes :
  (visible : ℚ) →
  observe canonicalRationalDefectSquare
    (fineStep canonicalRationalDefectSquare (visible , 0ℚ))
  ≡ coarseStep canonicalRationalDefectSquare
      (observe canonicalRationalDefectSquare (visible , 0ℚ))
zeroHiddenCoordinateCommutes visible =
  neutralResidualImpliesExactAt
    canonicalRationalDefectSquare
    (visible , 0ℚ)
    refl


-- A concrete conservative finite-volume seam. The balanced equality
-- retains signed transfer without using truncated Nat subtraction in
-- the proof. The shared face must be the SAME integrated flux.
module FiniteFluxSeam where
  open import Data.Nat.Base using (ℕ; zero; suc; _∸_) renaming (_+_ to _+n_)
  open import Data.Empty using (⊥)
  import Data.Nat.Properties as N
  open import Relation.Binary.PropositionalEquality using (sym; cong₂)

  cancelLeft : ∀ f a b → f +n a ≡ f +n b → a ≡ b
  cancelLeft zero a b p = p
  cancelLeft (suc f) a b p = cancelLeft f a b (N.suc-injective p)

  exchange : ∀ a b c → a +n (b +n c) ≡ b +n (a +n c)
  exchange a b c =
    trans (sym (N.+-assoc a b c))
      (trans (cong (λ x → x +n c) (N.+-comm a b))
        (N.+-assoc b a c))

  reorder : ∀ a b c d → (a +n b) +n (c +n d) ≡ b +n ((a +n c) +n d)
  reorder a b c d =
    trans (N.+-assoc a b (c +n d))
      (trans (exchange a b (c +n d))
        (cong (λ x → b +n x) (sym (N.+-assoc a c d))))

  mergeBalance : ∀ a b a′ b′ l f r →
    a′ +n f ≡ a +n l →
    b′ +n r ≡ b +n f →
    (a′ +n b′) +n r ≡ (a +n b) +n l
  mergeBalance a b a′ b′ l f r p q =
    cancelLeft f ((a′ +n b′) +n r) ((a +n b) +n l)
      (trans (sym (reorder a′ f b′ r))
        (trans (cong₂ _+n_ p q)
          (trans (N.+-comm (a +n l) (b +n f))
            (trans (reorder b f a l)
              (cong (λ x → f +n (x +n l)) (N.+-comm b a))))))

  -- Concrete integer finite-volume counterexample. Incoming and
  -- outgoing fluxes are exact on the three admitted cell values.
  data Cell : Set where
    empty medium full : Cell

  amount : Cell → ℕ
  amount empty = 0
  amount medium = 4
  amount full = 8

  flux : Cell → ℕ
  flux empty = 0
  flux medium = 1
  flux full = 4

  step : Cell → Cell → ℕ
  step prev u = (amount u +n flux prev) ∸ flux u

  block : Cell → Cell → Cell → ℕ
  block a b c = amount a +n amount b +n amount c

  nextBlock : Cell → Cell → Cell → Cell → ℕ
  nextBlock prev a b c = step prev a +n step a b +n step b c

  sameOldMass : block medium medium medium ≡ block empty medium full
  sameOldMass = refl

  uniformNext : nextBlock medium medium medium medium ≡ 12
  uniformNext = refl

  variedNext : nextBlock medium empty medium full ≡ 9
  variedNext = refl

  differentNext :
    nextBlock medium medium medium medium ≡ nextBlock medium empty medium full →
    ⊥
  differentNext ()

  -- No deterministic mean-only step can produce both exact outcomes.
  noMassOnlyStep : (g : ℕ → ℕ) →
    (∀ a b c → g (block a b c) ≡ nextBlock medium a b c) →
    ⊥
  noMassOnlyStep g law = differentNext
    (trans (sym (law medium medium medium))
      (trans (cong g sameOldMass) (law empty medium full)))


  -- Same mass AND every permutation-invariant moment, different
  -- boundary order. A quadratic moment is not a complete flux state.
  open import Data.Nat.Base using (_*_)
  quadratic : Cell → Cell → Cell → ℕ
  quadratic a b c =
    amount a * amount a +n amount b * amount b +n amount c * amount c

  samePermutedMass : block empty medium full ≡ block full medium empty
  samePermutedMass = refl

  samePermutedQuadratic :
    quadratic empty medium full ≡ quadratic full medium empty
  samePermutedQuadratic = refl

  permutedNext : nextBlock medium full medium empty ≡ 13
  permutedNext = refl

  differentPermutedNext :
    nextBlock medium empty medium full ≡ nextBlock medium full medium empty → ⊥
  differentPermutedNext ()

  noMassQuadraticOnlyStep : (g : ℕ → ℕ → ℕ) →
    (∀ a b c → g (block a b c) (quadratic a b c) ≡ nextBlock medium a b c) →
    ⊥
  noMassQuadraticOnlyStep g law = differentPermutedNext
    (trans (sym (law empty medium full))
      (trans (cong₂ g samePermutedMass samePermutedQuadratic)
        (law full medium empty)))


-- Classical temporal finite-volume flux composition / reflux.
-- Adaptive trajectory/grid contexts: Wang, Feng, Li, Zhu (Cirrus,
-- 10.1145/3731190); Braun, Bender, Thuerey (PF-FLIP,
-- 10.1145/3730854); Balty, Duponcheel, Chatelain (VPM,
-- 10.1016/j.cma.2025.118638). These equalities do not implement their
-- full solvers. Common integrated mass/flux units are essential.
module TemporalFluxComposition where
  open import Data.Rational.Base using (_-_; _*_)
  open import Data.Rational.Tactic.RingSolver using (solve-∀)

  twoSteps : ∀ (m l r l′ r′ : ℚ) →
    ((m + l - r) + l′ - r′) ≡ m + (l + l′) - (r + r′)
  twoSteps m l r l′ r′ = solve-∀

  refluxExact : ∀ (m l r l′ r′ : ℚ) →
    (m + l - r) + (l′ - l) - (r′ - r) ≡ m + l′ - r′
  refluxExact m l r l′ r′ = solve-∀

  -- Classical affine flow-map composition and signed innovation.
  -- This is the finite algebraic seam; Cirrus's actual map
  -- advection, gradients, impulse and pressure are not inferred.
  affineCompose : ∀ (a b c d x : ℚ) →
    c * (a * x + b) + d ≡ (c * a) * x + (c * b + d)
  affineCompose a b c d x = solve-∀

  affineDelta : ∀ (a b x da db dx : ℚ) →
    (a + da) * (x + dx) + (b + db) - (a * x + b) ≡
    (a + da) * dx + da * x + db
  affineDelta a b x da db dx = solve-∀

  -- Common-denominator conservative two-child deposition. Induct
  -- across a partition with the same local distributive step.
  splitWeight : ∀ (m w v : ℚ) → m * w + m * v ≡ m * (w + v)
  splitWeight m w v = solve-∀

cirrusSource : Source.AttributedSource
cirrusSource = Source.mkDOISource
  "Mengdi Wang; Fan Feng; Junlin Li; Bo Zhu"
  "Cirrus: Adaptive Hybrid Particle-Grid Flow Maps on GPU"
  "ACM Transactions on Graphics" "2025" "10.1145/3731190"
  "https://doi.org/10.1145/3731190" Source.academicArticleSource
  "Coarse grid and fine particle trajectories/gradients; affine and flux algebra is not the Cirrus solver." Source.publicAttribution

phaseFieldFLIPSource : Source.AttributedSource
phaseFieldFLIPSource = Source.mkDOISource
  "Bernhard Braun; Jan Bender; Nils Thuerey"
  "Adaptive Phase-Field-FLIP for Very Large Scale Two-Phase Fluid Simulation"
  "ACM Transactions on Graphics" "2025" "10.1145/3730854"
  "https://doi.org/10.1145/3730854" Source.academicArticleSource
  "Consistent mass and momentum transfer and adaptive pressure; finite shared-measure deposition only." Source.publicAttribution

adaptiveVPMSource : Source.AttributedSource
adaptiveVPMSource = Source.mkDOISource
  "Pierre Balty; Matthieu Duponcheel; Philippe Chatelain"
  "An adaptive multiresolution Vortex Particle-Mesh method for the simulation of unbounded incompressible flows"
  "Computer Methods in Applied Mechanics and Engineering" "2026" "10.1016/j.cma.2025.118638"
  "https://doi.org/10.1016/j.cma.2025.118638" Source.academicArticleSource
  "Wavelet AMR and particle refinement/coarsening; classical finite conservation seams only." Source.publicAttribution


-- Classical linear shallow-water characteristics at Courant number 1:
-- eta=r+l and discharge/c=r-l. Independent cyclic rotations preserve
-- each characteristic sum and sum of squares; no nonlinear NS claim.
module LinearSurfaceConservation where
  open import Data.List.Base using (List; []; _∷_; _++_)
  open import Data.Rational.Base using (_-_; _*_; 1ℚ)
  open import Data.Rational.Tactic.RingSolver using (solve-∀)
  open import Relation.Binary.PropositionalEquality using (sym)

  total : List ℚ → ℚ
  total [] = 0ℚ
  total (x ∷ xs) = x + total xs

  sumAppend : ∀ xs ys → total (xs ++ ys) ≡ total xs + total ys
  sumAppend [] ys = solve-∀
  sumAppend (x ∷ xs) ys rewrite sumAppend xs ys = solve-∀

  rotateSum : ∀ (x : ℚ) xs → total (xs ++ (x ∷ [])) ≡ total (x ∷ xs)
  rotateSum x xs rewrite sumAppend xs (x ∷ []) = solve-∀

  energy : ℚ → ℚ → ℚ
  energy r l = (r + l) * (r + l) + (r - l) * (r - l)

  characteristicEnergy : ∀ (r l : ℚ) →
    energy r l ≡ (1ℚ + 1ℚ) * (r * r + l * l)
  characteristicEnergy r l = solve-∀


-- Linear inviscid finite-depth gravity-capillary mode evolution:
-- omega²=(g k + sigma/rho k³) tanh(k H). Classical dispersion;
-- no theorem about nonlinear mode interactions or rounded sin/cos.
module ModalEnergyAlgebra where
  open import Data.Rational.Base using (ℚ) renaming (_+_ to _+q_; _-_ to _-q_; _*_ to _*q_)
  open import Data.Rational.Tactic.RingSolver using (solve-∀)

  rotationNorm : ∀ (a b c s : ℚ) →
    (c *q a -q s *q b) *q (c *q a -q s *q b)
      +q (s *q a +q c *q b) *q (s *q a +q c *q b)
    ≡ (c *q c +q s *q s) *q (a *q a +q b *q b)
  rotationNorm a b c s = solve-∀
