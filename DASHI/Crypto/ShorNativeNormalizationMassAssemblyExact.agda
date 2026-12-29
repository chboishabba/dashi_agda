module DASHI.Crypto.ShorNativeNormalizationMassAssemblyExact where

-- Compose Cut44 with the ORIGINAL Shor finite-vector owners. Concrete
-- primitive-character base and norm interpretation are the remaining inputs.
-- This module creates neither an arbitrary-Q base field nor a sampler.
open import DASHI.Core.Prelude
open import Data.List.Base using (allFin)
import DASHI.Foundations.Base369Nat as B369
import DASHI.Algebra.Quantum.ShorCyclicPhaseAmplitudeQFTExact as P
import DASHI.Algebra.Quantum.ShorNormalizedCharacterMatrixExact as M
import DASHI.Algebra.Quantum.ShorQuadraticNormalizationExact as QN
import DASHI.Algebra.Quantum.ShorNativeColumnGramExact as Gram
import DASHI.Physics.Closure.R2P227729BilinearCyclotomicPadCutExact as B
import DASHI.Crypto.ShorNativeOracleMassExact as OM
import DASHI.Crypto.ShorFiniteVectorBornWeightsExact as W
import DASHI.Crypto.ShorFiniteVectorBornProbabilityExact as Prob
import DASHI.Crypto.ShorFiniteVectorBornNormalizationExact as Norm

module Base {C Q} (A : P.CyclicPhaseCoefficientAuthority C Q)
  (laws : B.FiniteSumAlgebra (M.ops A))
  (oneLeft : ∀ x → P.multiplyCoefficient A (P.oneCoefficient A) x ≡ x)
  (cancel : ∀ a b c → P.addCoefficient A a b ≡ P.addCoefficient A a c → b ≡ c)
  (beta : C) where
  module E = QN.Extension A laws oneLeft cancel beta

  module Characters
    (left : E.Base.PairGeometry E.Base.leftPair)
    (right : E.Base.PairGeometry E.Base.rightPair)
    (norm : P.multiplyCoefficient A beta (E.Base.K.sum (allFin Q)
      (λ _ → P.oneCoefficient A)) ≡ P.oneCoefficient A)
    (star : C → C)
    (starZero : star (P.zeroCoefficient A) ≡ P.zeroCoefficient A)
    (starOne : star (P.oneCoefficient A) ≡ P.oneCoefficient A)
    (starAdd : ∀ x y → star (P.addCoefficient A x y) ≡ P.addCoefficient A (star x) (star y))
    (starMul : ∀ x y → star (P.multiplyCoefficient A x y) ≡ P.multiplyCoefficient A (star x) (star y))
    (starBeta : star beta ≡ beta)
    (phaseAdjoint : ∀ i k → star (P.phase A k i) ≡ P.inversePhase A i k) where

    module S = E.Conjugation star starZero starOne starAdd starMul starBeta
    resolution = E.resolution left right norm
    inversion = E.vectorInversion left right norm

    module G = Gram.Gram E.authority E.pairLaws E.mulOneL resolution
      S.starPair S.zeroFixed S.pairStarAdd S.pairStarMul
    module Adj = G.Adjoint (S.adjointEntry phaseAdjoint)

    module Measurement {Weight : Set}
      (weights : W.CoefficientBornWeightAuthority E.authority Weight)
      (D : Prob.FiniteBornDivisionAuthority weights)
      (L : Norm.FiniteBornNormalizationAlgebra D)
      (readWeight : E.Pair → Weight)
      (readZero : readWeight E.zeroPair ≡ W.zeroWeight weights)
      (readAdd : ∀ a b → readWeight (E._⊞_ a b) ≡ W.addWeight weights (readWeight a) (readWeight b))
      (readNorm : ∀ c → readWeight (E._⊠_ (S.starPair c) c) ≡ W.normSquared weights c)
      (readOne : readWeight E.onePair ≡ Norm.oneWeight L)
      (oneAdmissible : Prob.admissibleDenominatorWeight D (Norm.oneWeight L))
      (assoc : ∀ a b c → W.addWeight weights (W.addWeight weights a b) c ≡
        W.addWeight weights a (W.addWeight weights b c))
      (comm : ∀ a b → W.addWeight weights a b ≡ W.addWeight weights b a)
      (zeroLeft : ∀ a → W.addWeight weights (W.zeroWeight weights) a ≡ a) where

      module GB = Adj.Born weights readWeight readZero readAdd readNorm
      module Mass = OM.Mass E.authority weights assoc comm zeroLeft

      uniformNorm : W.sumWeights weights (λ _ → W.normSquared weights E.alpha) (allFin Q)
        ≡ Norm.oneWeight L
      uniformNorm =
        trans (sym (GB.weightCong (allFin Q) _ _ (λ _ → readNorm E.alpha)))
          (trans (sym (GB.sumRead (allFin Q) (λ _ → E._⊠_ (S.starPair E.alpha) E.alpha)))
            (trans (cong readWeight (S.scalarUniformMass norm)) readOne))

      module Reachable {N} (qNZ : B369.NonZero Q) (nNZ : B369.NonZero N) (base : Nat) where
        module O = Mass.Oracle qNZ nNZ base
        module Prep = O.Preparation E.pairLaws inversion GB.totalPreserved
        module Paid = Prep.Normalized D L oneAdmissible uniformNorm
