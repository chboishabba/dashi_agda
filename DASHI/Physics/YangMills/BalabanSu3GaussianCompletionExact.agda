module DASHI.Physics.YangMills.BalabanSu3GaussianCompletionExact where

------------------------------------------------------------------------
-- Honest 2^4 SU(3) Gaussian-completion boundary.
--
-- External source authority:
-- T. Bałaban, "Propagators and Renormalization Transformations for
-- Lattice Gauge Theories. II", Commun. Math. Phys. 96 (1984), 223--250,
-- DOI: 10.1007/BF01240221.
--
-- DASHI reconstruction: this module binds the 136-coordinate carrier to
-- the existing integrated Gaussian certificate. It does not assert a
-- pointwise square-completion identity. The normalization correction in
-- that certificate is retained, while the literal Wilson Hessian, inverse,
-- covariance and majorant remain conditional.
------------------------------------------------------------------------

open import Agda.Primitive using (Level)
open import Agda.Builtin.Bool using (Bool; false)
open import Agda.Builtin.Nat using (Nat)
open import Data.Fin.Base using (Fin)
open import DASHI.Foundations.RealAnalysisAxioms using (ℝ)
open import DASHI.Physics.YangMills.CompactLieProofLevel using
  ( ProofLevel; conditional )
import DASHI.Physics.YangMills.BalabanClayGate4IntegratedGaussianFluctuationExact as Integrated

BlockFluctuation136 : Set
BlockFluctuation136 = Fin 136 → ℝ

------------------------------------------------------------------------
-- The interface carries an integrated certificate, not a claimed
-- pointwise identity. The certificate's normalizationCorrection is part
-- of the source-native object and cannot be dropped.
------------------------------------------------------------------------

record LiteralSU3GaussianCompletionInput : Set₁ where
  field
    localFactor integratedValue bound : Set
    algebra : Integrated.FluctuationOrderAlgebra bound
    certificate :
      Integrated.GaussianCompletionCertificate
        (Fin 136 → bound) localFactor integratedValue bound algebra

open LiteralSU3GaussianCompletionInput public

literalSU3GaussianCompletionLevel : ProofLevel
literalSU3GaussianCompletionLevel = conditional

literalSU3GaussianCompletionAnalyticInstantiationLevel : ProofLevel
literalSU3GaussianCompletionAnalyticInstantiationLevel = conditional

clayYangMillsPromoted : Bool
clayYangMillsPromoted = false
