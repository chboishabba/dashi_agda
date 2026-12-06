module DASHI.Physics.YangMills.YMClaySUNConcreteUnitaryTraceBridgeExact where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat)
open import Relation.Binary.PropositionalEquality using (cong; sym; subst; trans)

open import DASHI.Foundations.RealAnalysisAxioms using (ℝ; 1ℝ; _*ℝ_; _≤ℝ_; absℝ)

import DASHI.Physics.YangMills.SUNMatrixCarrier as SUN
import DASHI.Physics.YangMills.CompactLieGroupCore as Core
import DASHI.Physics.YangMills.CompactLieGroupDerived as Derived
import DASHI.Physics.YangMills.CompactLieLatticeGauge as Gauge
import DASHI.Physics.YangMills.YMClaySUNMatrixWilsonTraceGaugeExact as TraceGauge
import DASHI.Physics.YangMills.YMClaySUNMatrixWilsonTraceCoreExact as Trace
import DASHI.Physics.YangMills.YMClaySUNConcreteUnitaryTraceRangeExact as Concrete

record CertifiedSUNConcreteUnitaryTraceAgreement
    {N : Nat}
    (theory : SUN.CertifiedSUNMatrixTheory N
      (Concrete.ConcreteMatrix N) Concrete.C.ComplexPair)
    (traceData : Trace.SUNMatrixRealTrace {Scalar = ℝ} theory)
    (normalizer : ℝ) : Set₁ where
  field
    identityIsConcrete :
      SUN.identityM (SUN.operations theory) ≡ Concrete.concreteIdentityMatrix
    multiplyIsConcrete :
      ∀ A B →
      SUN.multiplyM (SUN.operations theory) A B ≡ Concrete.concreteMultiply A B
    daggerIsConcrete :
      ∀ A →
      SUN.daggerM (SUN.operations theory) A ≡ Concrete.concreteDagger A
    traceIsConcreteDiagonal :
      ∀ A →
      Trace.normalizedRealTrace traceData A
      ≡ normalizer *ℝ Concrete.sumFin (λ i → Concrete.C.re (A i i))
    normalizerBound :
      absℝ normalizer *ℝ Concrete.natToReal N ≤ℝ 1ℝ

open CertifiedSUNConcreteUnitaryTraceAgreement public

concreteUnitaryLeftFromSpecial :
  ∀ {N : Nat}
    (theory : SUN.CertifiedSUNMatrixTheory N
      (Concrete.ConcreteMatrix N) Concrete.C.ComplexPair)
    (traceData : Trace.SUNMatrixRealTrace {Scalar = ℝ} theory)
    (normalizer : ℝ) →
  CertifiedSUNConcreteUnitaryTraceAgreement theory traceData normalizer →
  ∀ (U : SUN.SUNMatrixElement theory) →
  Concrete.concreteMultiply
    (Concrete.concreteDagger (SUN.matrix U)) (SUN.matrix U)
    ≡ Concrete.concreteIdentityMatrix
concreteUnitaryLeftFromSpecial theory traceData normalizer agreement U =
  let M = SUN.matrix U
      ops = SUN.operations theory
      hConcreteFromSunDagger =
        trans
          (sym (agreement .multiplyIsConcrete (SUN.daggerM ops M) M))
          (trans
            (SUN.IsSpecialUnitary.unitaryLeft (SUN.specialUnitary U))
            (agreement .identityIsConcrete))
  in subst
       (λ X → Concrete.concreteMultiply X M ≡ Concrete.concreteIdentityMatrix)
       (agreement .daggerIsConcrete M)
       hConcreteFromSunDagger

concreteSUNMatrixTraceRange :
  ∀ {N : Nat}
    (theory : SUN.CertifiedSUNMatrixTheory N
      (Concrete.ConcreteMatrix N) Concrete.C.ComplexPair)
    (traceData : Trace.SUNMatrixRealTrace {Scalar = ℝ} theory)
    (normalizer : ℝ) →
  CertifiedSUNConcreteUnitaryTraceAgreement theory traceData normalizer →
  ∀ (U : SUN.SUNMatrixElement theory) →
  absℝ (Trace.matrixWilsonValue traceData U) ≤ℝ 1ℝ
concreteSUNMatrixTraceRange theory traceData normalizer agreement U =
  subst
    (λ t → absℝ t ≤ℝ 1ℝ)
    (sym (agreement .traceIsConcreteDiagonal (SUN.matrix U)))
    (Concrete.concreteNormalizedRealTraceRange
      (SUN.matrix U)
      (concreteUnitaryLeftFromSpecial theory traceData normalizer agreement U)
      normalizer
      (agreement .normalizerBound))


------------------------------------------------------------------------
-- Use a faithful finite-dimensional unitary representation of the actual
-- global group (not its adjoint quotient). Connected semisimple groups
-- have trivial determinant character, so the representation lands in SU(d).
-- Existence is the classical compact Lie representation theorem; this
-- module derives the exact source class/range/inversion identities from
-- the actual supplied representation. It does NOT integrate over SU(d).
------------------------------------------------------------------------
module ActualGroupCharacter
    {G : Set} {N : Nat}
    (groupHere : Core.Group G)
    (theory : SUN.CertifiedSUNMatrixTheory N
      (Concrete.ConcreteMatrix N) Concrete.C.ComplexPair)
    (rho : Core.LieGroupHomomorphism groupHere (SUN.sunMatrixGroup theory))
    (traceData : Trace.SUNMatrixRealTrace {Scalar = ℝ} theory)
    (normalizer : ℝ)
    (agreement : CertifiedSUNConcreteUnitaryTraceAgreement theory traceData normalizer)
  where

  representationInverse : ∀ x →
    Core.LieGroupHomomorphism.map rho (Core.inverse groupHere x)
    ≡ SUN.sunInverse theory (Core.LieGroupHomomorphism.map rho x)
  representationInverse x =
    Derived.rightInverseUnique (SUN.sunMatrixGroup theory)
      (Core.LieGroupHomomorphism.map rho (Core.inverse groupHere x))
      (trans
        (sym (Core.LieGroupHomomorphism.preservesMultiply rho x
          (Core.inverse groupHere x)))
        (trans
          (cong (Core.LieGroupHomomorphism.map rho) (Core.inverseRight groupHere x))
          (Core.LieGroupHomomorphism.preservesIdentity rho)))

  representationConjugate : ∀ h x →
    Core.LieGroupHomomorphism.map rho (Derived.conjugate groupHere h x)
    ≡ Derived.conjugate (SUN.sunMatrixGroup theory)
        (Core.LieGroupHomomorphism.map rho h) (Core.LieGroupHomomorphism.map rho x)
  representationConjugate h x =
    trans (Core.LieGroupHomomorphism.preservesMultiply rho
      (Core.multiply groupHere h x) (Core.inverse groupHere h))
      (trans
        (cong (λ u → SUN.sunMultiply theory u
          (Core.LieGroupHomomorphism.map rho (Core.inverse groupHere h)))
          (Core.LieGroupHomomorphism.preservesMultiply rho h x))
        (cong (SUN.sunMultiply theory
          (SUN.sunMultiply theory (Core.LieGroupHomomorphism.map rho h)
            (Core.LieGroupHomomorphism.map rho x)))
          (representationInverse h)))

  value : G → ℝ
  value x = Trace.matrixWilsonValue traceData (Core.LieGroupHomomorphism.map rho x)

  gaugeTrace : TraceGauge.SUNMatrixRealTrace {Scalar = ℝ} theory
  gaugeTrace = record
    { normalizedRealTrace = Trace.normalizedRealTrace traceData
    ; traceCyclic = Trace.traceCyclic traceData
    }

  valueClass : Gauge.ClassFunction groupHere value
  valueClass = record
    { conjugationInvariant = λ h x →
        trans (cong (Trace.matrixWilsonValue traceData) (representationConjugate h x))
          (TraceGauge.sunTraceConjugationInvariant gaugeTrace
            (Core.LieGroupHomomorphism.map rho h) (Core.LieGroupHomomorphism.map rho x))
    }

  valueUnitBound : ∀ x → absℝ (value x) ≤ℝ 1ℝ
  valueUnitBound x =
    concreteSUNMatrixTraceRange theory traceData normalizer agreement
      (Core.LieGroupHomomorphism.map rho x)

  conjugateReal : ∀ z → Concrete.C.re (Concrete.C.conjugateC z) ≡ Concrete.C.re z
  conjugateReal (Concrete.C.complex re im) = refl

  -- Real trace of the inverse is the real trace of the unitary dagger.
  -- This is the additional identity needed by literal orientation reflection.
  valueInverse : ∀ x → value (Core.inverse groupHere x) ≡ value x
  valueInverse x =
    let U = SUN.matrix (Core.LieGroupHomomorphism.map rho x)
        ops = SUN.operations theory
        T = Trace.normalizedRealTrace traceData
    in trans (cong (Trace.matrixWilsonValue traceData) (representationInverse x))
      (trans (cong T (daggerIsConcrete agreement U))
        (trans (traceIsConcreteDiagonal agreement (Concrete.concreteDagger U))
          (trans
            (cong (λ v → normalizer *ℝ v)
              (Concrete.sumFinCongr (λ i → conjugateReal (U i i))))
            (sym (traceIsConcreteDiagonal agreement U)))))

-- Faithfulness is a separate source condition. A mere representation
-- (including the trivial one) proves the preceding finite identities but
-- cannot be promoted to noncollapse or identification of the global group.
