{-# OPTIONS --safe #-}

module DASHI.Physics.YangMills.YMClaySU3CenterSectorSplitExact where

------------------------------------------------------------------------
-- SU(3) centre-sector split for the literal Wilson route.
--
-- The continuous local fluctuation carrier and the discrete centre fibre
-- are kept separate.  This module proves the finite C3 bookkeeping and
-- exposes the source-native obligations needed by a sector-local FP chart
-- and a sector-summed Wilson/KP estimate.
--
-- It does not identify an arbitrary C3 label with a physical SU(3) link
-- unless a same-object CentreEmbedding witness is supplied.
------------------------------------------------------------------------

open import Agda.Primitive using (Level; _⊔_; lsuc)
open import Agda.Builtin.Bool using (Bool; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat)
open import DASHI.Foundations.RealAnalysisAxioms using
  ( ℝ; _+ℝ_; _≤ℝ_; +-mono-≤ )
open import DASHI.Physics.YangMills.CompactLieProofLevel using
  ( ProofLevel; machineChecked; conditional )
import DASHI.Core.FiniteC3OrbitStabilizerExact as C3
import DASHI.Physics.YangMills.SUNMatrixCarrier as SUN
import DASHI.Physics.YangMills.YMClaySU3BorelHaarConditionalPeierlsExact as LiteralBorel

------------------------------------------------------------------------
-- The discrete fibre is the actual three-element centre index carrier.
------------------------------------------------------------------------

CenterSector : Set
CenterSector = C3.C3

centerSector0 centerSector1 centerSector2 : CenterSector
centerSector0 = C3.c0
centerSector1 = C3.c1
centerSector2 = C3.c2

centerSectorIdentity : CenterSector
centerSectorIdentity = centerSector0

centerSectorMultiply : CenterSector → CenterSector → CenterSector
centerSectorMultiply = C3._∙_

centerSectorInverse : CenterSector → CenterSector
centerSectorInverse = C3.inverse

centerSectorElements : List CenterSector
centerSectorElements = C3.groupElements

centerSectorCount : Nat
centerSectorCount = 3

centerSectorCountWitness : centerSectorCount ≡ 3
centerSectorCountWitness = refl

centerSectorLeftIdentity :
  ∀ z → centerSectorMultiply centerSectorIdentity z ≡ z
centerSectorLeftIdentity = C3.leftIdentity

centerSectorRightIdentity :
  ∀ z → centerSectorMultiply z centerSectorIdentity ≡ z
centerSectorRightIdentity = C3.rightIdentity

centerSectorInverseLeft :
  ∀ z → centerSectorMultiply (centerSectorInverse z) z
    ≡ centerSectorIdentity
centerSectorInverseLeft = C3.inverseLeft

centerSectorInverseRight :
  ∀ z → centerSectorMultiply z (centerSectorInverse z)
    ≡ centerSectorIdentity
centerSectorInverseRight = C3.inverseRight

centerSectorAssociative :
  ∀ x y z →
  centerSectorMultiply (centerSectorMultiply x y) z
  ≡ centerSectorMultiply x (centerSectorMultiply y z)
centerSectorAssociative = C3.associative

------------------------------------------------------------------------
-- Reuse of the repository's existing literal Z3 obstruction carrier.
------------------------------------------------------------------------

centerSectorToExistingZ3 :
  CenterSector → LiteralBorel.Z3Center
centerSectorToExistingZ3 C3.c0 = LiteralBorel.id3
centerSectorToExistingZ3 C3.c1 = LiteralBorel.omega1
centerSectorToExistingZ3 C3.c2 = LiteralBorel.omega2

centerSectorToExistingZ3Multiply :
  ∀ x y →
  centerSectorToExistingZ3 (centerSectorMultiply x y)
  ≡ LiteralBorel.z3Mul
      (centerSectorToExistingZ3 x)
      (centerSectorToExistingZ3 y)
centerSectorToExistingZ3Multiply C3.c0 C3.c0 = refl
centerSectorToExistingZ3Multiply C3.c0 C3.c1 = refl
centerSectorToExistingZ3Multiply C3.c0 C3.c2 = refl
centerSectorToExistingZ3Multiply C3.c1 C3.c0 = refl
centerSectorToExistingZ3Multiply C3.c1 C3.c1 = refl
centerSectorToExistingZ3Multiply C3.c1 C3.c2 = refl
centerSectorToExistingZ3Multiply C3.c2 C3.c0 = refl
centerSectorToExistingZ3Multiply C3.c2 C3.c1 = refl
centerSectorToExistingZ3Multiply C3.c2 C3.c2 = refl

centerSectorToExistingZ3Inverse :
  ∀ x →
  centerSectorToExistingZ3 (centerSectorInverse x)
  ≡ LiteralBorel.z3Inv (centerSectorToExistingZ3 x)
centerSectorToExistingZ3Inverse C3.c0 = refl
centerSectorToExistingZ3Inverse C3.c1 = refl
centerSectorToExistingZ3Inverse C3.c2 = refl

centerSectorExistingZ3ReuseLevel : ProofLevel
centerSectorExistingZ3ReuseLevel = machineChecked


------------------------------------------------------------------------
-- Literal same-object centre witness.
--
-- This is parametrised by the repository's certified SU(3) matrix theory,
-- so no scalar or surrogate matrix carrier can satisfy it accidentally.
------------------------------------------------------------------------

record LiteralSU3CenterWitness
    {m c : Level}
    {Matrix : Set m} {Complex : Set c}
    (theory : SUN.CertifiedSUNMatrixTheory 3 Matrix Complex) : Set (lsuc (m ⊔ c)) where
  field
    centerElement :
      CenterSector → SUN.SUNMatrixElement theory
    identityLaw :
      centerElement centerSectorIdentity ≡ SUN.sunIdentity theory
    multiplyLaw :
      ∀ x y →
      centerElement (centerSectorMultiply x y) ≡
      SUN.sunMultiply theory
        (centerElement x) (centerElement y)
    commuteLaw :
      ∀ z u →
      SUN.sunMultiply theory (centerElement z) u ≡
      SUN.sunMultiply theory u (centerElement z)

open LiteralSU3CenterWitness public

literalSU3CenterWitnessIsSameObject :
  ∀ {m c : Level}
  {Matrix : Set m} {Complex : Set c}
  {theory : SUN.CertifiedSUNMatrixTheory 3 Matrix Complex}
  (witness : LiteralSU3CenterWitness theory) →
  CenterSector → SUN.SUNMatrixElement theory
literalSU3CenterWitnessIsSameObject witness =
  centerElement witness

------------------------------------------------------------------------
-- Same-object identification is explicit.  A C3 label is not silently
-- promoted to an SU(3) matrix or to a Wilson-line action.
------------------------------------------------------------------------

record MatrixCarrier (Matrix : Set) : Set₁ where
  field
    one : Matrix
    multiply : Matrix → Matrix → Matrix

open MatrixCarrier public

record CenterEmbedding (Matrix : Set) : Set₁ where
  field
    carrier : MatrixCarrier Matrix
    embed : CenterSector → Matrix
    identityImage :
      embed centerSectorIdentity ≡ one carrier
    multiplyImage :
      ∀ x y →
      embed (centerSectorMultiply x y) ≡
      multiply carrier (embed x) (embed y)
    centralityWitness : Set

open CenterEmbedding public

------------------------------------------------------------------------
-- The adjoint carrier is blind to the central fibre.  This is recorded
-- abstractly here; identifying the supplied action with literal SU(3)
-- remains a separate same-object obligation.
------------------------------------------------------------------------

record CenterAdjointAction (Fluctuation : Set) : Set₁ where
  field
    adjointAction : CenterSector → Fluctuation → Fluctuation
    centerInvisible :
      ∀ z x → adjointAction z x ≡ x

open CenterAdjointAction public

centerAdjointBlindness :
  ∀ {Fluctuation : Set}
  (action : CenterAdjointAction Fluctuation)
  (z : CenterSector) (x : Fluctuation) →
  adjointAction action z x ≡ x
centerAdjointBlindness action z x =
  centerInvisible action z x

------------------------------------------------------------------------
-- A sector-local chart carries a discrete centre label alongside the
-- continuous fluctuation.  Its analytic validity is deliberately a
-- predicate supplied by the literal SU(3) chart theorem.
------------------------------------------------------------------------

record SectorLocalPoint (Fluctuation : Set) : Set where
  constructor sectorPoint
  field
    sector : CenterSector
    fluctuation : Fluctuation

open SectorLocalPoint public

record SectorLocalFPChart (Fluctuation : Set) : Set₁ where
  field
    chartRadius : Set
    chartValid :
      SectorLocalPoint Fluctuation → Set
    chartImage :
      SectorLocalPoint Fluctuation → SectorLocalPoint Fluctuation
    chartPreservesSector :
      ∀ p →
      sector (chartImage p) ≡ sector p
    localInverseOnSlice : Set
    jacobianPositiveOnSlice : Set
    largeFieldComplementHandoff : Set

open SectorLocalFPChart public

sectorLocalityIsStructural :
  ∀ {Fluctuation : Set}
  (chart : SectorLocalFPChart Fluctuation)
  (p : SectorLocalPoint Fluctuation) →
  sector (chartImage chart p) ≡ sector p
sectorLocalityIsStructural chart p =
  chartPreservesSector chart p

------------------------------------------------------------------------
-- Wilson activities are indexed by the centre sector.  The sum over the
-- three sectors is exposed as an actual three-term finite sum; the
-- numerical bound remains a physical source obligation.
------------------------------------------------------------------------

threeSectorSum :
  ∀ {Polymer : Set} →
  (CenterSector → Polymer → ℝ) → Polymer → ℝ
threeSectorSum activity p =
  activity centerSector0 p
  +ℝ activity centerSector1 p
  +ℝ activity centerSector2 p

threeSectorSumBoundFromPerSector :
  ∀ {Polymer : Set}
  (activity : CenterSector → Polymer → ℝ)
  (rho : ℝ) →
  (∀ z p → activity z p ≤ℝ rho) →
  ∀ p →
  threeSectorSum activity p ≤ℝ
    (rho +ℝ rho) +ℝ rho
threeSectorSumBoundFromPerSector activity rho perSector p =
  +-mono-≤
    (perSector centerSector0 p)
    (+-mono-≤
      (perSector centerSector1 p)
      (perSector centerSector2 p))

record CenterSectorWilsonActivity (Polymer : Set) : Set₁ where
  field
    activity : CenterSector → Polymer → ℝ
    perSectorBoundValue : ℝ
    perSectorBound :
      ∀ z p → activity z p ≤ℝ perSectorBoundValue
    sectorSumBoundValue : ℝ
    sectorSumBound :
      ∀ p → threeSectorSum activity p ≤ℝ sectorSumBoundValue
    physicalBoundSource : Set

open CenterSectorWilsonActivity public

centerSectorSumIsThreeTerm :
  ∀ {Polymer : Set}
  (family : CenterSectorWilsonActivity Polymer)
  (p : Polymer) →
  threeSectorSum (activity family) p ≡
    activity family centerSector0 p
    +ℝ activity family centerSector1 p
    +ℝ activity family centerSector2 p
centerSectorSumIsThreeTerm family p = refl

------------------------------------------------------------------------
-- The activity/KP boundary is explicit: the sector sum is required on the
-- literal carrier, but its uniform numerical domination is not fabricated.
------------------------------------------------------------------------

record CenterSectorKoteckyPreissInput (Polymer : Set) : Set₁ where
  field
    family : CenterSectorWilsonActivity Polymer
    activityDecay : Set
    volumeUniform : Set
    supportEnumeration : Set
    literalWilsonIdentification : Set

open CenterSectorKoteckyPreissInput public

centerSectorWilsonSumBoundaryStillOpen : Bool
centerSectorWilsonSumBoundaryStillOpen = true

centerSectorFPIdentificationStillOpen : Bool
centerSectorFPIdentificationStillOpen = true

centerSectorCarrierLevel : ProofLevel
centerSectorCarrierLevel = machineChecked

centerSectorGroupLawLevel : ProofLevel
centerSectorGroupLawLevel = machineChecked

centerSectorLocalChartArchitectureLevel : ProofLevel
centerSectorLocalChartArchitectureLevel = machineChecked

centerSectorLiteralEmbeddingLevel : ProofLevel
centerSectorLiteralEmbeddingLevel = conditional

centerSectorWilsonSumLevel : ProofLevel
centerSectorWilsonSumLevel = machineChecked

centerSectorWilsonKPBoundLevel : ProofLevel
centerSectorWilsonKPBoundLevel = conditional

clayYangMillsPromoted : Bool
clayYangMillsPromoted = false

------------------------------------------------------------------------
-- Finite centre witness receipt.
--
-- The C3/Z3 centre algebra is fully concrete and machine checked here.
-- It supplies omega^3 = 1, inverse, and centrality on the existing exact
-- three-element centre carrier. The final lift to SUNMatrixElement remains
-- separate because CertifiedSUNMatrixTheory 3 has not yet been instantiated
-- on the concrete 3x3 ComplexPair matrix carrier.
------------------------------------------------------------------------

centerSectorCubeLaw :
  ∀ z → centerSectorMultiply (centerSectorMultiply z z) z
    ≡ centerSectorIdentity
centerSectorCubeLaw C3.c0 = refl
centerSectorCubeLaw C3.c1 = refl
centerSectorCubeLaw C3.c2 = refl

centerSectorInverseIsSquare :
  ∀ z → centerSectorInverse z
    ≡ centerSectorMultiply z z
centerSectorInverseIsSquare C3.c0 = refl
centerSectorInverseIsSquare C3.c1 = refl
centerSectorInverseIsSquare C3.c2 = refl

centerSectorCentralityIsFinite :
  ∀ z u → centerSectorMultiply z u ≡ centerSectorMultiply u z
centerSectorCentralityIsFinite C3.c0 u = refl
centerSectorCentralityIsFinite C3.c1 C3.c0 = refl
centerSectorCentralityIsFinite C3.c1 C3.c1 = refl
centerSectorCentralityIsFinite C3.c1 C3.c2 = refl
centerSectorCentralityIsFinite C3.c2 C3.c0 = refl
centerSectorCentralityIsFinite C3.c2 C3.c1 = refl
centerSectorCentralityIsFinite C3.c2 C3.c2 = refl

centerSectorConcreteAlgebraLevel : ProofLevel
centerSectorConcreteAlgebraLevel = machineChecked

-- This remains conditional: it is the exact same-object matrix lift,
-- not the already-paid finite C3 algebra.
literalSU3CenterWitnessLevel : ProofLevel
literalSU3CenterWitnessLevel = conditional

