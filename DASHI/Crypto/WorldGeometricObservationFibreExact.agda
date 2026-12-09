module DASHI.Crypto.WorldGeometricObservationFibreExact where

-- Defensive observer assurance, no device-specific physical model.
-- Classical optics/caustics: Berry/Upstill, Arnold; Jones/Stokes/Bloch
-- prior art; Daugman and World for iris processing. Existing DASHI
-- coarse/fine, 369 and consumer-refinement owners supply the exact weld.
open import DASHI.Core.Prelude
import DASHI.Core.ConsumerDescentMinimalObserverExact as D
import DASHI.Core.ConsumerFibreRepairExact as R
import DASHI.Core.CoarseFineRelativeFibreExact as C
import DASHI.Core.ObserverRefinementLatticeExact as O
import DASHI.Foundations.Base369Ternary27HypervoxelFabricGeometryExact as G
import DASHI.Physics.Foundations.BidirectionallyAdmissibleHistoryFibreExact as B
import DASHI.Physics.Foundations.TrajectoryProjectionCausticExact as T
import DASHI.Physics.Optics.OpticalMoireBlochStokesTransportExact as S

-- The canonical finite caustic owner witnesses loss of history,
-- not loss of any particular biometric or semantic decision.
historyProjectionNonDescent :
  ∀ {b : B.BidirectionallyAdmissibleHistoryFibre}
  {surface : T.TrajectoryProjectionCaustic b} →
  T.DistinctHistoriesSharedProjection surface →
  D.ConsumerNonDescentWitness (T.project surface) (λ h → h)
historyProjectionNonDescent w =
  D.consumerNonDescentWitness
    (T.historyLeft w) (T.historyRight w)
    (T.sharedProjection w) (T.historiesDistinct w)

-- A phase-insensitive Stokes observer has the given projection equality.
-- This does not infer that the actual physical Jones field is identical.
stokesObservationEquality :
  ∀ {Point Jones Phase Stokes : Set}
  (source : S.BlochStokesSource Point Jones Phase Stokes)
  (p : Point) →
  S.observer source (S.fieldAt source (S.translate source p)) ≡
    S.observer source (S.fieldAt source p)
stokesObservationEquality = S.stokesPeriodicUnderBlochTranslation

-- For assurance, use the existing 27 x 27 x 27 product as an ABSTRACT
-- finite chart. No claim its factors represent measured iris physics.
-- Choose two blocks as declared evidence and keep the third private.
-- This is a deterministic information partition, not perfect secrecy.
Evidence : Set
Evidence = G.Ternary27Point × G.Ternary27Point

evidence : G.TernaryHyperformalPoint → Evidence
evidence s = G.interactionVoxel s , G.appraisalAVoxel s

privateResidual : G.TernaryHyperformalPoint → G.Ternary27Point
privateResidual = G.appraisalBVoxel

reopen : Evidence → G.Ternary27Point → G.TernaryHyperformalPoint
reopen (a , b) c = G.ternaryHyperformalPoint a b c

reopening : C.CoarseFineReopening G.TernaryHyperformalPoint
reopening = C.coarseFineReopening Evidence G.Ternary27Point evidence
  privateResidual reopen (λ { (G.ternaryHyperformalPoint a b c) → refl })

evidenceRoundTrip : ∀ e r → evidence (reopen e r) ≡ e
evidenceRoundTrip (a , b) r = refl

residualRoundTrip : ∀ e r → privateResidual (reopen e r) ≡ r
residualRoundTrip (a , b) r = refl

-- Every private residual remains compatible with every fixed evidence
-- value in this ideal product model. Statistical distribution is extra.
allPrivateResidualsCompatible :
  ∀ e r → O.ObservationFibre evidence e
allPrivateResidualsCompatible e r = reopen e r , evidenceRoundTrip e r

-- A policy explicitly depending only on the declared evidence is
-- preserved under omission of the private block.
evidenceSufficientForDeclaredPolicy :
  ∀ {Outcome : Set} (policy : Evidence → Outcome) →
  D.ConsumerSufficient evidence (λ s → policy (evidence s))
evidenceSufficientForDeclaredPolicy policy x y eq = cong policy eq

-- A genuinely residual-sensitive consumer needs additional evidence.
-- This is the original canonical repair theorem, not a new criterion.
repairMustSeparate :
  ∀ {Extra Outcome : Set}
  {extra : G.TernaryHyperformalPoint → Extra}
  {policy : G.TernaryHyperformalPoint → Outcome} →
  (w : D.ConsumerNonDescentWitness evidence policy) →
  R.RefinementRepairs evidence extra policy →
  extra (D.left w) ≡ extra (D.right w) → ⊥
repairMustSeparate = R.refinementRepairSeparatesWitness

-- Full reopening determines the abstract chart, not a real person.
jointChartSeparating :
  O.Separating (C.coarseFineObserver reopening)
jointChartSeparating = C.coarseFineObserverSeparating reopening
