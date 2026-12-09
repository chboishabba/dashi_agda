module DASHI.Unified.YMClayOriginalWilsonPhysicalRegression where

------------------------------------------------------------------------
-- Dedicated PHYSICAL original-Wilson finite-source regression root.
--
-- Typechecks the actual changing-cutoff SU(N) Wilson-Gibbs two-J jet,
-- its finite Haar numerator/normalization proofs, and the identical
-- n=3 R445 native blocked-pushforward -> R320 covariance chain.
--
-- Deliberately NOT marked --safe: original RealAnalysisAxioms (ℝ),
-- selected compact one-link Haar and exponential/division authorities
-- remain transitive physical assumptions, to be separately discharged
-- on concrete carriers.  No trust claim is inferred by this import.
--
-- Pair with the independent exact rational reference script and the
-- proof-relevant physical Y.01/Y.02 applicability obligations.
------------------------------------------------------------------------

import DASHI.Physics.YangMills.YMClayOriginalWilsonFiniteTwoSourceJetExact as FiniteSource
import DASHI.Physics.YangMills.YMClayOriginalWilsonR445R320TwoSourceSameFamilyExact as NativeBlockedSource
import DASHI.Physics.YangMills.YMClayOriginalWilsonAffineMarkedPartitionExact as OriginalAffineSource
import DASHI.Physics.YangMills.YMClayOriginalWilsonNativeMarkedPushforwardExact as NativeMarkedSource
import DASHI.Physics.YangMills.YMClaySUNOriginal64Pair896MarkedEffectiveSourceExact as EffectiveMarkedSource
import DASHI.Physics.YangMills.YMClayOriginalWilsonTwoPlaquetteMarkedSourceExact as PlaquetteMarkedSource
import DASHI.Physics.YangMills.YMClayOriginalWilsonNativeOSPullbackExact as NativeOSPullback
import DASHI.Physics.YangMills.YMClayCMP119122116SelectedProducerWeldExact as PublishedLocalizationCompiler

import DASHI.Physics.YangMills.YMClayOriginalR445ReflectedAllWordGramExact as NativeAllWordGram
import DASHI.Physics.YangMills.YMClayOriginalR445PublishedWilsonRPWordWeldExact as NativePublishedWilsonRP
import DASHI.Physics.YangMills.YMClayNativeClosedThreeEqualitiesCandidateExact as Original1024PermutationChecks

import DASHI.Physics.YangMills.YMClayNative1024ClosedReindexHaarConsequencesExact as Native1024Haar

import DASHI.Physics.YangMills.YMClayNative1024WeightedWilsonReindexExact as NativeWeightedWilson

import DASHI.Physics.YangMills.YMClayNative1024FullMarkedWilsonReindexExact as NativeFullMarkedWilson

import DASHI.Physics.YangMills.YMClayOriginalWilsonF19ConcreteWeightExact as PhysicalF19WilsonWeight

import DASHI.Physics.YangMills.YMClayNativePairsSpectatorsFubiniExact as OriginalFlatNestedFubini
import DASHI.Physics.YangMills.YMClayOriginalWilsonPhysicalF19PartitionExact as OriginalPhysicalF19Partition
-- Canonical 1024-link marked tests -> actual 64 blocked holonomies ->
-- physical F19 effective measure, including same-original-Z normalization.
-- Source-written; legacy scalar and compact Haar remain explicit inputs.
import DASHI.Physics.YangMills.YMClayOriginalWilsonCanonicalBlockedMarkF19Exact as CanonicalBlockedF19
import DASHI.Physics.YangMills.YMClayP0FGeneratedTwoSourceInteractionNegativeControlExact as P0FGeneratedInteractionNegativeControl

import DASHI.Physics.YangMills.YMClayNativeR445TemporalReversalExact as NativeTimeReflection

import DASHI.Physics.YangMills.YMClayD1OriginalCovarianceToR320Exact as D1OriginalCovariance

import DASHI.Physics.YangMills.YMClayE1VariableCutoffCylinderLimitExact as E1VariableCutoffCylinder
import DASHI.Physics.YangMills.YMClayE1OriginalSUNDependentCylinderExact as E1OriginalSUNDependent

-- D1 exact ORIGINAL all-varying-cutoff real-valued Wilson covariance,
-- gauge-invariant test products, normalized expectation extensionality.
import DASHI.Physics.YangMills.YMClayOriginalVariableWilsonCovarianceSourceExact as D1VariableOriginalWilsonCovariance

import DASHI.Physics.YangMills.YMClayE1OriginalSUNFiniteCylinderLawsExact as E1NativeFiniteCylinderLaws

import DASHI.Physics.YangMills.YMClayD1OriginalRealCMP116VariableCutoffExact as D1OriginalRealCMP116

import DASHI.Physics.YangMills.YMClayD1OriginalFullWilsonSmallLargeFieldExact as D1FullWilsonSmallLarge

-- E1.02 / D1.02: all finite gauge-invariant plaquette words on actual
-- changing-cutoff Wilson Gibbs measure; same original real two-J jet.
import DASHI.Physics.YangMills.YMClayE1D1OriginalVariablePlaquetteWordsExact as VariablePlaquetteWords

-- D1 constructive source conflict: actual shared native plaquette witness.
import DASHI.Physics.YangMills.YMClayD1OriginalConflictPlaquetteWitnessExact as D1NativeConflictWitness

-- D1 distinct original marked-link 19-count transport, with native degree-18 leaf explicit.
import DASHI.Physics.YangMills.YMClayD1OriginalGreedy19CountingExact as D1NativeGreedyCounting

-- D1 structurally terminating fuel-greedy, original-link maximality and 19-count transport.
import DASHI.Physics.YangMills.YMClayD1OriginalFuelGreedyTerminationExact as D1FuelGreedy

-- D1/P06 concrete same-Wilson-positive-bond conflict graph (nonempty original plaquette witness).
import DASHI.Physics.YangMills.YMClayD1OriginalLinkStarFiniteNeighbourGraphExact as D1P06OriginalLinkGraph

-- Canonical original-positive-bond deduplication: maximal independent greedy selection, set-cardinality 19 bound conditional on real degree-18.
import DASHI.Physics.YangMills.YMClayD1OriginalMarkedLinkDedupExact as D1OriginalMarkedLinkDedup

-- E1/A3: original changing-cutoff all-word Wilson values depend only on finite ACTUAL signed-path positive-link support.
import DASHI.Physics.YangMills.YMClayE1A3OriginalAllWordPathSupportExtensionalExact as E1A3AllWordSupport

-- E1/A3 literal finite List SUN-link-value coordinate projection and source-real Wilson word factorization.
import DASHI.Physics.YangMills.YMClayE1A3OriginalFiniteCoordinateProjectionExact as E1A3ActualFiniteProjection

-- E1/A3: actual original positive-link tuple evaluator reconstructs signed path holonomy and every real SU(N) plaquette word.
import DASHI.Physics.YangMills.YMClayE1A3OriginalSignedPathValueEvaluatorExact as E1A3DirectWordEvaluator

-- E1/A3: actual original Gibbs/Haar normalized expectation of finite positive-link tuple evaluation is the original Wilson E1 cylinder expectation.
import DASHI.Physics.YangMills.YMClayE1A3OriginalFiniteValueExpectationWeldExact as E1A3RealExpectationWeld

-- E1/A3 cross-cutoff cut: actual n=3 Wilson Gibbs state pulled back through native 4->2 SU(N) block equals the original R445 effective pushforward; coarse n=1 Wilson state remains independent.
import DASHI.Physics.YangMills.YMClayE1A3OriginalR445CrossCutoffSourceExact as E1A3ActualR445CrossCutoff

-- E1/D1 original RG maximal cut: three original Wilson coarse moments suffice to identify the exact R445 fine mixed-J source with the separately selected bare coarse connected covariance.
import DASHI.Physics.YangMills.YMClayE1D1OriginalR445ThreeMomentRGCutExact as E1D1OriginalR445ThreeMomentCut

-- E1/D1: quantitative real-valued three-moment original Wilson R445 RG residual using CMP116 finite-factor product telescope (scalar subtraction-rearrangement explicitly not silently assumed).
import DASHI.Physics.YangMills.YMClayE1D1OriginalR445QuantitativeThreeMomentRGCutExact as E1D1OriginalQuantitativeRGCut

-- Original Wilson physical source numerator order: all-cutoff positivity, signed-test congruence and partition majorant for positive-complement test, from native product Haar.
import DASHI.Physics.YangMills.YMClayOriginalWilsonFiniteNumeratorOrderExact as OriginalWilsonNumeratorOrder

-- Original Wilson physical RG bounded-test majorants: original n=3 pushforward and n=1 bare expectation both <=1 from native product Haar.
import DASHI.Physics.YangMills.YMClayE1D1OriginalR445BoundedMomentMajorantsExact as E1D1OriginalBoundedMomentMajorants

-- E1/A3 physical one-step RG error: exact original interacting Wilson cross numerator and all-weight unit cancellation, without bare-action closure.
import DASHI.Physics.YangMills.YMClayE1A3OriginalR445WeightedCrossNumeratorExact as E1A3OriginalWeightedRGError

-- E1/D1: same original fine-blocked vs bare Wilson weighted cross numerator invariant under arbitrary scalar constant-mode shifts; subtraction centering requires explicit selected scalar law.
import DASHI.Physics.YangMills.YMClayE1D1CrossNumeratorCenteringExact as OriginalWilsonCrossNumeratorCentering

-- E1/D1 P0.01--04 original Wilson bare-centering and exact positive-partition quotient; selected real additive/quotient laws remain explicit and not newly postulated.
import DASHI.Physics.YangMills.YMClayE1D1CrossNumeratorCenteringAlgebraExact as OriginalWilsonBareCentering

-- P0.06 exact negative control: cyclic trace axioms admit arbitrary constant real value, so genuine normalized SU(N) matrix trace bound must be sourced independently.
import DASHI.Physics.YangMills.YMClayOriginalPlaquetteTraceCyclicityInsufficientExact as OriginalPlaquetteTraceRangeNegativeControl

-- P0.06: source SU(N) matrix trace bound transports to every original cutoff plaquette and all finite Wilson words; explicit analytic source remains unpaid.
import DASHI.Physics.YangMills.YMClayE1D1OriginalSUNTraceToAllWordsBoundExact as OriginalSUNTraceAllWordBounds

-- P0 original R445 cross numerator: F*G is exactly original concatenated Wilson word, on actual signed plaquette source and Haar congruence.
import DASHI.Physics.YangMills.YMClayE1D1OriginalWilsonWordConcatenationR445Exact as OriginalWilsonWordConcatenation

-- P0.09 finite 2-point negative control: X(1)=0 and |F|<=1 do not force nonconstant RG error decay.
import DASHI.Physics.YangMills.YMClayE1D1CrossNumeratorCenteringDoesNotForceContractionExact as OriginalRGCrossNumeratorNonclosure

-- P0.01 independence control: the named scalar subtraction interaction fragment alone cannot prove x-0=x.
import DASHI.Physics.YangMills.YMClayRealSubtractionLawIndependenceExact as OriginalRealSubtractionNonclosure

-- E1/D1: genuine R445 original fine-vs-bare weighted cross numerator factors through selected normalized moment difference times BOTH source partitions (positive division remains explicit).
import DASHI.Physics.YangMills.YMClayE1D1OriginalCrossNumeratorNormalizedMomentFactorExact as OriginalRGNormalizedFactor

-- D2 negative control: one observed fast-decay transfer mode does not establish a gap on every non-vacuum mode.
import DASHI.Physics.YangMills.YMClayD2ObservedDecayDoesNotForceFullSpectralGapExact as OSObservableGapNegativeControl

-- P0 concrete scalar realization: pinned Murray/Csimma Bishop SETOID real proves subtraction, x-0, centered cancellation and positive inverse quotient law; does not identify with RealAnalysisAxioms abstract propositional ℝ.
import DASHI.Physics.YangMills.YMClayP0BishopRealCarrierInstancesExact as P0BishopRealArithmetic

-- P0 faithful source field weld: the actual Bishop setoid algebra derives original Wilson centering and division law records ONLY after a verified semantics-preserving original-real interpretation (still OPEN).
import DASHI.Physics.YangMills.YMClayP0BishopToOriginalWilsonRealWeldExact as P0OriginalBishopFieldWeld

-- P0.06 signed Wilson integration: actual original n=3 fine-blocked and independent n=1 bare Gibbs/Haar absolute expectation bounds from pointwise trace range and explicit ordered-real laws.
import DASHI.Physics.YangMills.YMClayE1D1OriginalSignedWilsonWordMomentBoundExact as OriginalSignedWilsonAbsoluteMomentBound

-- R443/R445: two original SU(N) links multiply to a Haar link (no Wilson interaction assumed).
import DASHI.Physics.YangMills.YMClaySUNOneLinkHaarConvolutionSourceExact as PureSUNHaarConvolution

-- R445 local kernel: explicit effective coarse density of any weighted two-link SU(N) Haar block, source-derived using exact group inverse, Haar left invariance, Fubini and scalar linearity.
import DASHI.Physics.YangMills.YMClaySUNTwoLinkHaarEffectiveFiberDensityExact as SUNHaarEffectiveFiberDensity

-- R443/R445 all finite n native SU(N) Haar-paired product block, including 64-coarse/896-unused cardinality specialization; original bond codec identification still OPEN.
import DASHI.Physics.YangMills.YMClaySUNFinitePairedHaarBlockPushforwardExact as NativeFinitePairedSUNHaar

-- Original 4->2 periodic positive-bond parity/index and native holonomy weld; source candidate, Agda check pending.
import DASHI.Physics.YangMills.YMClayR445OriginalAxialBondParityInjectiveExact as R445OriginalAxialParity

-- Original 4->2 periodic positive-bond parity/index and native holonomy weld; source candidate, Agda check pending.
import DASHI.Physics.YangMills.YMClayR445NativePairHolonomyIdentityExact as R445NativePairHolonomy

-- Original 4->2 periodic positive-bond parity/index and native holonomy weld; source candidate, Agda check pending.
import DASHI.Physics.YangMills.YMClayR445OriginalNativeParityPairWeldExact as R445NativeParityWeld

-- P0.B: explicit canonical side-four 1024-bond list -> 128 selected pair bonds and 896 residual bonds, source finite enumeration, disjoint/completeness and Vec codec round trips; local checker pending.
import DASHI.Physics.YangMills.YMClayR445CanonicalBondPermutationCodecExact as R445CanonicalPairResidualCodec

-- P0.D: true flat SU(N) 2n+m product-Haar -> n pair products plus m discarded Haar links, 1024-to-64 source cardinalities; final canonical reorder witness remains OPEN.
import DASHI.Physics.YangMills.YMClayR445FlatPairedHaarIntegrationExact as R445FlatHaarBlock

-- P0.D original-native pure Haar blocking: full formal implication from concrete canonical permutation word and native coarse-vector order equality to actual original n=3->n=1 product Haar. Both weld certificates remain explicit/uninhabited.
import DASHI.Physics.YangMills.YMClayR445OriginalPureHaarBlockWeldExact as R445OriginalPureHaarWeld

-- P0.E: actual original side-four interacting Wilson action expressed in exact 64 coarse/64 relative/896 interior source coordinates; pointwise/partition positive; physical weighted canonical pushforward equality and UV decay still OPEN.
import DASHI.Physics.YangMills.YMClayR445OriginalFullWilsonFiberDensityExact as R445OriginalFullWilsonFibers

-- P0.D supporting typed finite adjacent-swap schedule compiler. The preferred already-source-written original 1024-label permutation owner is NativeClosedThreeEqualities/M01; both require local kernel acceptance.
import DASHI.Physics.YangMills.YMClayR445AdjacentHaarPermutationCompilerExact as AdjacentHaarSchedule

-- P.80 original geometric terminal-root charge algebra; kernel replay pending.
import DASHI.Physics.YangMills.BalabanTerminalRootWitnessChargeExact as TerminalRootWitnessCharge

-- P.82 finite horizontal transport rational identities, local kernel replay pending.
import DASHI.Physics.YangMills.BalabanFiniteHorizontalTransportExact as FiniteHorizontalTransport

-- P.84 finite normalized likelihood response identities; kernel replay pending.
import DASHI.Physics.YangMills.BalabanHorizontalLikelihoodResponseExact as HorizontalLikelihoodResponse

-- P.85 weighted direct energy rational identities; kernel replay pending.
import DASHI.Physics.YangMills.BalabanWeightedEnergyCurrentExact as WeightedEnergyCurrent

-- P.86 finite Galerkin source-jet algebra; kernel replay pending.
import DASHI.Physics.YangMills.BalabanInvariantJetReopeningExact as InvariantJetReopening
-- P0 original SOURCE C3 weighted Wilson reflected-Gram BIDI:
-- exact same native side-four SU(N) Gibbs expectation and partition;
-- conditional original density/permutation and time-reflection C3
-- commute imply finite reflected Gram and seminorm-zero preservation.
-- Full complex OS quotient, same-H completion/semigroup and D1/D2
-- uniform gap remain OPEN, no Agda kernel receipt.
import DASHI.Physics.YangMills.YMClayOriginalC3WeightedOSGramBidiExact as OriginalC3OSGram

-- Original same-Wilson full reflected-Gram ROW equivalence under spatial C3:
-- stronger observation/quotient guard than diagonal semiform zero alone.
-- Conditions are source-visible; full complex RP/E1 OS still OPEN.
import DASHI.Physics.YangMills.YMClayOriginalC3GramRowEquivalenceBidiExact as OriginalC3GramRow

-- Consume original finite REAL Wilson reflected Gram with the existing
-- full complex-coefficient physical test double sum (ALL mixed entries).
-- Positive-time support, continuum OS and same-H identification remain open.
import DASHI.Physics.YangMills.YMClayOriginalC3FullFiniteComplexCoefficientGramBidiExact as OriginalC3ComplexGram

-- P0 original actual R445 time-mirror/native C3 BIDI: source-owned
-- 1024-bond time-link inverse commutes with physical spatial rotation;
-- canonical Vec weld discharges former abstract Gram commute premise.
-- Full Gibbs density C3, complex RP, E1 and same-H remain OPEN.
import DASHI.Physics.YangMills.YMClayOriginalWilsonSpatialC3TimeMirrorBIDIExact as OriginalC3TimeMirror

-- Exact SAME original n=3 Wilson density / native side-four six-plane C3
-- source BIDI: flat canonical 4^4 site list -> original nested real sum,
-- original signed Wilson plaquettes, and native real trace-inverse donor.
-- Actual original weighted C3 and R445 mirror Gram follow conditionally
-- on that scalar donor plus closed 1024-label canonical permutation.
-- No new Gibbs/OS/Hamiltonian, full CMP119 extras, or kernel receipt.
import DASHI.Physics.YangMills.YMClayOriginalWilsonN3NativeC3DensityBIDIExact as OriginalN3NativeC3Density

-- W0 corrected source-owned CMP98-average / original F19 functional triangle:
-- keeps native R445 even/odd pair, actual 896 spectators, all original
-- fine marks and arbitrary nonlinear fine-field coarse observable Q(U).
-- CMP98 Eq.(15) source Q construction and CMP119 constrained localized
-- history equality remain explicit open physical inputs; this import
-- is a source-type regression request, not a compiler receipt.
import DASHI.Physics.YangMills.YMClayOriginalWilsonF19FineTwoMarkMomentBIDIExact as OriginalF19FineFourMoments
import DASHI.Physics.YangMills.YMClayW0OriginalF19CandidateEquation171TExact as OriginalF19ActualQFunctionalT

-- Original P0.W3 1528-plaquette source-coupling return requires the 4
-- additional ORIGINAL F19 fine marked coefficients H/FH/GH/FGH.
-- This reuses the EXISTING W0 candidate physical-fine conditional T and
-- actual 896 spectators; does not assert CMP119/122 selected physical T,
-- absolute W3, interacting OS H or Agda kernel acceptance.
import DASHI.Physics.YangMills.YMClayOriginalWilsonW3ThirdMomentF19W0BIDIExact as OriginalW3ThirdFineMoments


-- YM P0 / RH #1533 Singer k-index × original 369 zero-branch:
-- all 1024 actual Wilson links, original 1536 plaquettes, original
-- one-source F19 marked 1/F/G/FG and one source Z, with exact inverse
-- physical sorted bond permutation. t,k are chart/history labels,
-- NOT a new independent nine-dimensional Yang-Mills measure or
-- automatic CMP119/122 RG/localized T or all-scale OS mass gap.
import DASHI.Physics.YangMills.YMClayY369OriginalSingerWilsonFourMarkSourceWeldExact as OriginalY369IndexedWilsonFourMark

-- CMP102 P0: exact original master CMP109 A/B represented series source
-- and its native finite signed-row coefficient/convergence BIDI.
-- This is an import-graph regression request, NOT a pinned Agda receipt.
import DASHI.Physics.YangMills.YMClayCMP102OriginalCMP109BishopSeriesSameSourceBIDIExact as OriginalCMP102CMP109SeriesBIDI
-- Actual original G_N → G source-limit transport; G_N → 0 still OPEN.
import DASHI.Physics.YangMills.YMClayCMP102OriginalGFiniteLimitTransportExact as OriginalCMP102GFiniteLimit

-- P0 MASS GAP: reuse the existing master/native original connecting charge
-- small/large/mixed SECTOR compiler, byte-identically imported onto #1536.
-- Source-native SU(N) high-beta local-excess bound is a mathematical
-- reference, NOT an Agda proof of physical CMP116 rooted shell; the THREE
-- integrated physical source estimates remain explicit supplied hypotheses.
import DASHI.Physics.YangMills.YMClayOriginalConnectingChargeSectorWeldExact as OriginalCMP116IntegratedSectorCompiler
