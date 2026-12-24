# NS369 Vortex-Fossil Producer Bridge — Roadmap and Remaining Lemmas

Date: 24 December 2026  
Branch: agent/vortex-fossil-369-producer-bridge-20261224  
Owner: DASHI NS369 producer/interface lane  
Status: finite producer-interface bridge is source-written and attached to the physics closure import graph; Agda kernel acceptance is pending.

## 1. Scope and attribution

The external motivating hypothesis is:

- Lays Schneider, Mike Wofsey and L. Merritt, Coherent Vortices in the Mantle: A Scaling Theory for LLSVPs and the Iceland Plume, Qeios, 10 July 2026, https://www.qeios.com/read/PAQZHD

The mantle-vortex, fossilisation, LLSVP, Iceland, and geological interpretation claims remain Schneider, Wofsey and Merritt's external claims. This roadmap does not present them as DASHI results.

Retained prior-art owners:

- Fabian Waleffe, The Nature of Triad Interactions in Homogeneous Turbulence, Physics of Fluids A 4 (1992), 350–363, DOI 10.1063/1.858309, for helical-triad transfer.
- Serre, Linear Representations of Finite Groups, GTM 42 (1977), DOI 10.1007/978-1-4684-9458-7, for orbit/stabiliser vocabulary.
- Duta, Cassarà, Silvestri and Liò, Sheaf Hypergraph Networks, arXiv:2309.17116, DOI 10.48550/arXiv.2309.17116, for the general stalk/restriction pattern.
- Atiyah, Topological Quantum Field Theory, IHÉS 68 (1988), DOI 10.1007/BF02698547, for boundary/gluing vocabulary only.

DASHI-owned content is limited to the stated cross-domain composition, finite carrier instantiation, source-written lemmas, tests, and explicit boundaries.

## 2. Existing reused owners

The bridge reuses:

- BalancedTernaryAntipodalOrbitExact and BalancedTernaryAntipodalResidualCodecExact;
- Base369Ternary27SignedSymmetryMonsterIntertwinerExact;
- TrialecticThreeCellHyperformSynthesisExact;
- TernaryComparisonSynthesisExact and TernarySynthesisCellComplexExact;
- TypedHyperfabricCore and TypedHyperfabricPantsGluingBridgeExact;
- NSCross369OrientationBridgeExact and the NS369/R734/R92 owners.

New source:

DASHI/Physics/Closure/NS369VortexFossilProducerBridgeExact.agda

## 3. Current finite bridge

The current producer is

[
P=(x_+,x_-,s,epsilon),
]

where x+ and x− are input cells, s is the synthesis cell, and epsilon is the relational orientation residual.

Already source-written:

- vertical reflection;
- horizontal reflection;
- antipodal involution;
- residual involution;
- producer equivariance;
- producer/369-carrier round trips;
- explicit non-promotion boundaries for the vortex hypothesis and Clay NS.

The bridge is an interface construction. Its current G consumes a relational residual containing the synthesis cell; it does not yet compute that cell from a specified physical interaction of x+ and x−.

## 4. Roadmap and exact remaining lemmas

### P0 — Source, ownership and graph lock

Deliverables:

- retain Schneider et al. as the external vortex-fossil source;
- retain Waleffe and the existing DASHI owners;
- keep the new module attached to the physics closure graph;
- do not import or edit ESD surfaces;
- record source-written versus kernel-accepted status.

Status: implemented at documentation/import level.

### P1 — Typed admissible producer contract

Define an AdmissibleProducerInput(x+, x−, r) record containing the selected input cells, relational residual, realised branch channels, InterfaceMatch, and provenance receipt.

Exact lemmas:

1. producerInputsRecover  
   inputs(G(w)) = (x+, x−).

2. producerResidualRecovers  
   residual(G(w)) = r.

3. transportAdmissibility  
   every admitted symmetry g transports an admissible witness w to an admissible witness g·w.

4. witnessedProducerEquivariant  
   G(g·w) = gP(G(w)).

Status: open. The current bridge proves only the carrier-level version.

### P2 — Generated reflection/antipodal action

The three generator involutions exist. The generated action object and quotient descent remain open.

Exact lemmas:

1. actionClosure

   actPoint(g ∘ h, x) =
   actPoint(g, actPoint(h, x)).

2. residualActionClosure

   actResidual(g ∘ h, r) =
   actResidual(g, actResidual(h, r)).

3. producerActionClosure

   actProducer(g ∘ h, P) =
   actProducer(g, actProducer(h, P)).

4. producerQuotientDescent

   P ~P P' implies gP(P) ~P gP(P').

Status: partially implemented.

### P3 — Actual synthesis law

This is the central remaining gap. The current bridge stores s in r; it does not compute s.

Deliverables:

- locate and reuse the existing admissible synthesis-rule owner;
- instantiate it on the 27-cell carrier;
- define G from the two input states and relational fibre;
- preserve the comparison boundary that generated the synthesis.

Exact lemmas:

1. totalSynthesis  
   For every admitted pair, an admissible synthesis witness exists, or the precise partial domain is stated.

2. comparisonBoundaryRetained  
   comparisonBoundary(G(x+, x−, r)) =
   comparisonBoundary(x+, x−).

3. synthesisEquivariant  
   S(gx+, gx−, gr) = gS(S(x+, x−, r)).

4. synthesisCellMatchesRule  
   synthesisCell(G(x+, x−, r)) = S(x+, x−, r).

5. synthesisNonCollapse  
   the synthesis cell is not definitionally identified with either input in the general case, while allowing special fixed-point cases.

Status: open and highest priority.

### P4 — 369 carrier and residual factorisation

Once P3 computes s, make the 369 carrier the authorised coarse producer surface.

Exact lemmas:

1. producerReconstruction  
   rebuild(projection(P), residual(P)) = P.

2. consumerFactorisation  
   for each declared consumer q, q(P) =
   qbar(projection(P), residual(P)).

3. residualNecessity  
   consumers depending on orientation cannot factor through the bare carrier but do factor through the carrier plus residual.

4. actionCompatibility  
   projection(gP P) = g369 projection(P), and residual(gP P) = gr residual(P).

Status: carrier round-trip is implemented; consumer-specific factorisation is open.

### P5 — Hyperfabric seam and admissible gluing

Use the existing TypedHyperfabricPantsGluingBridgeExact owner.

Exact lemmas:

1. sectionCompatibility  
   restrict(v,e)(v*) = e*.

2. channelRealisation  
   every selected producer edge stalk has a branch-channel realisation.

3. interfaceMatch  
   the two realised channels satisfy the existing InterfaceMatch.

4. seamToProducer  
   an admitted seam yields an AdmissibleProducerInput.

5. provenancePreservation  
   gluing preserves input-edge provenance and does not erase path memory.

Status: generic owner exists; vortex-specific channel realisation is open.

### P6 — Conditional fossilisation/locking

This is the physical interpretation layer and remains conditional.

Define a locking transition

[
L:(P_{m fluid},T,C,phi)	o P_{m locked}.
]

Exact lemmas:

1. lockingTransition is well-typed on the admitted domain.
2. producerGeometryPreserved under the declared locking hypotheses.
3. lockingMonotonicity for an explicitly defined stability measure Lambda.
4. trappingPersistence: P0 in V implies Pt in V for the stated invariant set V.
5. residualTransportThroughLocking.

Status: not started. No physical persistence claim is currently made.

### P7 — NS/Boussinesq attachment

Attach the finite producer to vorticity, shear, temperature, composition and
phase fields without claiming a global Clay solution.

Exact lemmas:

1. physicalCarrierAttachment  
   attach(P) = (omega, sigma, T, C, phi).

2. orientationCompatibility  
   attach(gP P) = gphysical attach(P).

3. sameObjectSourceCompatibility  
   the finite 369 source and selected physical operator are the same object before transport.

4. continuumBridge  
   cutoff, measure and normalisation limits are explicitly supplied.

Status: open. Existing NS orientation and finite-triad material are supporting
owners, not this attachment theorem.

### P8 — Verification and promotion

Required receipts:

- Agda kernel check of producerEquivariant;
- Agda kernel check of producerActionInvolution;
- Agda kernel check of both 369 round trips;
- P1 admissibility transport receipt;
- P3 actual synthesis receipt;
- P5 seam-realisation receipt;
- P6 persistence receipt, if constructed;
- P7 same-object physical attachment receipt, if constructed.

No physical or Clay claim is promoted without its own receipt.

Status: pending.

## 5. Pareto order

The shortest honest path is:

1. P1: make admissibility explicit.
2. P2: close the generated action interface.
3. P3: make G compute the synthesis cell.
4. P5: attach the existing typed seam.
5. P4: prove consumer-specific 369 factorisation.
6. P6: add conditional locking/persistence.
7. P7: attempt the NS/Boussinesq attachment only after the same-object source
   obligation is paid.

Do not spend priority on another antipodal codec, reflection formalism,
hyperfabric seam formalism, unrestricted Clay NS, or empirical promotion of the
external vortex hypothesis.

## 6. Bottom line

The finite symmetry, equivariance, 369 carrier, computed producer, typed seam,
consumer factorisation, conditional locking, and finite same-object source weld
are present on the branch. The remaining boundary is the continuum upgrade:
identifying this exact finite source with a literal rotating-Boussinesq mantle
operator and paying its physical coefficient/stability receipts.

The analytical challenges are now represented as falsification predicates, not
as unproved universal disproofs. The correct claim is therefore a complete
finite relational weld with a conditional physical attachment—not a theorem
that Schneider's literal geophysical hypothesis is true or false.


### P9 — Analytical falsification boundary

The Rhines, potential-vorticity, Rayleigh–Taylor/Kelvin–Helmholtz and Arrhenius
arguments are now formalised as explicit predicates in
DASHI/Physics/Closure/NS369VortexFossilAnalyticalFalsificationExact.agda.

This lane deliberately does not promote:

- a Rhines scale into a universal inverse-cascade ceiling;
- layer thinning into automatic PV destruction;
- Arrhenius temperature dependence into an automatic viscosity contradiction;
- a finite producer weld into a physical mantle witness.

Exact remaining lemmas:

1. evaluatedRhinesObstruction: evaluate the selected operator, geometry,
   forcing, friction and coefficient source, then decide whether the target
   coherent-vortex regime is excluded.
2. phaseTransitionPVObstruction: solve the stated PV/baroclinic evolution
   through the supplied phase-transition and locking map.
3. coupledRheologyExclusion: attach RT, KH, rheology and slab-history data to
   the same object and decide the residence-time stability predicate.
4. producerLockParameterWitness: discharge
   tau_adv < tau_seg < tau_cryst << tau_diff together with buoyancy, shear,
   torque and producer-preservation bounds.
5. continuumSourceIdentification: identify the finite source with the selected
   rotating-Boussinesq continuum operator before any physical conclusion.

Status: predicates formalised; physical coefficient and operator receipts open.
See Docs/physics/NS369VortexFossilAnalyticalFalsification20261224.md.

### P10 — Cultural/geological non-attachment boundary

Schneider's Atlantis, Mu, megalithic-alignment and related cultural claims are
not evidence for the NS369 producer or its continuum attachment. They remain a
separate external-claim lane requiring their own provenance, geographic null
models, multiple-testing correction and geological/linguistic evidence.

No priority is assigned to promoting that lane into the physical formalism.
The exact boundary is:

culturalClaim -> NS369Producer is not an admitted transport without a
source-specific evidence witness.

Status: explicitly non-attached.\n### P11 — Literal rotating-Boussinesq operator and receipts\n\nThe finite source is now identified with a literal rotating-Boussinesq\noperator schema in\nDASHI/Physics/Closure/NS369VortexFossilContinuumReceiptExact.agda.\n\nPaid:\n\n- the momentum, incompressibility, thermal, compositional and phase\n  equations are explicit;\n- the finite producer is mapped to a same-object finite continuum sample;\n- the source paper's geometric scale is recorded without misrepresenting it\n  as a complete coefficient table;\n- the physical receipt frontier is explicit.\n\nStill open:\n\n1. source-specific coefficients on one declared domain;\n2. PV evolution through crystallisation;\n3. Rhines regime evaluation with forcing and friction;\n4. same-object RT/KH stability history;\n5. pressure/temperature/composition rheology;\n6. locking ordering and persistence;\n7. continuum field/operator equality.\n\nStatus: operator identification paid at the contract level; physical\ncontinuum equality and all numerical receipts remain open.\n### P12 — Conditional bundle completion\n\nThe seven-way conjunction now has a completed conditional witness in\nNS369VortexFossilContinuumReceiptExact.agda.  Under one supplied continuum\nwitness assumption, all of the following are discharged:\n\nCoefficient ∧ PV ∧ Rhines ∧ RT/KH ∧ Rheology ∧ Locking ∧ ContinuumOperatorEquality.\n\nThis is a conditional receipt theorem.  It does not claim that the source\npaper or Earth supplies the witness.\n\nThe pure-thermal diagnostic is also recorded: with L approximately 3e6 m,\nthe selected Rhines target requires U approximately 180 m/s, while the\nRo_c = 0.1 geostrophic bound gives approximately 44 m/s.  Under those\ndefinitions, the literal pure-thermal target is not admitted.  Completion\ntherefore requires either an additional forcing mechanism or the\nrelational/compositional producer interpretation.\n\nStatus: conditional bundle paid; empirical Earth bundle rejected as\nunestablished, with a pure-thermal incompatibility receipt recorded.
### P13 — Literature-backed route selection

The receipt module now records external literature witnesses for:

- resonant lunar tidal forcing of a core–BMO interface;
- centrifugal degree-2 thermochemical segregation;
- core-exsolution compositional pile formation;
- model-dependent viscosity contrast and two-pile stability ranges;
- rotating BMO dynamo constraints.

These receipts complete route selection, not the empirical Schneider claim.
The tidal result is linear and its principal theory omits Coriolis; the
centrifugal and rheology results concern thermochemical structures rather than
frozen velocity fields. Attribution remains with the cited authors.

Status: alternative-route literature receipts attached; physical continuation
still requires a same-object numerical/continuum witness.\n### P14 — Tidal rotating-Boussinesq continuation\n\nThe literal frozen-velocity-vortex reading is now superseded as the default\ninterpretation.  It may be reopened only by the new\nNS369VortexFossilTidalRotatingBoussinesqContractExact.agda contract.\n\nThe contract retains Coriolis, nonlinear advection, degree-2 tidal forcing,\nfinite amplitude, viscous damping, phase-front coupling, same-object source\ntrace and dynamo compatibility as separate obligations.\n\nExact remaining lemmas:\n\n1. rotating degree-2 mode existence with Coriolis retained;\n2. finite-amplitude nonlinear continuation;\n3. viscous resonance width and phase-lag bound;\n4. coupling to crystallisation and composition;\n5. same-object trace from the finite NS369 source;\n6. coupled magnetic Reynolds/conductivity/thermal-history receipt.\n\nStatus: tidal route literature-supported; rotating nonlinear continuum and\ndynamo receipts open. Relational thermochemical route remains the admitted\nformal interpretation.\n### P15 — Explicit Pi369 continuum projection\n\nThe target of sameObjectTrace is now pinned by\nNS369VortexFossilProjection369Exact.agda.\n\nIt defines the three weighted channels I1, I2 and I3; odd dead-zone\nquantisation into Carrier 27; quarter-turn and inversion parity receipts;\ninterval threshold-clearance obligations; and conditional producer equality\nplus synthesis noncollapse.\n\nThis is the correct predecessor to the radii-polynomial PDE certificate:\nthe continuum proof now has an exact discrete target.\n\nStatus: projection contract source-written; analytic integral intervals,\nvalidated parity and noncollapse receipts remain to be supplied.\n### P16 — Rational radii-polynomial certificate\n\nThe PDE-to-projection certificate contract is now source-written in\nNS369VortexFossilRadiiPolyCertificateExact.agda.\n\nIt reuses the repository's rational interval carrier and defines:\n\n- Galerkin cutoffs, decay weight and Y0/Z0/Z1/Z2/r0 input;\n- exact rational radii polynomial;\n- proof-carrying positivity, weight and negativity obligations;\n- linear I1/I2 and quadratic-helicity I3 error formulas;\n- transport to Pi369IntervalBundle;\n- conditional continuation and same-object trace discharge;\n- a synthetic degree-two benchmark interface.\n\nThe remaining numerical deliverable is external certificate generation:\nproduce the rational Galerkin center, validated tail bounds and channel\nintervals, then instantiate the proof fields. No continuum measure theory is\nduplicated inside Agda.\n\nStatus: certificate schema complete; numerical Galerkin/radii data open.
### P17 — External rational certificate generator

`scripts/generate_ns369_radii_poly_certificate.py` now emits the complete
certificate tuple as exact numerator/denominator JSON using
`fractions.Fraction`.

The synthetic degree-two benchmark is self-tested with:

- `p(r0) = -699/100000 < 0`;
- positive radius and `nu > 1`;
- `I1` positive, `I2` negative and `I3` positive intervals;
- all three threshold-clearance flags true.

This is a pipeline certificate, not an Earth/PDE result. The physical
generator boundary is now explicit: replace the synthetic Galerkin centre,
validated residual/tail bounds and channel values with external
Fourier–Chebyshev–spherical-harmonic interval output, then instantiate the
Agda proof fields.

Status: deterministic external generator complete; physical numerical input
open.

### P18 — Certificate formula repair and Agda data emission

Two certificate-layer bugs are repaired:

- helicity uses the full `xbarNorm`, not `I3Center`;
- channel error extraction returns error radii, not upper endpoints.

The Python generator now emits `xbar_norm` and can write an Agda adapter
containing exact `RadiiPolyInput` data plus the decidable input-check theorem.

Status: formula boundary repaired; synthetic data emission complete;
external Galerkin interval proofs remain the only numerical input.
\n### P19 — Proof lifting; kernel check deferred\n\nThe Boolean radii check now lifts to a full `RadiiPolyCertificate` through\n`verifyRadiiPolyInput→Certificate`. The Agda exporter emits that constructor\nrather than stopping at raw input data.\n\nPer current execution policy, kernel checking is deferred. The next check\nmust cover the generated synthetic witness and the full `Everything.agda`\nclosure graph, with no promotion before the receipt is recorded.\n\nThe FCSH Galerkin solver remains a separate physical numerical deliverable;\nit is not started in this patch.