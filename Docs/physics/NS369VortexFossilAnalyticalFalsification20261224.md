# NS369 Vortex-Fossil Analytical Falsification Boundary

Date: 24 December 2026  
Branch: agent/vortex-fossil-369-producer-bridge-20261224

## Purpose

This document records the analytical challenges raised against a literal
“frozen planetary hurricane” reading of Schneider, Wofsey and Merritt's
vortex-fossil hypothesis. It does not convert plausible scaling arguments into
theorems without the missing model and coefficient receipts.

The external mantle-vortex and geological claims remain the authors' claims.
DASHI contributes the producer-first formal interface, the finite 369 carrier,
and the explicit separation between structural compatibility and physical
realisation.

## What is now formalised

DASHI/Physics/Closure/NS369VortexFossilAnalyticalFalsificationExact.agda
contains four source-level predicate families:

1. rotating Boussinesq parameter admission (Ek, Ra, Ro_c, L_R, and
   locking conditions);
2. Rhines-scale/regime exclusion;
3. potential-vorticity and layer-collapse evolution;
4. coupled Rayleigh–Taylor, Kelvin–Helmholtz, rheological and
   producer-preserving-lock conditions.

The canonical boundary has all numerical and physical-admission receipts set to
false. This is an honest open witness, not a failed type: the predicates are
inhabited as an interface, while the physical coefficient witness remains to
be supplied.

## Correct status of the three proposed “proofs”

### Rhines

A computed L_R below the proposed target can exclude the selected coherent
vortex regime under the specified rotating-flow model, with its beta geometry,
forcing, friction, velocity scale and boundary conditions fixed.

It does not by itself prove a universal inverse-cascade ceiling, forbid every
large coherent vortex, or force zonal jets in every spherical rotating regime.
The remaining lemma is a model-specific exclusion theorem:

evaluatedRhinesObstruction :
  physicalCoefficients -> targetScale > L_R ->
  not admittedCoherentVortexRegime

with the regime and coefficient source explicit.

### Potential vorticity

The shallow-water relation q = (zeta + f) / H and a trajectory H(t) -> 0 do
not alone determine the sign or fate of relative vorticity. The baroclinic
source, compressibility/anelastic corrections, phase-change map, boundary
fluxes and lock time must be fixed.

The remaining lemma is:

phaseTransitionPVObstruction :
  suppliedPVModel -> suppliedLockMap -> controlledTorque ->
  not producerPreservingKinematicLock

or, if the physical model permits a compositional lock without preserved
velocity, the result must say so explicitly rather than claim kinematic
vortex survival.

### Rheology and Arrhenius

Temperature-dependent viscosity is one term in a coupled stability problem.
A hot, dense pile can have competing compositional, pressure, grain-size,
melt-fraction, stress and geometry effects. Arrhenius temperature dependence
alone does not prove that the required viscosity ratio is impossible.

The remaining lemma is:

coupledRheologyExclusion :
  suppliedRTModel -> suppliedKHModel -> suppliedRheologyHistory ->
  not fourGyrPersistence

with the density contrast, viscosity law, strain history and residence time
all attached to the same object.

## What the finite weld now allows us to say

The finite DASHI formalisation supports the following bounded statement:

- the producer-first relational schema is structurally coherent;
- the producer need not be identified with either input face;
- the 369 carrier may classify the synthesised producer and its residual fibre;
- a locking map may preserve the producer invariant without preserving a
  literal velocity field;
- none of this establishes that Earth's mantle supplies the required
  rotating-Boussinesq coefficient witness.

Therefore the naive literal reading is now a falsifiable physical sub-hypothesis,
not a hidden prerequisite of the finite formalism. The formalism neither
rescues it by analogy nor refutes it by an uninstantiated estimate.

## Exact physical receipts still required

1. A source-specific coefficient table for Omega, beta, L, U, nu, kappa,
   Pr, Ra, Ro_c, density, composition and phase fraction.
2. A specified spherical/anelastic/Boussinesq operator and boundary conditions.
3. A Rhines-regime calculation with forcing, friction and geometry.
4. A PV evolution calculation through crystallisation and the declared lock
   map.
5. A coupled RT/KH/rheology calculation over the stated residence time.
6. An ordering witness for tau_adv < tau_seg < tau_cryst << tau_diff.
7. A same-object map from the finite source to the selected continuum operator.
8. A continuum limit or an explicit finite-scale claim; no silent promotion
   from finite producer to planetary mantle theorem.

Until these receipts exist, the correct status is:
**finite producer weld complete; continuum physical attachment conditional;
literal vortex-fossil truth undecided.**
\n## Literal operator identification\n\nThe finite source is now connected to the explicit operator contract in\nDASHI/Physics/Closure/NS369VortexFossilContinuumReceiptExact.agda:\n\ndt u + (u dot grad)u + 2 Omega cross u = -grad p/rho0 + nu Laplacian u\n+ alpha g T ez - betaC g C ez, with div u = 0, coupled to thermal,\ncompositional and phase equations.\n\nThe same-object statement paid here is deliberately precise: the finite\nproducer is the finite sample of the declared operator source. It is not a\nclaim that a nontrivial planetary PDE solution has been constructed.\n\nThe source paper gives an adjusted geometric scale of approximately 3e6 m\nand proposes rotating-convection scaling tests, but does not supply a\ncomplete source-specific coefficient table or solved field. Therefore the\ncoefficient, PV, Rhines, RT/KH, rheology and locking receipts remain named\ncontracts, not promoted physical facts.\n\nThe promotion rule is conjunctive: no physical vortex-fossil claim is\nadmitted until the continuum operator equality and every listed receipt are\ntrue for the same object and declared domain.\n## Conditional completion\n\nThe full conjunction is now discharged conditionally:\n\nCoefficient ∧ PV ∧ Rhines ∧ RT/KH ∧ Rheology ∧ Locking ∧ ContinuumOperatorEquality.\n\nThe assumption is explicit: one declared continuum field, coefficient table,\nphase-front solution, instability history, rheology history and same-object\nsource trace are supplied.  The Agda record sets every receipt to paid under\nthat assumption and proves the aggregate boolean true.\n\nThis does not promote the assumption to Earth data.\n\n## Pure-thermal diagnostic\n\nFor the selected target scale L approximately 3e6 m, the stated Rhines\nrequirement is approximately U = 180 m/s.  The stated geostrophic Rossby\nconstraint at Ro_c = 0.1 gives approximately U = 44 m/s.  Thus the pure\nthermal simultaneous witness is not admitted under those definitions.\n\nThe remaining physically coherent routes are therefore:\n\n- add and independently receipt a nonthermal forcing mechanism; or\n- interpret the producer as a relational/compositional fossil whose invariant\n  is locked, without claiming a frozen planetary velocity vortex.\n\nThe formal bundle is complete conditionally; the literal Earth realisation is\nnot.