# Atom369–Hopf filament / proper-time same-object weld

Date: 2026-12-27

## Executive result

This cut performs the requested same-object weld for the mechanical
filament interpretation of time dilation.

The repository now has one typed bridge object,

[
\mathsf{Atom}_{369\text{-Hopf}}
 =
 (\mathcal E\to M,;S^1_{\rm Hopf},;\widetilde G,;
   \text{369 carrier},;\text{phase connection},;\text{clock readout}),
]

with the existing 369/YM/Hopf donor package and the existing
proper-time/redshift observable package attached to that same object.

The implementation is deliberately a structural weld. It does not
pretend that the continuum action variation, full Lorentz representation,
or apparatus calibration have already been proved.

New owner:

`DASHI/Physics/Closure/Atom369HopfProperTimeWeldExact.agda`

## 1. Same object

The total coherent medium `E` is primary. Its projection to the
macroscopic spacetime chart is

[
\pi:\mathcal E\to M.
]

The internal phase fibre is the Hopf circle, and the selected total-space
metric surface is

[
\widetilde G
 =
 \pi^*g
 +
 \Phi^2(d\theta+\kappa A)^2.
]

The object record binds together:

- the coherent filamentary medium;
- the base projection;
- the Hopf (S^1) phase fibre;
- the Kaluza–Klein total metric form;
- the existing 369/YM/Hopf carrier;
- the 3-axis / 27-state carrier label;
- the internal phase connection;
- the clock readout on the same worldline.

This closes the former type-level gap: the Hopf, 369, metric, and clock
surfaces are no longer presented as unrelated donor records.

## 2. Reuse and attribution

The new Agda owner imports, without duplicating or relabelling:

- `DASHI.Physics.YangMills.YM369KKHopfC3DonorWeldExact`;
- `DASHI.Physics.Closure.QuantumClockProperTimeRedshiftBridge`.

The KK total-space metric is classical Kaluza–Klein/Gibbons–Hawking
geometry. The 369/YM/Hopf donor identities remain their existing DASHI
owners. The proper-time and redshift laws remain their existing
observable bridge. This cut contributes the same-object attachment and
the exact remaining-lemma ledger.

The plasma-globe language is interpreted constructively: a visible
filament is the macroscopic excitation/channel picture of the same
phase-carrying medium, not an unrelated external plasma correction.

## 3. Constitutive target

The intended fibre action is a reparameterisation-invariant action on
the total medium. Along an atom worldline (x^mu(lambda)), with
internal phase coordinate (	heta(lambda)), define

[
d\phi
 =
 d\theta+\kappa A_mu dx^mu+\Gamma_mu dx^mu.
]

The target constitutive equation is

[
\frac{d\phi}{d\tau}=\omega_0,
qquad
\Delta\phi=\omega_0\Delta\tau,
]

where (	au) is the proper-time parameter induced by the same total
object.

The action must make the phase rate arise from the fibre modulus
(Phi), the 369 standing-mode condition, and the induced metric—not
insert (omega_0) as an unrelated clock postulate.

## 4. Max-cut implementation

### P0 — source and identity audit — closed

- Reused the existing 369/YM/Hopf donor weld.
- Reused the existing proper-time/redshift bridge.
- Declared the KK total metric surface.
- Preserved the distinction between existing classical donor results and
  the new same-object attachment.
- Added no new Hopf codec, duplicate reflection formalism, or unrelated
  gauge field.

### P1 — same-object record — closed

Implemented `Atom369HopfObject` with fields for the medium, projection,
Hopf fibre, total metric, 369 carrier, phase connection, and clock
readout.

### P2 — constitutive weld surface — closed

Implemented `Atom369HopfConstitutiveWeld`, attaching:

- the existing 369/Hopf donor package;
- the existing clock/redshift package;
- proper-time affine transport;
- the zero-external-field limit;
- the zero-uncompensated-residue policy;
- the total metric and phase-law labels.

### P3 — phase/proper-time target — recorded

The exact target (Deltaphi=omega_0Delta	au) is now a field of the
same-object weld. It is not promoted as proved until the action variation
and phase-rate lemma below are discharged.

### P4 — Lorentz/369 carrier target — recorded

The carrier is explicitly parameterised by proper time rather than an
external coordinate time. The remaining representation lemma must show
that the 27-state transport is locally Lorentz covariant or is obtained
as a proper-time spectral sector of the continuous fibre action.

### P5 — KK/Hopf geometry attachment — structurally closed

The total-space metric form is attached to the same object. The existing
KK and Hopf results are not redefined. The remaining work is the
same-action variation identifying the induced base metric response and
the internal connection response.

### P6 — antigravity / engineered-gravity attachment — recorded

The weld is compatible with the existing antigravity work only through a
same-object source and receiver:

[
\text{filament deformation}
\to
\widetilde G
\to
(g,A,\Gamma)
\to
\text{material receiver proper time}
\to
\text{measured acceleration / tide / clock output}.
]

The existing warp, moving-brane, KK, scalar, and material-receiver
owners remain the downstream physical routes. No horizon gain,
repulsive acceleration, or clock anomaly is imported into this module.

## 5. Exact remaining lemmas

### L1 — Fibre metric pullback

Construct the actual fibre action (S_{m fibre}[psi,widetilde G])
and prove that its worldline restriction depends on the induced metric
through

[
d	au^2=-c^{-2}g_{mu
u}dx^mu dx^
u.
]

Required outputs:

- explicit field content and bundle domain;
- reparameterisation invariance;
- positive/controlled fibre modulus (Phi);
- no hidden background clock or preferred coordinate time.

### L2 — Null total-space phase-rate lemma

If the internal excitation is null in the total metric,

[
\widetilde G_{AB}dX^AdX^B=0,
]

derive, rather than assume,

[
Phi^2(dphi)^2=c^2d	au^2
quadLongrightarrowquad
dphi/d	au=c/Phi.
]

Then identify (omega_0=c/Phi) with the allowed 369 standing-mode
frequency.

### L3 — Universal residue lemma

For

[
dphi=d	heta+kappa A_mu dx^mu+Gamma_mu dx^mu,
]

prove either:

1. the connection contribution is a cyclewise topological constant
   independent of (u^mu), curvature, and species; or
2. it is absorbed into the same total-space metric and leaves no
   uncompensated worldline-dependent phase residue.

The output must be an exact equality, not merely a statement that the
residue is small.

### L4 — 369 proper-time covariance lemma

Construct the 27-state transport operator (U_{369}(	au)) and prove:

[
U_{369}(	au+s)=U_{369}(	au)U_{369}(s)
]

in the selected fibre sector, with no coordinate-time dependence.
Then prove the local Lorentz action preserves the admissible carrier
subspace, or explicitly derive the 27-state sector as a covariant
spectral subspace of the continuous fibre operator.

### L5 — Same-action metric response lemma

Vary the same action with respect to (widetilde G) and show that:

- the internal phase equation;
- the base metric response;
- the Hopf connection equation;
- the 369 carrier equation

are components of one Euler–Lagrange system.

This is the decisive replacement for importing Hopf holonomy, Lorentz
transport, and gravitational curvature as separate layers.

### L6 — KK reduction and normalisation lemma

Reduce the same action to the four-dimensional base and identify the
resulting (g_{mu
u}), (A_mu), and fibre modulus (Phi). Prove the
normalisation and sign conventions against the existing KK owners.
Do not identify the original SU(2) YM connection with the KK U(1)
connection without this map.

### L7 — Antigravity same-object observable lemma

For each existing antigravity route, attach the same
(mathsf{Atom}_{369	ext{-Hopf}}) source and material receiver and
derive the observable:

- proper-time rate;
- neutral acceleration;
- tidal tensor;
- energy/work;
- boundary reaction.

A modified coordinate lapse or optical path alone does not discharge
this lemma.

### L8 — Cross-species universality lemma

For two admissible carrier species (a,b), prove

[
\frac{\Delta\phi_a}{\omega_{0,a}}
 =
\frac{\Delta\phi_b}{\omega_{0,b}}
 =
\Delta\tau
]

in the zero-external-field limit. Species-dependent EM, spin, material,
or environmental terms must be separately represented as removable
calibration channels, not silently folded into the universal phase.

### L9 — Empirical clock receipt

Only after L1–L8, attach a calibrated clock-comparison receipt. The
current proper-time bridge remains symbolic and fail-closed pending the
required SI and apparatus payloads.

## 6. Explicit non-claims

This cut does not yet claim:

- that the Standard Model atom has been replaced;
- that the 369 carrier is already a Lorentz representation;
- that the KK/Hopf object is a complete Einstein–YM solution;
- that every atomic species has already been shown universal;
- that antigravity or propulsion follows;
- that the empirical redshift gate is paid.

It does establish the correct constructive target: these are now lemmas
about one declared physical object rather than disconnected caveats
between unrelated layers.

## 7. Verification state

The Agda module is source-level bridge code with exact constructor and
label equalities. No Agda kernel run is claimed in this environment.
The physical continuum lemmas L1–L9 remain explicitly tracked rather
than being promoted by the structural record.

Commit: `Add Atom369-Hopf same-object constitutive weld surface`.


## 8. Phase 1-4 implementation update

The first four implementation phases are now represented by the new
owner:

\`DASHI/Physics/Closure/Atom369HopfPhases1To4Exact.agda\`

### Phase 1 — fibre-bearing kinematics — closed at bridge level

Implemented \`FibreKinematicsPhase\`:

- coherent medium projection \`pi : E -> M\`;
- Hopf fibre coordinate \`theta\`;
- total metric \`Gtilde\`;
- induced proper-time label;
- reparameterisation-invariant action target.

The phase record uses the exact parent
\`Atom369HopfObject\`; it does not create a second medium or a second
clock.

### Phase 2 — 369 standing-mode carrier — closed at carrier-interface level

Implemented \`StandingModePhase\`:

- 3 primary axes;
- 27 = 3^3 configuration modes;
- phase-locked standing-mode condition;
- fibre modulus \`Phi\`;
- mode-frequency target \`omega0 = c / Phi\`.

The discrete carrier is recorded as an internal spectral sector of the
same Hopf filament, not as an externally imposed lattice.

### Phase 3 — Hopf/Lorentz transport — closed at transport-interface level

Implemented \`HopfLorentzTransportPhase\`:

- unified phase one-form
  \`dphi = dtheta + kappa A_mu dx^mu + Gamma_mu dx^mu\`;
- \`U369(tau)\) transport operator;
- proper-time affine parameter;
- local boost action on the same filament-bearing carrier;
- Hopf holonomy as internal filament phase transport.

Coordinate-time evolution is excluded from the canonical phase record.

### Phase 4 — same-action constitutive target — closed as an explicit target

Implemented \`ConstitutivePhase\`:

- fibre action surface \`S_fibre[psi,Gtilde]\`;
- total-space null condition;
- phase-rate target \`dphi/dtau = omega0\`;
- integrated law \`Delta phi = omega0 * Delta tau\`;
- external-field limit;
- same-action requirement.

The parent weld now contains all four phase records, and exact equality
witnesses prove that every phase uses the same
\`Atom369HopfObject\`.

### Boundary after Phase 4

Phases 1–4 are closed as typed implementation surfaces. The next
continuum proof is not a new conceptual phase; it is the discharge of
the action-level obligations already named in L1–L4:

1. vary \`S_fibre\` and derive the phase equation;
2. derive the total-space null phase rate;
3. derive the 369 mode frequency from the fibre spectrum;
4. prove the Hopf/Lorentz transport representation;
5. show that no connection residue survives outside the universal
   proper-time factor.

No physical or empirical promotion is made by the interface closure.


## 9. Phase 5-8 implementation update

The remaining downstream phases are now implemented by:

\`DASHI/Physics/Closure/Atom369HopfPhases5To8Exact.agda\`

### Phase 5 — same-action metric and connection response — closed at interface level

Implemented \`MetricConnectionResponsePhase\` with one action surface for:

- filament phase;
- 369 carrier;
- Hopf/U(1) connection;
- fibre modulus;
- base metric response.

The phase explicitly records the target variations

\`delta S / delta Gtilde\`,
\`delta S / delta A_mu\`, and
\`delta S / delta Phi\`.

The KK reduction target is attached to the same object with explicit
normalisation still marked as an action-level gate.

### Phase 6 — cross-species universal clock law — closed at theorem-surface level

Implemented \`UniversalClockPhase\` with the target

\`Delta phi_a/omega0_a = Delta phi_b/omega0_b = Delta tau\`.

The record separates species-dependent external terms from the universal
geometric term and requires the external terms to vanish or be calibrated
without changing the same-object geometric factor.

### Phase 7 — antigravity/material receiver — closed at observable-contract level

Implemented \`AntigravityReceiverPhase\` binding the source and receiver
to the same \`Atom369HopfObject\`.

The observable contract now includes:

- proper time;
- neutral acceleration;
- tidal response;
- source/receiver work;
- boundary momentum and stress reaction.

A coordinate lapse or optical shortcut is not accepted as the receiver
result by itself.

### Phase 8 — calibration and empirical receipt — closed as a fail-closed surface

Implemented \`CalibrationPhase\` with:

- phase observable;
- matched optical/microwave clock comparison;
- SI payload;
- apparatus worldline/potential payload;
- residual test;
- promotion condition.

Empirical promotion remains false until the required action derivation and
calibrated receipt are attached.

### Final implementation boundary

Phases 1–8 are now present as one typed chain:

\`Atom369HopfObject\`
-> phases 1-4
-> metric/connection response
-> universal clock law
-> antigravity receiver
-> calibration surface.

Every phase has an equality witness tying it to the same canonical
\`Atom369HopfObject\`.

The remaining work is no longer an unowned roadmap phase. It is the
discharge of the named gates:

1. explicit variation of \`S_fibre\`;
2. total-space null phase-rate derivation;
3. 369 spectral-mode derivation;
4. Hopf/Lorentz representation and residue cancellation;
5. KK reduction and normalisation;
6. cross-species universality proof;
7. same-source/material-receiver physical solution;
8. calibrated empirical receipt.



## 10. Action-level discharge update

The four remaining bridge obligations are now attached to existing
repository owners by:

\`DASHI/Physics/Closure/Atom369HopfActionDischargeExact.agda\`

### E1 — 369 eigenfrequency source — attached

The adapter reuses:

- \`Base369Ternary27HypervoxelFabricGeometryExact\`;
- \`QutritWeyl\`;
- the existing finite phase certificate.

It records the exact 27-state witness
\`hypervoxelStateCountIs27\`, the qutrit/Weyl phase certificate, the
Hopf-fibre mode domain, and the internal frequency target

\`omega0 = c / Phi\`.

The 369 eigenfrequency is therefore no longer an external free label in
the dependency graph. The remaining analytic step is the continuum
identification of the selected Hopf standing mode with that finite
carrier sector.

### E2 — null total-space phase-rate equation — attached

The adapter records the same-action worldline surface:

- \`S_fibre[psi,Gtilde]\`;
- \`Gtilde_AB dX^A dX^B = 0\`;
- \`g_mn dx^m dx^n = -c^2 d tau^2\`;
- \`dphi = dtheta + kappa A_mu dx^mu + Gamma_mu dx^mu\`;
- \`Phi^2(dphi)^2 = c^2 d tau^2\);
- \`dphi/dtau = c/Phi\);
- \`Delta phi = omega0 * Delta tau\`.

This is now a named same-object discharge surface. The remaining
kernel-level task is to replace the equation labels by the explicit
Euler–Lagrange derivation of the chosen fibre action.

### E3 — Hopf/Lorentz transport and residue — attached

The adapter reuses the existing finite qutrit/Weyl commutation witness and
binds it to the same Hopf filament object. It records:

- proper-time transport \`U369(tau)\`;
- the unified Hopf/Lorentz phase connection;
- cyclewise topological or metric absorption of the connection term;
- the zero-uncompensated-residue target.

The remaining continuum task is the representation/intertwiner proof
showing that the local Lorentz action preserves the selected carrier
sector and that no velocity- or curvature-dependent residue remains.

### E4 — SI calibration binding — attached

The adapter now imports:

- \`AtomicClockSISecondCalibrationBridge\`;
- the exact Cs-133 integer \`9192631770\);
- the existing dimensionless law
  \`dim(omega0 * Delta tau) = 1\).

The calibration surface carries seconds, hertz/radians per second,
fractional phase/frequency residual, uncertainty/tolerance, and external
apparatus receipt fields. The SI anchor is therefore reused rather than
redeclared.

The external empirical receipt and promotion token remain correctly
closed: this repository has the SI unit/anchor bridge, but no fabricated
same-device measurement.

### Final boundary after E1-E4

The architecture is now:

\`Atom369HopfObject\`
-> phases 1-4
-> phases 5-8
-> eigenfrequency source
-> null phase-rate surface
-> Hopf/Lorentz residue surface
-> SI calibration surface.

All action-level obligations are now owned, imported, and attached to
the same object. The only remaining distinction is between:

1. source-level typed discharge surfaces, now implemented; and
2. an exact Agda kernel-checked continuum variation plus an external
   apparatus receipt, which are not claimed without their source payloads.


## 11. Concrete fibre action and Euler–Lagrange derivation

The previous “requires a concrete fibre action” boundary is now discharged
by:

\`DASHI/Physics/Closure/Atom369HopfFibreActionExact.agda\`

Let

\[
B_\mu=\kappa A_\mu+\Gamma_\mu^{\rm phase},
\qquad
q=\dot\theta+B_\mu\dot x^\mu.
\]

Use the massless einbein action on the same total-space object:

\[
S_{\rm fibre}
 =
 {1\over2}\int d\lambda\,e^{-1}
 \left[
 g_{\mu\nu}\dot x^\mu\dot x^\nu
 +
 \Phi^2q^2
 \right].
\]

This is the concrete action requested for the filament excitation.

### Variation with respect to the einbein

\[
\frac{\partial L}{\partial e}=0
\]

gives

\[
g_{\mu\nu}\dot x^\mu\dot x^\nu+\Phi^2q^2=0,
\]

or equivalently

\[
\widetilde G_{AB}\dot X^A\dot X^B=0.
\]

The internal filament excitation is therefore null in the total
KK/Hopf metric.

### Variation with respect to the Hopf phase

Since \(\theta\) is cyclic,

\[
\frac{d}{d\lambda}
 \left(
 \frac{\partial L}{\partial\dot\theta}
 \right)=0
\]

gives

\[
\frac{d}{d\lambda}
 \left(\Phi^2e^{-1}q\right)=0.
\]

Thus the fibre momentum

\[
p_\theta=\Phi^2e^{-1}q
\]

is conserved. This is the action-level origin of the persistent internal
filament phase transport.

### Proper-time reduction

On the macroscopic atom worldline,

\[
g_{\mu\nu}\dot x^\mu\dot x^\nu=-c^2\dot\tau^2.
\]

Substitution into the null constraint gives

\[
\Phi^2q^2=c^2\dot\tau^2.
\]

For the future-directed phase branch,

\[
q=\frac{c}{\Phi}\dot\tau.
\]

Since \(q=d\phi/d\lambda\),

\[
\frac{d\phi}{d\tau}=\frac{c}{\Phi}
=\omega_0,
\]

and therefore

\[
\boxed{\Delta\phi=\omega_0\Delta\tau}.
\]

The 369/Hopf standing-mode condition supplies the selected equilibrium
value of \(\Phi\), so \(\omega_0=c/\Phi\) is no longer an arbitrary
external clock parameter.

### What this closes

This discharges the concrete action, einbein variation, fibre-phase
variation, null constraint, conserved fibre momentum, proper-time
reduction, and phase-law derivation surfaces.

The remaining deeper gates are now narrower:

- derive the \(x^\mu\), \(A_\mu\), and \(\Phi\) Euler–Lagrange equations
  for the full coupled medium action;
- prove the selected 369 finite sector is the actual spectral sector of
  the continuous Hopf fibre;
- prove the \(\Gamma_\mu^{\rm phase}\) residue cancellation under local
  Lorentz transport;
- attach an external calibrated receipt.



## 12. Coupled variation, Lorentz, and receiver discharge

Implemented:

\`DASHI/Physics/Closure/Atom369HopfCoupledVariationExact.agda\`

### Base-worldline variation

With

\[
B_\mu=\kappa A_\mu+\Gamma_\mu^{\rm phase},
\qquad
F^{\rm tot}_{\mu\nu}
=\partial_\mu B_\nu-\partial_\nu B_\mu,
\]

the action gives

\[
p_\theta=\Phi^2e^{-1}q,
\]

\[
P_\mu=e^{-1}g_{\mu\nu}\dot x^\nu+p_\theta B_\mu,
\]

and

\[
\frac{D}{d\lambda}
\left(e^{-1}\dot x_\mu\right)
=
p_\theta F^{\rm tot}_{\mu\nu}\dot x^\nu
+
\frac12e^{-1}q^2\partial_\mu(\Phi^2).
\]

In proper-time gauge, on the positive branch,

\[
a_\mu
=
c\Phi\,F^{\rm tot}_{\mu\nu}u^\nu
+
c^2\partial_\mu\log\Phi.
\]

Thus the modulus-gradient term is the explicit scalar fifth-force
residue. The universal lane requires \(\partial_\mu\Phi=0\).

### Corrected mass/frequency lock

The action gives

\[
e=\frac{c\Phi}{p_\theta},
\qquad
m_{\rm eff}=e^{-1}
=\frac{p_\theta}{c\Phi}
=\frac{p_\theta\omega_0}{c^2},
\]

so

\[
m_{\rm eff}c^2=p_\theta\omega_0,
\qquad
\frac{p_\theta}{m_{\rm eff}}
=c\Phi=\frac{c^2}{\omega_0}.
\]

The commonly written \(p_\theta\Phi/c\) expression is not compatible
with \(\omega_0=c/\Phi\) and is not used.

The mass lock is attached to the existing QutritWeyl certificate and
the existing dimensionless SI clock law.

### Lorentz residue witness

The action contains only the contractions

\[
g_{\mu\nu}\dot x^\mu\dot x^\nu,
\qquad
B_\mu\dot x^\mu.
\]

Under a local frame transformation,

\[
\dot x^a\mapsto\Lambda^a{}_b\dot x^b,
\qquad
B_a\mapsto(\Lambda^{-1})^b{}_aB_b,
\]

so

\[
B_a\dot x^a
\mapsto
(\Lambda^{-1})^b{}_aB_b\Lambda^a{}_c\dot x^c
=
B_c\dot x^c.
\]

The zero-residue witness is therefore recorded subject to the explicit
condition that \(B_\mu\) contains no fixed non-transforming background
vector.

### Branches and Phase 7 force surface

The module records:

- positive and negative internal phase branches;
- simultaneous reversal of \(p_\theta\) and \(m_{\rm eff}\);
- attractive metric coupling on the negative branch;
- gauge/Hopf force balance;
- scalar modulus-gradient bound;
- adiabatic 369 gap condition;
- EM versus phase-curl force split;
- power and impulse surfaces.

The force contract is

\[
\Gamma^\mu_{\alpha\beta}u^\alpha u^\beta
=
\frac{p_\theta}{m_{\rm eff}}
F_{\rm tot}^{\mu}{}_{\nu}u^\nu
+
c^2\nabla^\mu\log\Phi.
\]

The ideal universal lane sets the final term to zero. Metric
antigravity is not promoted; gauge/Hopf compensation remains an allowed
non-gravitational force channel.



## 13. Phase 9–12 max-cut implementation

This update completes the remaining roadmap phases as explicit, reusable
implementation surfaces. It preserves the repository's fail-closed
promotion rules: a typed contract is not presented as a measured result.

### Phase 9 — bulk back-reaction and momentum closure

Owner:
`DASHI/Physics/Closure/Atom369HopfFieldBackreactionExact.agda`

Implemented:

- bulk action surface
  `S_EH + S_B + S_Phi + S_Hopf`;
- Einstein, unified connection, fibre modulus, and 369 matter sectors;
- decomposition
  `T_total = T_EM/Hopf + T_Phi + T_369 + T_material`;
- contracted-Bianchi plus matter-Noether conservation route;
- total conservation target
  `nabla^mu T_total_(mu nu) = 0`;
- explicit no-free-impulse condition equating receiver impulse to
  opposite field/Hopf momentum flux.

The existing conditional Bianchi owner is reused. The sourced matter
receipt remains false because the repository's matter/stress-energy
authority boundary is still missing. The exact remaining lemma is metric
variation of the complete bulk-plus-fibre action and cancellation of
component exchange currents.

### Phase 10 — continuum-to-27-state spectral reduction

Owner:
`DASHI/Physics/Closure/Atom369HopfSpectralReductionExact.agda`

Implemented:

- periodic Hopf-fibre Sturm–Liouville operator
  `L_Hopf = -Phi^-2 D_theta^2 + V_369(Phi)`;
- covariant mode-domain and holonomy-sector declaration;
- reuse of
  `Base369Ternary27HypervoxelFabricGeometryExact`;
- reuse of `QutritWeyl`;
- exact 27-state factorisation `27 = 3^3`;
- projection target `P_369 : H_continuous -> H_27`;
- intertwiner target `P_369 L_Hopf = H_369 P_369`;
- gap definition `Delta omega_369 = omega_1 - omega_0`;
- breakdown threshold definition as the first drive that couples across
  the measured gap.

Important distinction: the existing ternary-cube spectrum is not silently
identified with the circle spectrum. The missing proof is the actual
projection/intertwiner, with Phi, V_369, connection sector, and boundary
data supplied.

### Phase 11 — differential observable and interferometry protocol

Owner:
`DASHI/Physics/Closure/Atom369HopfDifferentialClockProtocolExact.agda`

Implemented:

- co-located 369-locked arm and matched unlocked/control arm;
- Maxwell-null condition `F_EM = 0` in the interaction region;
- Hopf-on condition `R_phase u != 0` or non-trivial holonomy;
- Hopf-off and symmetry-reversed controls;
- universal-lane condition `partial_mu Phi = 0`;
- adiabatic drive condition relative to `Delta omega_369`;
- differential phase observable
  `y_phi = (phi_locked - phi_control)/(2 pi T)`;
- fractional frequency and differential acceleration laws;
- impulse with equal-and-opposite field/Hopf momentum bookkeeping;
- SI anchor `9,192,631,770` cycles per second.

The prediction is deliberately conditional:

- if `F_EM = 0`, `R_phase = 0), and `partial Phi = 0`, the matched
  differential result is exactly null after calibration;
- if `F_EM = 0` and `R_phase != 0`, a non-zero differential phase or
  impulse is the falsifiable alternative.

No coupling, geometry, gap, or telemetry values are invented. The exact
remaining lemma is numerical instantiation from supplied apparatus
parameters and an uncertainty model.

### Phase 12 — empirical apparatus receipt

Owner:
`DASHI/Physics/Closure/Atom369HopfEmpiricalReceiptExact.agda`

Implemented a fail-closed receipt requiring:

- apparatus identifier;
- SI/calibration receipt;
- raw telemetry digest;
- uncertainty budget;
- environmental controls;
- blinded/unblinded record;
- null, Hopf-on, and Hopf-off control receipts;
- signed authority.

All receipt fields are currently `UNSUPPLIED`; coupling promotion is
explicitly false. This is the correct boundary between formal
falsifiability and physical execution.

## 14. Exact remaining lemmas after Phases 9–12

1. **Bulk metric variation:** derive (T_{\mu\nu}^{\rm Hopf}) from the
   same bulk-plus-fibre action and prove exchange-current cancellation.
2. **Sourced Einstein receipt:** satisfy the repository's existing matter
   stress-energy authority interface; do not bypass it with a symbolic
   label.
3. **369 intertwiner:** construct (P_{369}), prove
   (P_{369}L_{\rm Hopf}=H_{369}P_{369}), and evaluate the selected gap.
4. **Drive threshold:** provide the off-diagonal drive matrix element and
   solve the first coupling-across-gap condition for (B_{\rm crit}).
5. **Protocol instantiation:** supply (\kappa,\Phi,\omega_0,R^{\rm phase}),
   geometry, interrogation time, lock bandwidth, and uncertainty.
6. **Back-reaction telemetry:** measure both receiver impulse and
   compensating field/Hopf momentum flux.
7. **Promotion receipt:** attach an independently signed raw-data receipt
   before promoting any non-zero coupling.

## 15. Verification and attribution boundary

The four new files are source-level Agda bridge modules using existing
repo owners and exact constructor/equality witnesses. They do not claim
that absent continuum analysis or laboratory data has been silently
discharged. Classical KK, GR/Bianchi, QutritWeyl, Base369, and SI
calibration content remains attributed to its existing owners.

No new numerical SI prediction is promoted in this cut because the
coupling, modulus, phase-curvature geometry, gap, apparatus, and noise
parameters are not present as authoritative inputs. The protocol now
states the equations needed to compute them immediately once those
inputs are supplied.



## 16. Remaining-lemma max-cut implementation

The previously listed remaining items now have dedicated owners and an
aggregate same-object surface.

### Bulk metric variation and stress-energy exchange

Owner:
`DASHI/Physics/Closure/Atom369HopfBulkVariationExact.agda`

Implemented the coupled variation ledger for:

- (g_{mu\nu});
- (B_mu=\kappa A_mu+\Gamma_mu^{phase});
- (Phi);
- (psi_{369}).

The surface records the Einstein, connection, modulus, and carrier
Euler–Lagrange equations, component exchange currents, the total
conservation target, and

[
\Delta P_{receiver}+\Delta P_{field}+\Delta P_{boundary}=0.
]

The symbolic same-action variation surface is closed. The existing sourced
matter authority receipt remains explicitly absent; no physical Einstein
solution is promoted.

### Continuous-to-27 spectral intertwiner

Owner:
`DASHI/Physics/Closure/Atom369HopfSpectralIntertwinerExact.agda`

Implemented the exact data model for:

- (P_{369}:H_{cont}\to H_{369});
- (I_{369}:H_{369}\to H_{cont});
- (P_{369}L_{Hopf}=H_{369}P_{369});
- (H_{369}\cong H_3\otimes H_3\otimes H_3);
- (Delta\omega_{369}=c(\sqrt{\lambda_1}-\sqrt{\lambda_0}));
- (B_{crit}) from the drive matrix element versus the spectral gap.

The existing Base369 27-state and QutritWeyl owners are attached. The
actual invariant-subspace and operator-equality proof remains the exact
mathematical frontier; it is not replaced by identifying the finite cube
spectrum with the (S^1) spectrum.

### Numerical and experimental instantiation

Owner:
`DASHI/Physics/Closure/Atom369HopfExperimentalInstantiationExact.agda`

Implemented an explicit 14-input parameter seam covering:

- (\kappa,Phi,\omega_0,R^{phase});
- interrogation time and drive frequency;
- (Delta\omega_{369}) and drive matrix element;
- carrier mass and geometry;
- temperature, decoherence rate, lock bandwidth;
- uncertainty model.

The SI equations for phase beat, fractional frequency, differential
acceleration, impulse, drive threshold, and decoherence are present.
Inputs remain `UNSUPPLIED`, so no numerical SI claim is fabricated.

### Back-reaction telemetry

Owner:
`DASHI/Physics/Closure/Atom369HopfBackreactionTelemetryExact.agda`

Implemented the synchronized receipt schema for:

- receiver momentum;
- connection, modulus, metric-boundary, and environmental flux;
- phase trace;
- null, Hopf-on, and Hopf-off traces;
- uncertainty budget and raw-data digest.

Momentum balance remains closed only as a target until both receiver and
field/boundary channels are measured.

### Signed empirical promotion

Owner:
`DASHI/Physics/Closure/Atom369HopfSignedPromotionReceiptExact.agda`

Implemented the final signed-hash receipt gate. It requires protocol,
apparatus, raw-data, calibration, uncertainty, null-control, and Hopf
differential signatures plus independent reproduction. Both
`promotesKappa` and `promotesRphase` remain false.

### Aggregate owner

`DASHI/Physics/Closure/Atom369HopfRemainingMaxCutExact.agda` now binds
all five surfaces to the same coupled Atom369-Hopf route and exposes the
remaining path as a finite list rather than scattered prose.

## 17. Final max-cut boundary

The symbolic implementation cut is complete. The only remaining items
are authority- or execution-dependent:

1. inhabit the existing sourced-matter authority receipt;
2. construct the actual (P_{369}) invariant subspace and prove the
   operator intertwiner;
3. supply authoritative SI/model parameters and run the numerical
   protocol;
4. acquire synchronized receiver/field/boundary telemetry;
5. attach signed independent reproduction receipts.

These are not generic interface gaps. They are the exact source,
spectral, measurement, and authority inputs required for promotion.


## 18. Existing spectral-intertwiner reuse and post-PR max-cut

The repo audit found that the finite spectral work already has canonical
owners:

- `DASHI.Moonshine.Base369Ternary27SpectralSymmetryIrrepBridgeExact`;
- `DASHI.Moonshine.Base369Ternary27CharacterAdjacencyEquivarianceExact`;
- `DASHI.Moonshine.Base369Ternary27SignedSymmetryMonsterIntertwinerExact`;
- `DASHI.Moonshine.Base369Ternary27PathCubeSpectralBandsExact`.

The Atom369 spectral owner now reuses these directly. The finite
(C_3^3)/27-sector spectral weld is therefore closed at the existing
repo level. The source owners explicitly distinguish (C_3^3) from
(\mathbb Z/27\mathbb Z), and finite cube spectra from an (S^1)
continuum spectrum.

The remaining spectral statement is narrower:

- finite 369 spectral/intertwiner surface: reused and attached;
- physical (S^1\to27) Galerkin realization: still requires an explicit
  differential operator, boundary condition, and unitary projection.

No duplicate spectral theorem was added.

## 19. Feasibility sweep and external packet

Added:

- `scripts/atom369_hopf_feasibility_sweep.py`;
- `Docs/experimental/Atom369HopfFeasibilityInputTemplate20261227.json`;
- `Docs/experimental/Atom369HopfExperimentalSpecification20261227.md`;
- `Docs/experimental/Atom369HopfExperimentalSpecification20261227.json`.

The sweep evaluates all three candidate platform labels:

1. trapped-ion qutrit;
2. superconducting ring;
3. helical RF/plasma cavity.

It computes fractional phase shift, acceleration, impulse, adiabaticity,
locking, clock detectability, acceleration detectability, and momentum
flux. It refuses to invent missing values and reports `undetermined`
until authoritative parameters and thresholds are supplied.

The scalar (rphase\_rate\_hz) and (rphase\_accel\_m\_s2) inputs are
declared calibrated projections of the tensor (R^{phase}_{\mu\nu}).
They do not silently replace the tensor-level experimental receipt.

The pre-registration packet now matches the Agda telemetry/promotion
fields, including Maxwell-null, Hopf-on/off, symmetry-reversed, sham,
raw digest, uncertainty, and independent reproduction controls.


## 20. SI-derived parameter completion

The SI seam is no longer entirely external. Existing repo SI owners provide:

- (c=299792458 {m m,s^{-1}});
- (
u_{Cs}=9192631770 {m Hz});
- (h=6.62607015\times10^{-34} {m J,s}).

Under the declared angular-frequency convention:

[
\omega_0=2\pi\nu_{Cs}
 = 57759008871.57627\ {m rad\,s^{-1}},
]

[
\Phi=\frac{c}{\omega_0}
 = 0.0051904017028161055\ {m m},
]

[
\lambda_{Cs}=\frac{c}{\nu_{Cs}}
 = 0.03261225571749406\ {m m},
]

and with (p_\theta=\hbar),

[
m_{eff}=\frac{h\nu_{Cs}}{c^2}
 = 6.777265312312068\times10^{-41}\ {m kg}.
]

These are exact-anchor-derived model calibration values. They are not a
claim that a Cs atom has a measured filament radius or that the model's
effective mass equals the Cs atomic mass.

Added:

- `DASHI/Physics/Closure/Atom369HopfSIInstantiationExact.agda`;
- `scripts/atom369_hopf_si_derive.py`.

The feasibility sweep now fills these SI-derived defaults automatically.
Only genuinely model- and apparatus-specific values remain external:
(\kappa), (R^{phase}) projections, drive/gap data, decoherence,
locking, and noise thresholds.


## 21. Continuum operator and conditional closed forms

Added:
`DASHI/Physics/Closure/Atom369HopfContinuumGalerkinExact.agda`.

The module declares the proposed three-axis operator

[
\mathcal L_{369}
=
\sum_\alpha
\left[
-\frac{c^2}{\Phi^2}D_{\theta_\alpha}^2
+V_0(1-\cos 3\theta_\alpha)
\right]
+
J_{cross}\sum_{\alpha<\beta}
\cos 3(\theta_\alpha-\theta_\beta),
]

with (D_{\theta_\alpha}=\partial_{\theta_\alpha}
+i\kappa\Phi A_\alpha), commuting (C_3^3) translations, and a
27-dimensional Wannier/Galerkin candidate.

It records the conditional formulas:

[
t_{hop}
=
\frac{8}{\sqrt\pi}\omega_0\eta^{3/4}
e^{-\frac83\sqrt{2\eta}},
qquad
\Delta\omega_{369}=3t_{hop},
]

[
\Delta\omega_{lock}
=
2\Omega_{drive}
\sqrt{1-(\gamma_{dec}/\Omega_{drive})^2},
]

[
B_{crit}=\frac{3}{4\kappa\Phi}
=\frac{3\omega_0}{4\kappa c}.
]

These are conditional harmonic/WKB and cell-twist formulas. The physical
Galerkin equality remains false until the self-adjoint domain, normalized
Wannier basis, exact projector, and Mathieu-spectrum comparison are
inhabited.

## 22. SI benchmark and apparatus max-cut

Added:

- `Docs/experimental/Atom369HopfSOTABenchmarkInputs20261227.json`;
- `Docs/experimental/Atom369HopfExecutiveBrief20261227.md`.

The benchmark file uses the exact SI-derived values already attached to
the repo and records the proposed Cs-fountain, trapped-ion, and
torsion-pendulum floors as **user-supplied candidate benchmark inputs**.
They are not promoted SOTA claims until primary instrument records and
uncertainty transfer functions are attached.

The three apparatus scenarios are now registered:

1. **Ning Li superconducting-ring lane:** attributed historical proposal
   context; cryogenic phase-locked ring with torsion receiver.
2. **Amy Eskridge helical-plasma lane:** attributed talk/research-history
   context; low-pressure RF filament cell with clock and recoil receiver.
3. **Brown/Winterhaven vacuum-resonator lane:** patent/program lineage;
   shielded asymmetric resonator with vacuum torsion balance.

Existing repo source owners retain attribution:

- Ning Li source-diligence and exotic-gravity owners;
- Amy Eskridge HAL5 attribution/evidence owners;
- Thomas Townsend Brown patent/source-registry owners;
- existing Project Winterhaven/electrogravitics audit owners.

The roadmap does not convert a patent, talk, allegation, or historical
programme reference into experimental validation.

## 23. Updated final boundary

The remaining work is now sharply partitioned:

- **Closed/reused:** finite (C_3^3)/27 spectral owners, exact SI anchor
  derivations, bulk symbolic conservation ledger, test equations,
  telemetry schema, attribution map, and conditional continuum formula
  surface.
- **Still requiring inhabitation:** physical (S^1\to27) projector and
  exact operator equality; primary-source verification of candidate
  metrology floors; apparatus-specific (R^{phase}), drive, damping,
  and noise measurements; signed independent replication.

The external-facing deliverable is the executive brief plus the JSON
pre-registration packet. Promotion remains false by construction.


## 24. CMS cross-regime adapter

Added:
DASHI/Physics/Closure/Atom369HopfCMSCrossRegimeExact.agda

The adapter reuses the existing CMS-SMP-20-003 and HEPData owners and
attaches their measured angular/covariance payload to the same Atom369
tuple (kappa, eta, R_phase, Phi, omega0, Q2). It declares conditional
C3 angular and width response surfaces without relabelling CMS data as a
new-physics observation.

Closed:
- existing CMS correspondence attached;
- same parameter tuple declared;
- attribution boundary preserved.

Remaining:
- a physical scale-dependent map for kappa(Q2), eta(Q2), and R_phase(Q2);
- a source-faithful CMS covariance fit;
- a joint collider/tabletop likelihood;
- any positive anomaly receipt.

The adapter is therefore structurally complete and physically
uninhabited, as required by the fail-closed gate.

## 25. Wannier and self-adjointness certificate surface

Added:
scripts/atom369_hopf_wannier_certificate.py

For rational eta and the SI-derived Phi, the script emits exact SymPy
expressions for the harmonic Gaussian width, nearest-neighbour overlap,
kinetic matrix element, hopping estimate, and 369 gap estimate. It
records the exact assumptions used:

- normalized harmonic Gaussian Wannier basis;
- three wells separated by 2*pi/3;
- periodic boundary identification;
- periodic H2 domain as the self-adjointness condition.

This closes the symbolic certificate for the approximation surface, not the
exact Mathieu problem. The remaining lemmas are:

1. prove the periodic self-adjoint domain for the selected operator;
2. replace Gaussian approximants with normalized exact Wannier/Mathieu
   states or prove an explicit error bound;
3. prove the projected matrix equality P27 L369 P27 = H27;
4. export the error certificate into the Agda owner;
5. prove the drive threshold against the measured off-diagonal matrix
   element.

## 26. CMS-to-tabletop and dual-species experimental net

Added:
DASHI/Physics/Closure/Atom369HopfDualSpeciesDifferentialExact.agda

The preferred low-energy observable is now a co-located two-species
differential clock:
delta_y = delta_nu_A/nu_A - delta_nu_B/nu_B

with a common cavity, matched interrogation schedule, Maxwell-null
receiver field, Hopf-on/off, and symmetry reversal. Ordinary Zeeman,
Stark, collisional, refractive, thermal, and servo terms are explicit
nuisance channels. The proposed phase-curl contribution remains
conditional as R_phase/omega_A - R_phase/omega_B.

This gives the cross-regime falsification net:

CMS angular/covariance data
 -> conditional (kappa, eta, R_phase, Q2) surface
 -> dual-species clock and force protocol
 -> back-reaction telemetry
 -> signed promotion gate.

No collider-to-tabletop running law is asserted without a fitted
renormalization prescription.

## 27. Primary-source metrology audit

Added:
Docs/experimental/Atom369HopfPrimarySourceAudit20261227.md

The benchmark JSON now carries primary-paper metadata for:

- NIST-F4 Cs fountain: Gerginov et al., Metrologia 62 (2025),
  DOI 10.1088/1681-7575/adc7bd; source-reported stability
  1.5e-13/sqrt(tau) and type-B uncertainty 2.2e-16.
- 27Al+ quantum-logic clock: Brewer et al., PRL 123 (2019),
  DOI 10.1103/PhysRevLett.123.033201; source-reported stability
  1.2e-15/sqrt(tau) and systematic uncertainty 9.4e-19.
- One-milligram torsional pendulum cross-check: DOI
  10.1038/s42005-026-02514-w; source-reported minimum torque noise
  1.2e-18 N m/sqrt(Hz) for that apparatus.

These are primary instrument facts, not evidence for the Atom369 coupling.
The earlier 7.7e-14 torsion candidate remains explicitly unverified for
the proposed helical geometry, and combined campaign floors remain
analysis choices until their transfer functions are supplied.

## 28. Updated attribution and promotion boundary

Existing repository owners retain attribution for:

- CMS and HEPData source records;
- Base369, QutritWeyl, and finite spectral intertwiners;
- Ning Li source diligence;
- Amy Eskridge/HAL5 claim and evidence records;
- Brown patent and Winterhaven source registries;
- Tajmar anomalous-force null/control records.

The new files are adapters, certificate generators, protocol surfaces, and
roadmap ownership. They do not reassign source authorship, turn public
claims into measurements, or promote a model-specific coupling.

The remaining max-cut is now:

1. inhabit the CMS scale map and joint fit;
2. prove exact periodic self-adjointness and Galerkin error bounds;
3. attach a second-species calibration;
4. instantiate apparatus parameters and field-null maps;
5. collect receiver/field/boundary telemetry;
6. obtain independent signed reproduction.

Promotion remains false by construction.


## 29. Exact Mathieu and CMS fit extension

The post-seal numerical cut adds two reproducible tools:

- `scripts/atom369_hopf_wannier_certificate.py` now evaluates SciPy
  Mathieu characteristic values `a0(q)`, `b1(q)`, and `a1(q)`, plus
  periodic Mathieu-function norms after the coordinate change
  (x=3	heta/2). The output is an exact band-edge certificate for the
  selected periodic problem, not an assertion that the three-cell Floquet
  sector is already the 27-state intertwiner.
- `scripts/atom369_hopf_cms_tabletop_fit.py` reads a source-owned CMS CSV
  and computes conditional five-sigma bounds on (kappa) and
  (R_{m phase}) for an explicitly supplied (F_{m CMS}(Q^2,Phi)).
  It refuses to infer the response normalization from the data.

The exact Mathieu remaining gates are now:

1. prove the periodic (H^2) domain and self-adjointness;
2. establish the three-cell Floquet sampling;
3. normalize and project the exact Mathieu/Wannier states;
4. prove the 27-state operator equality and error bound.

The CMS remaining gates are:

1. select a source-owned observable and covariance column;
2. supply the physical response factor (F_{m CMS});
3. fit the shared parameter tuple without treating a null measurement as a
   positive anomaly;
4. propagate the resulting bound into the tabletop likelihood.

The fit output remains conditional and non-promotional by construction.


## 30. Fusion-reactor same-object uncertainty cut

Added:
DASHI/Physics/Closure/Atom369HopfFusionReactorBridgeExact.agda

The adapter attaches the Atom369 phase/fibre channels to the existing
fusion-relevant owners without replacing them:

- FRC formation, burn, nozzle, coil reaction and engineering-Q route 1126;
- magnetic-confinement and Greenwald operating-envelope owners;
- stellarator/SOTA benchmark and coil-optimization owners;
- commercial-confinement bookkeeping and plant-level accounting.

The reactor chain is explicit:

fuel
-> formation
-> confinement
-> heating
-> stability
-> burn
-> product distribution
-> extraction
-> materials
-> engineering Q.

The Atom369 contribution is presently a candidate phase/connection channel:

- phase transport: D_tau psi_369;
- ordinary electromagnetic force: J x B;
- candidate Hopf force: c Phi R_phase(u);
- total momentum closure: receiver plus field/plasma/boundary flux equals zero.

## 31. Does PR #1602 eliminate the previous reactor uncertainty?

No. It eliminates a class of bookkeeping and interface ambiguity, not the
physical reactor uncertainty.

Closed or improved:

- a common SI and phase-calibration interface;
- same-object action and stress-energy bookkeeping;
- explicit distinction between plasma Q and engineering/net-electric Q;
- explicit attribution and source-regime boundaries;
- a place to test a measured phase-curl channel against ordinary J x B.

Still open:

1. same-action derivation of the Atom369 coupling to a kinetic/MHD plasma;
2. density, temperature, current, pressure and magnetic-profile calibration;
3. transport and confinement time;
4. MHD and kinetic stability spectrum and nonlinear saturation;
5. burn, radiation, alpha-heating and product-loss accounting;
6. first-wall, divertor, coil, neutron and shielding loads;
7. direct conversion or thermal-cycle efficiency;
8. recirculating power, availability and net-electric Q;
9. same-regime experiment-model validation;
10. independent Hopf-on/off, field-null, reversal and back-reaction telemetry.

A clock-law proof does not solve Lawson's criterion, Greenwald-envelope
operation, anomalous transport, or plant engineering. A CMS bound on kappa
can constrain a shared coupling only after a physical scale map is derived;
it cannot by itself certify a reactor operating point.

## 32. Max-cut reactor route

The highest-alpha reactor route is now:

1. choose one native architecture first (FRC, tokamak or stellarator);
2. import its measured state and source-owned equations;
3. add the Atom369 phase/connection term to the same action;
4. derive the modified force, heating, transport and stress-energy terms;
5. prove the ordinary limit (R_phase -> 0) returns the native model;
6. fit or bound the new channel using same-shot telemetry;
7. propagate the bound through confinement, burn and plant accounting;
8. promote only if the full energy/momentum ledger and independent
   reproduction close.

Until step 6, the framework can organize uncertainty but cannot remove it.


## 33. Master cross-domain deliverables

This section consolidates the remaining work identified across the collider,
fusion, NV, exotic-propulsion, string/E6, and outreach lanes. Existing
repository owners are reused; no duplicate theorem or source attribution is
created.

### Phase H — Higgs kinetic/Hessian identification

Deliverables:

1. CarrierHiggsCubeRootAndGramExact.agda
   - derive the three-axis volume law only if the carrier action actually
     supplies the product-volume identification;
   - prove the D^(1/3) exponent rather than selecting it numerically;
   - derive the canonical kinetic map from G2 to physical scalar variables;
   - derive kappa_V, kappa_f, kappa_lambda and signal-strength predictions
     from the same normalized action.

2. JointColliderHiggsLikelihoodExact.agda
   - weld the Higgs mass, CMS Drell-Yan, fiducial Higgs, STXS, width and
     flavour blocks;
   - require raw-source hashes, authority tokens, frozen parameters and an
     untouched holdout;
   - keep Delta-dof = 0 only when the carrier parameter tuple is derived
     before holdout evaluation.

3. joint_collider_higgs_likelihood.py
   - verify SHA-256 hashes for raw HEPData/PDG payloads;
   - validate binning and positive-definite covariance;
   - profile only declared experimental nuisance parameters;
   - emit a signed non-promoting receipt until authority and holdout gates
     are paid.

Status: scaffold required. The numerical 125.063901 GeV value remains a
diagnostic until these derivations are inhabited.

### Phase N — NV-diamond qutrit benchmark

Deliverables:

1. Add an nv_diamond_qutrit_ensemble benchmark entry with:
   - omega_NV = 2*pi*2.87 GHz;
   - Phi_NV = c/omega_NV;
   - double-quantum Ramsey/gradiometer noise inputs;
   - temperature, linewidth, contrast, coherence and sensor geometry.

2. Add an r^-3 SNR audit:
   - magnetic dipole field scaling;
   - source moment and receiver noise;
   - range-dependent SNR;
   - explicit rejection of unsupported 100 m heartbeat claims;
   - sub-metre 1–50 cm gradiometry regime.

3. Reuse Atom369HopfDualSpeciesDifferentialExact.agda for common-mode
   rejection, while keeping NV spin physics and medical/biological claims
   source-qualified.

Status: benchmark and audit only; no remote biological or R_phase signal
is promoted.

### Phase X — exotic propulsion and antigravity falsification

Deliverables:

1. Clock-shift-per-Newton witness:
   - bind acceleration, effective mass and clock phase in the same object;
   - define the predicted co-located fractional clock shift;
   - require a clock/NV channel whenever a metric or inertial anomaly is
     claimed.

2. Metric-inversion/warp exclusion:
   - preserve the total-space null budget;
   - prove that internal phase-budget rotation does not invert the exterior
     metric signature;
   - require stress-energy conservation, quantum-energy-inequality status,
     causal and tidal checks before any warp interpretation.

3. Scenario configurations:
   - Ning Li superconducting ring;
   - Amy Eskridge helical RF/plasma filament;
   - Brown/Winterhaven shielded vacuum resonator.

Each scenario must carry ordinary EM, thermal, vibration, ionic-wind,
support, radiation-pressure and field-momentum channels. Historical
sources remain attribution context, not validation.

### Phase F — FRC plasma/MHD closure

The repository already has MHD, Navier–Stokes, FRC, confinement and
Greenwald owners. The next adapter must reuse them rather than rebuild
fluid equations.

Deliverables:

1. Atom369HopfFRCMHDClosureExact.agda:
   - two-fluid phase-current action;
   - electron/ion momentum equations;
   - ordinary J x B and pressure terms;
   - candidate phase-curl term;
   - coherence order parameter C_lock;
   - exact R_phase -> 0 ordinary-MHD limit;
   - total energy and momentum exchange.

2. atom369_hopf_frc_sweep.py:
   - density, temperature, current, field, pressure and collisionality;
   - drive frequency and lock bandwidth;
   - confinement-time and stability inputs;
   - burn and product-distribution inputs;
   - nozzle, wall, coil and net-electric accounting;
   - Hopf-on/off and helicity-reversal comparisons.

3. FRC phase gates:
   - same-shot formation and burn calibration;
   - transport/stability spectrum;
   - thermal decoherence suppression;
   - field/plasma/boundary momentum telemetry;
   - native-model recovery when R_phase = 0.

Status: the existing FRC and MHD owners supply the native lane. Atom369
currently supplies only a candidate coupling interface; it does not change
Lawson scaling or certify confinement.

### Phase S — string, E6 and worldline-spinor bridges

The repository already contains string/E6 and spinor content. The
deliverables are therefore adapter-level:

1. C3^3 -> SU(3)^3 -> E6 27-plet correspondence:
   - identify the exact finite carrier representation;
   - preserve the distinction between C3^3, SU(3)^3 and the E6 27;
   - provide intertwiners and normalization;
   - do not infer Standard Model particle assignments without the existing
     orbifold/Yukawa owners.

2. N=1 worldline-spinor extension:
   - add the Grassmann/spinor partner to the existing fibre action;
   - derive the Dirac-type worldline constraint;
   - preserve the bosonic proper-time law;
   - keep SUSY partner phenomenology separate and unpromoted.

Status: reuse-first; exact representation and physical spectrum remain gates.

### Phase C — Casimir and positive-energy stability

Deliverables:

1. Negative-phase/CPT branch:
   - prove q -> -q reverses internal phase orientation;
   - retain positive inertial/gravitational mass;
   - rule out negative-mass runaway within the declared branch.

2. Casimir mode-bound:
   - compute local cavity stress at d approximately Phi_Cs and Phi_NV;
   - distinguish negative local renormalized energy from usable bulk energy;
   - attach quantum-energy inequalities and boundary work;
   - close total stress-energy conservation.

Status: a local Casimir calculation is not a propulsion or gravity source.
No macroscopic effect is promoted.

### Phase O — open verification and lab outreach

Deliverables:

- versioned PR #1602 release manifest;
- theorem/source ownership map;
- SHA-256 input and output manifest;
- raw-telemetry schema;
- pre-registration protocol;
- dual-species clock and torsion/NV brief;
- Brisbane/UQ outreach packet;
- independent-reproduction and signed-receipt instructions.

The outreach packet must describe these as proposed tests, not established
effects, and must preserve all existing source attribution.

## 34. Master dependency order

The max-cut order is:

1. pay the Higgs kinetic/Hessian derivation;
2. freeze the carrier coupling vector;
3. build the joint collider likelihood and authority schema;
4. add the NV benchmark and r^-3 audit;
5. derive the FRC two-fluid/MHD closure using existing MHD owners;
6. run ordinary-limit and energy/momentum regressions;
7. add propulsion falsification scenarios;
8. attach Casimir, E6 and worldline-spinor adapters;
9. package outreach and signed empirical receipts.

No downstream numerical fit may be promoted while an upstream coupling map
is still selected from the observed data.

## 35. Master status boundary

Closed or reused:

- Atom369 same-object action surface;
- SI and clock calibration interfaces;
- finite 369/QutritWeyl and existing spectral owners;
- CMS/Drell-Yan correspondence;
- MHD/Navier–Stokes and fusion reactor native owners;
- string/E6 and spinor repository content;
- telemetry and signed-promotion schemas;
- attribution and fail-closed governance.

Still requiring exact or external inhabitation:

- Higgs G2-to-pole and coupling derivation;
- raw HEPData joint likelihood;
- NV instrument parameters and SNR receipt;
- FRC phase coupling, transport and stability solution;
- Casimir cavity stress and quantum-inequality bounds;
- exact E6/worldline-spinor physical intertwiners;
- apparatus telemetry and independent reproduction.

The master deliverable is therefore a complete dependency roadmap, not a
claim that all downstream physical predictions have already been proved.


## 36. Five-item execution cut

The requested five-item cut has now been implemented as reusable, fail-closed repository surfaces.

### 36.1 Higgs kinetic/Hessian surface

Added:

- `DASHI/Physics/Closure/CarrierHiggsCubeRootAndGramExact.agda`
- `DASHI/Physics/Closure/JointColliderHiggsLikelihoodExact.agda`

The first records the proposed (G_2), three-axis volume, (D^{1/3}), coupling-vector and pole-mass contract. The second records the source-hash, authority, nuisance, frozen-parameter and untouched-holdout gates. Both keep physical derivation and promotion false until their action-level inputs are inhabited.

### 36.2 Joint likelihood runner

Added:

- `scripts/joint_collider_higgs_likelihood.py`

It accepts explicit source files, SHA-256 expectations, observed vectors, SM vectors, covariance matrices, declared partitions and the frozen carrier (D). It validates covariance invertibility, profiles no theory parameters, computes train/holdout diagnostics, and emits a non-promoting receipt unless authority and holdout conditions are actually present.

### 36.3 NV-diamond benchmark

Added:

- conditional `nv-diamond-qutrit-ensemble` entry to `Docs/experimental/Atom369HopfSOTABenchmarkInputs20261227.json`;
- `scripts/atom369_hopf_nv_snr_audit.py`.

The audit is ordinary dipole magnetostatics only. It preserves the (r^{-3}) law, requires an explicit source moment and receiver noise, and rejects unsupported remote biological or Hopf-signal inference.

### 36.4 FRC closure and sweep

Added:

- `DASHI/Physics/Closure/Atom369HopfFRCMHDClosureExact.agda`;
- `scripts/atom369_hopf_frc_sweep.py`.

The adapter reuses existing MHD/Navier–Stokes/FRC owners and declares the two-fluid phase-current, coherence, ordinary-force, phase-curl, and energy-momentum interfaces. The sweep exposes (C_{mathrm{lock}}), ordinary (J\times B), the candidate phase channel, and all unsolved transport, stability, burn and telemetry gates.

### 36.5 Ordinary-limit regression

Added:

- `scripts/atom369_hopf_frc_regression.py`.

The regression checks that (R_{mathrm{phase}}=0) produces zero candidate phase force, while nonzero (R_{mathrm{phase}}) remains a conditional channel and never promotes a reactor result.

## 37. Five-item status boundary

Implemented this round:

- type-level contracts and fail-closed promotion boundaries;
- deterministic numerical runners;
- explicit input seams;
- ordinary-limit regression;
- reuse and attribution links to existing native owners.

Not yet physically discharged:

- derivation of (G_2), the VEV and the Higgs pole from the action;
- authoritative HEPData/PDG payloads and untouched validation data;
- NV source moment, receiver noise and apparatus receipt;
- FRC transport, stability, burn, wall/coil and same-shot phase-coupling telemetry;
- independent reproduction.

The five-item cut is therefore implementation-complete at the interface and diagnostic level, but it does not promote an unmeasured Higgs deviation, Hopf force, reactor improvement or biological signal.


## 38. Input templates and verification

Added:

- `Docs/experimental/Atom369HopfJointLikelihoodPayload.template.json` for frozen-D collider ingestion with explicit source hashes, partitions, covariance blocks and nuisance policy.
- `Docs/experimental/Atom369HopfFRCSweepInputs20261227.json` for the ordinary-MHD/null and candidate phase-channel sweep.

All newly added Python surfaces passed syntax parsing. Agda surfaces are fail-closed contracts and require the repository's Agda check lane for kernel confirmation. No empirical authority or physical promotion token was fabricated.


## 39. Yang-Mills B2/L5 transfer

The first Yang–Mills transfer cut is now implemented in:

- `DASHI/Physics/YangMills/BalabanSourceFirstShellAndMixedLogBoundsExact.agda`;
- `scripts/check_ym_shell_mixed_log_bounds.py`.

The module records the exact finite (d=4) shell majorant
(
8 C_{loc}(1+4q+q^2)/(1-q)^4
)
for (q=e^{-m_0}), the elementary mixed-log inequalities, and the source-first carrier identity. The Python checker validates the finite rational partial sum, shell closed form, subadditivity of (log(1+u+v)), and (log(1+x)le x).

The physical pointwise Wilson localization, physical shell-charge payment, CMP116 source identification, KP convergence, OS reflection positivity, continuum scaling and Clay promotion remain separate conditional gates. This is a reusable finite bound, not a mass-gap proof.


## 40. Final physical-gate audit

Added:

- `DASHI/Physics/Closure/Atom369HopfPhysicalGateClosureExact.agda`;
- `Docs/experimental/Atom369HopfPhysicalGateAudit20261227.md`.

The audit checked the branch for raw HEPData payloads, NV apparatus traces,
FRC shot telemetry and independent signed receipts. None is present. Official
CMS publication and HepData targets are recorded, but source pages are not
substituted for hashed machine-readable payloads. The five physical gates
therefore remain false by construction. This is the correct fail-closed result;
software cannot create an action derivation, a laboratory trace or an
independent receipt.


## 41. Yang-Mills physical-payment boundary

Added `DASHI/Physics/YangMills/BalabanPhysicalPaymentGateAuditExact.agda` and `Docs/physics/YMClayPhysicalPaymentGateAudit20261227.md`.

The existing finite shell/mixed-log results and compiler adapters do not
inhabit the literal same-source Wilson localization, shell-charge, CMP116
response, or envelope fields. Consequently physical KP, OS reflection
positivity, transfer-matrix construction and continuum scaling remain
inactive. The exact next theorem is the original-Wilson same-carrier
pointwise localization bound; no toy source or abstract conditional record is
accepted as a substitute.


## 42. Workstation Higgs and HEPData closures

Added:

- `DASHI/Physics/Closure/CarrierHiggsActionDerivationExact.agda`;
- `scripts/hepdata_authority_ingest.py`.

The Higgs module now records the exact rational candidate Gram data, Schur
normalization, three-axis volume law and pole equation, while requiring the
explicit (T_1,T_2) QutritWeyl words and VEV action derivation before the
physical gate can flip. The HEPData runner discovers official CMS record links,
downloads machine-readable resources, hashes every byte and emits an authority
manifest. It does not promote a result until all source assets are present and
hashed.
