# TG183 — compact nonlinear toron control and original periodic center selection

14 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry #1589
1d94161b23d78ca31f6ead4d08e3cb4ee84bc65f. Reuse [TG182 NP1–5](YMClayP408NeutralOpenPatch20261214.md),
[TG181](YMClayP408MagneticBlockSaturation20261214.md),
[TG177](YMClayP408OuterShellResummation20261214.md) and
[TG143](YMClayP408TerminalBandCut20261214.md).
Wilson, Confinement of quarks, DOI 10.1103/PhysRevD.10.2445;
Lüscher, Some analytic results concerning the mass spectrum of Yang-Mills
gauge theories on a torus, Nucl. Phys. B219 (1983) 233–261,
https://www.sciencedirect.com/science/article/pii/0550321383904364.
Related prior art: Claude (Anthropic), operated by Juan Ospina, Certified
spectral bounds for Lüscher's zero-mode Hamiltonian of small-volume SU(2)
Yang–Mills theory, rStation 3 Dec 2026 v1,
https://rstation.ai/problems/yang_mills/papers/7, B1–B3 and C1.
This unrefereed source derives a noncompact transverse uncertainty
bound and reports certified zero-mode gap bounds with a conditional
continuum bridge; no certification is independently adopted here.
Classical spherical integration by parts, harmonic oscillator form
inequalities, compactness and min-max; center electric flux is standard
't Hooft finite-volume symmetry. Preserve donor/JMD/reviewer provenance
per Docs/SourceAttributionPolicy.md. New attachment: explicit compact
rotor uncertainty inequality and characterwise blow-up limit, and the
static sector-mixture cancellation in the existing signed filter.
The rotor is NOT a compression or spectral limit of the full isotropic
Wilson transfer proved in this note.

## CT1. Exact nonlinear periodic constant-link magnetic action

For U=(u0,u), V=(v0,v) unit quaternions, the scalar part of UVU^-1 V^-1
equals the Euclidean inner product of UV and VU. Their difference is
(0,2 u cross v), giving exactly

    s(U V U^-1 V^-1)=2 |u cross v|^2.

On the spatial periodic N_s^3 lattice with all links in each orientation
equal to U_i, the full spatial Wilson deficit is
2 N_s^3 sum_(i<j) |u_i cross u_j|^2. No Taylor approximation is involved.
Classical commuting valleys remain exactly flat even for noncentral
holonomies. The homogeneous restriction is a subset of configurations,
not a conditional marginal or a closed physical invariant Hilbert space.
It does not include nonconstant spatial modes.

Define the compact homogeneous rotor on L2((S^3)^3,Haar) with unit round
sphere Laplacians

    H_tau = -sum_j Delta_j + tau^2 sum_(i<j)|u_i cross u_j|^2.

This chosen kinetic normalization is an auxiliary Hamiltonian model with
the exact homogeneous magnetic potential, not an identity for -log K.
Restrict to simultaneous conjugation invariants and, separately, the
eight characters of independent center flips U_i -> -U_i.

## CT2. Exact global transverse uncertainty on compact rotors

For fixed u_i !=0 let w be the squared projection of the four real
coordinates of U_j onto the two imaginary axes perpendicular to u_i.
Then |u_i cross u_j|^2=|u_i|^2 w. On unit S^3,

    |grad w|^2=4w(1-w),    Delta w=4-8w.

For any smooth psi, completion of the square with grad psi + alpha psi
grad w and integration by parts gives

    -Delta + t^2 w >= alpha Delta w-alpha^2 |grad w|^2+t^2 w
                    = 4 alpha+4 alpha^2 w^2

when alpha>=0 and t^2=4alpha^2+8alpha. Thus in quadratic forms

    -Delta + t^2 w >= 2 sqrt(4+t^2)-4.               (CT1)

The u_i=0 case follows with zero potential and zero right side. No chart,
boundary or nonzero lower bound on |u_i| is needed. The axis need not be
chosen smoothly since the inequality is applied with U_i fixed and
integrated by Fubini; derivatives act on U_j only.

Use half the total kinetic term, assigning 1/4 of -Delta_j and half
of each pair potential to every ordered pair i != j. The remaining
half kinetic is kept. Each ordered pair contributes at least
(1/4)(2 sqrt(4+2 tau^2 |u_i|^2)-4). Each i occurs twice. Therefore

    H_tau >= (1/2)(-sum Delta_i)
             + sum_i (sqrt(4+2 tau^2 |u_i|^2)-2)
          >= (1/2)(-sum Delta_i) + sqrt(2) tau sum_i |u_i|-6.   (CT2)

This is an exact global compact form inequality. Nonzero imaginary
parts in commuting valleys pay transverse kinetic energy, despite
zero classical magnetic action there. For a normalized state with
energy <=C tau^(2/3), the expectation of sum |u_i| is <=
(C tau^(2/3)+6)/(sqrt(2) tau). In particular for R>0 the probability
of sum |u_i|>R tau^(-1/3) is <=(C+6 tau^(-2/3))/(sqrt(2) R).
This controls all eight central neighborhoods, not just a selected
local chart.

## CT3. Compact rotor characterwise spectral blow-up

As tau->infinity, each fixed ordered eigenvalue of tau^(-2/3) H_tau
in each of the eight center characters and simultaneous-conjugation
invariants converges to the corresponding eigenvalue of

    H_* = -sum Delta_(x_i) + sum_(i<j)|x_i cross x_j|^2

on L2(R^9) simultaneous SO(3) invariants. In this normalization H_*
is twice the Lüscher zero-mode operator h in the cited rStation paper.
No conclusion about physical volume scaling or the isotropic transfer
is imported.

Proof: center charts U_i=sign_i exp(tau^(-1/3) x_i) at the eight
central triples. The unitary chart map uses the square root of Haar
density and scaling Jacobian; the local metric tends to Euclidean.
The rescaled forms converge on smooth compactly supported tests:
the kinetic coefficient tau^(-2/3) cancels the derivative scale and
tau^(4/3)|u_i cross u_j|^2 tends to |x_i cross x_j|^2, using
u_i=sign_i sin(tau^(-1/3)|x_i|) x_i/|x_i|.
The conjugation action remains exactly simultaneous SO(3).
For any chosen character, extend a compactly supported invariant
test from one central chart to the seven others with its character
sign, multiplying by 1/sqrt(8). Supports are disjoint for large tau.
The resulting test has exactly the desired character and the same
norm and limiting form. Finite-dimensional min-max gives limsup.

For liminf take the first k orthonormal eigenvectors with bounded
scaled energies by limsup. Use fixed invariant cutoffs at the eight
centers, equal to one in smaller chart neighborhoods and transported
by the center flips. CT2 gives vanishing mass outside those smaller
neighborhoods; on them |u_i| is comparable to angle, so rescaled
chart mass outside radius R is O(1/R), uniformly as tau grows.
The scaled gradient bound in CT2 yields bounded local H1 after the
unitary chart map; cutoff derivatives and density derivatives are
bounded on fixed charts and their scaled cost vanishes. Rellich
compactness on balls and the tail bound give strong L2 subsequences.
Character symmetry relates the eight chart functions exactly, so
one chart multiplied by sqrt(8) retains all inner products. On
each fixed ball smooth metric convergence, weak lower semicontinuity
of kinetic energy and local uniform potential convergence give the
liminf form bound, first for each fixed linear combination of the
k vectors, then let the ball radius grow by positivity. The
limiting k-dimensional orthonormal span is invariant and has
max Rayleigh quotient <=liminf of the kth scaled eigenvalue
(along its realizing subsequence). Min-max proves the assertion.

For completeness H_* has compact resolvent: the transverse Euclidean
two-dimensional oscillator inequality on each ordered pair with
kinetic 1/4 and potential 1/2 gives |x_i|/sqrt(2), whence
H_* >= (-sum Delta)/2 + sqrt(2) sum |x_i|. The confining comparison
has compact form embedding by Rellich and its tail bound.
Positivity improvement of the scalar Schrodinger semigroup gives
a simple positive invariant ground state, hence a positive singlet
gap gamma_* (prior zero-mode literature gives sharper constants).
It follows that the compact rotor gap WITHIN each fixed character
is tau^(2/3)(gamma_*+o(1)). It does not bound differences between
different characters. Those eight leading ground energies coincide.
This is compact homogeneous rotor mathematics, not a Born–Oppenheimer
estimate for nonconstant modes or a Wilson-transfer comparison.

## CT4. Exact original periodic transfer selection and signed mixture

On the actual periodic spatial lattice, flip all links crossing a
fixed transverse cut in direction i by the central -I, simultaneously
on every time slice. Denote the unitary involution T_i on the physical
row space. Each plaquette contains an even number of flipped links,
including temporal plaquettes on the cut. Haar and gauge projection
are preserved; K commutes with all three T_i, and with their joint
character projections P_e=(1/8)sum_g (-1)^(e dot g) T_g.
This holds at every coupling, including the original anisotropic
restoration family. Contractible Wilson-loop marks and their products
commute with the twists, as does the spatial Wilson score. A winding
mark with nontrivial character instead connects differing sectors;
this section only treats neutral marks. The full positive vacuum,
if simple, is center invariant by positivity.

For neutral marks F,G, positive original row K and N period put
Z_e=Tr(P_e K^N), Z=sum Z_e, w_e=Z_e/Z. Omit zero-weight sectors.
Write C_e(t) for their connected normalized trace in sector e, and
m_e(F),m_e(G) for the respective sector means. Block diagonality gives

    C(t)=sum_e w_e C_e(t) + Cov_w(m_e(F),m_e(G)).     (CT3)

The second term is independent of t. EVERY zero-sum signed time
filter (including the original second/fourth differences and Q_j)
annihilates it exactly. For the same Hermitian neutral mark and the
TG143 folded nonnegative contrasts,

    D=sum_e w_e D_e, E=sum_e w_e E_e, Q=sum_e w_e Q_e.

Both arcs and the original partition weights are retained. This
eliminates static flux-mixture covariance without assuming equal
sector means or small nontrivial flux probabilities. It does not
eliminate within-sector dynamic propagation. In particular a
zero-temperature vacuum selection cannot simply be substituted
for the finite-periodic mesh-first witness. The compact rotor
characterwise limit is not a theorem about any of these original
sector restrictions. If a common rate were established within
all contributing sectors it would pass to the sum, but no such
rate is asserted. Do not make this optional symmetry decomposition
a new compulsory proof gate.

## CT5. Remaining actual physical producer

TG182 solves fixed open geometries; CT1–3 now isolate a nonlinear
compact homogeneous mechanism with a genuine transverse kinetic
cost and characterwise gap, and CT4 pays the static winding-mixture
term in the ORIGINAL periodic signed contrast. Still missing:
uniform control of nonconstant-mode coupling, original transfer
metric/normalization and renormalized physical-scale neutral
propagation on the admitted B2/L5 witness. Neither a positive
rotor gap nor a bare quartic Hessian supplies that control; the
rStation small-volume bridge is explicitly conditional. No new
terminal, no claim of a proof of B2/L5, no group generalization.
Preserve OG5, both false Clay flags, A0/C1/G1/H/V scopes.
Verification: local single-thread Python/SymPy timeout 90s
[scripts/check_ym_tg183.py](../../scripts/check_ym_tg183.py):
4606 exact rational/symbolic/incidence assertions PASS, executed
blob c10903ff8c13bbba92aac78fb93dd567a34150d4. Checks cover quaternion
identity, projected gradient and completion algebra, literal spacetime
cut incidence, character orthogonality, scaling and exact periodic
mixture on block transfer controls. The compact spectral limit is
analytical, not independently checked by the script. Figure generated
and inspected locally. Lean scalar source written; no kernel replay,
CI, independent acceptance or master mutation.
