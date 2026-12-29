# TG106 — simultaneous stationary plaquette divergence loss

13 December 2026. DASHI, ChatGPT-assisted, #1589 at 24b4c6a86, integrated after [TG105](YMClayP408SeparatorTransport20261213.md) at 43dda9c96. This estimates the signed row response directly on a subspace and leaves ST2 on growing walls open. Reuse [TB4 normalized row and TG67 BC5](YMClayP408RetainedBridgeAmplification20261210.md), [HR1–2](YMClayP408HyperfabricRepairReturn20261213.md), [CD1](YMClayP408CoupledDetailClock20261213.md) and [weighted Bochner (8.2)](YMClayLocalRadialContactGeneratedWeld20261205.md). Wilson, *Confinement of quarks*, DOI 10.1103/PhysRevD.10.2445. Classical weighted Hodge background also [Johnsen, arXiv:1703.10011](https://arxiv.org/abs/1703.10011). The stationary row cancellation and physical estimates here are repository deductions. No auxiliary diffusion gap imported.

## PF1. Keep both copies of the Perron derivative

Work on HR2's nonaliased finite periodic spatial box, stationary open time, original normalized positive transfer T on centered physical functions, raw product Haar lift. Write S for the spatial log weight (positive beta times the sum of normalized real traces), k for the temporal product with intervening gauge variables included, psi for the positive Perron function. The row law at x is proportional to

    k(x,y,h) exp(S(y)/2) psi(y) dy dh,

with integral Z(x). Exactly pi proportional to exp(S) Z² by the eigen-equation. For a smooth invariant scalar u put v=grad u, g=−div_pi v, and write F(v) for the pi-average conditional variance of d_x log k[v]. All derivatives use the product bi-invariant metric. Finite-cutoff smoothness follows from compact integration and the positive smooth kernel. g is centered and invariant. For every physical f,

    |<g,Tf>|² = |E Cov_row(d_x log k[v], f(y))|²
               ≤ F(v) <f,(I−T²)f>.                                  (PF1)

Real notation, complexification by polarization of the resulting real operator bounds. Differentiate the normalized row before integrating. Differentiating log Z again gives Hess log Z = E_row Hess log k + Cov_row(d log k). Thus integrated weighted Bochner gives exactly

    ||g||² + 2 F(v) = H(v)
      := E[||Hess u||²_HS + Ric(v,v) − Hess S(v,v)
                                − 2 E_row Hess_x log k(v,v)].          (PF2)

Indeed the curvature term in Bochner is Ric minus Hess log pi. The generally dense covariance cancels with the displayed plus sign. One must keep the temporal gauge variables inside the row for the sparse raw Hessian. In particular PF2 has no dependence on a presumed decay of conditional correlations. For fixed compact G and faithful unitary action, bounded second derivatives and bounded face degree give H ≤ E||Hess u||² + C_G(1+beta) E|v|². This controls a dual pairing, not the unweighted norm of the entire gradient of Tf.

## PF2. A full-space loss from the signed matrix

For a finite family let Gc be the linear combination of g's, M=G*G and H,F the polarized forms. Restrict to independent g's. For ε>0 take W=G(F+εI)^(-1/2). PF1 optimized over coefficients gives T(I+WW*)T ≤ I. Taking the norm of (I+WW*)^(1/2) T and then its adjoint gives T² ≤ (I+WW*)^(-1). Invert by multiplication and let ε decrease to zero. Using PF2,

    I−T² ≥ G(F+M)^(-1)G* = 2 G(H+M)^(-1)G*.                         (PF3)

No commuting of compression with evolution. More explicitly, in the isometry U=G M^(-1/2), set R=M^(-1/2) F M^(-1/2). Applying [CD1's operator function](YMClayP408CoupledDetailClock20261213.md) to PF3, including zero on the orthogonal complement, gives

    I−T^(2b) ≥ U b(bI+R)^(-1) U*.                                    (PF4)

This uses one actual clock for all columns. It also bounds the total squared return Tr(U* T^(2b) U) by Tr R/b. Equality in the one-step algebra is possible for a model T²=R(I+R)^(-1) on the column range. The amplified bound need not be sharp.

## PF3. Pay an extensive family on the actual SU(2) measure

Choose N edge-disjoint spatial plaquettes (a positive density by bounded-degree greedy packing). For each take u_i=Re P_i on unit quaternions and e_i=E_pi(1−u_i²). Then E|grad u_i|²=d_i=4e_i. Each diagonal link Hessian is −u_i times the unit S³ metric and each mixed block has operator norm ≤1 by quaternion multiplication. Thus the squared Hilbert–Schmidt norm is ≤48. Ric=2, the absolute form bound on Hess S is 16 beta by four links per face and four spatial faces per link, and that on Hess log k is beta. Disjoint supports and PF2 imply

    H ≤ diag(48+(2+18 beta)d_i).

Uniformly d_i ≥ 12/(4+6 beta). Indeed expose the full stationary history off one link. HR1 gives a tilted S³ law exp(t z) with axial coordinate z and t≤6 beta. Integration of div(z grad z exp(t z)) gives 3 E z² = E[(1+t z)(1−z²)], hence E(1−z²)≥3/(4+t). The matrix of second moments is axial with each transverse entry ≤1/3. The same deficit lower bound therefore holds along any axis for t≥1; for smaller t use E z²≥1/4 by even Haar tilting with cosh(t z) increasing in |z|, so the axial entry is largest for every t. The plaquette uses a fixed axis under this conditioning. This argument needs no rare-set or continuum moment hypothesis.

Let C be the actual covariance matrix of these u_i and D=diag(d_i). Integration by parts gives G* (u−E u)=D in column notation, hence M positive definite and D M^(-1) D ≤ C by orthogonal projection. Consequently

    Tr R ≤ (sum_i [48+(2+18 beta)d_i] Var_pi(u_i)/d_i² − N)/2
         ≤ N K_beta,
    K_beta = (48 L²+(2+18 beta)L)/2,    L=(4+6 beta)/12.              (PF5)

The second inequality uses only variance ≤1. On the original stationary source this proves mean squared physical return ≤ K_beta/b for the orthonormalized divergence span. For any r>0 at most N K_beta/r eigenvalues of R exceed r. The remaining directions receive full-space loss ≥ b/(b+r) simultaneously. For beta logarithmic and b a tending to a fixed positive duration choose r=sqrt(b K_beta). Both the discarded fraction and the loss shortfall tend to zero uniformly in spatial volume. This bypasses CD5 completion matching for these observables. They are divergences involving the actual Perron factor, not the bare plaquettes, a complete tower or all fixed-smear words.

## PF4. Test the coherent exception directly

For a unit eigenvector z of R with eigenvalue r, c=M^(-1/2)z satisfies

    1+2r = c*Hc ≤ c* diag(48+(2+18 beta)d_i)c.

More usefully M^(-1) ≤ D^(-1) C D^(-1). Thus every r≥εb forces a covariance eigenvalue ≥ (1+2εb)/(2 K_beta) by the operator norm bound on H^(1/2) M^(-1) H^(1/2) (same nonzero spectrum as I+2R). On a translation sublattice packing of identical orientations all three matrices are circulant on the finite translation group, d constant. For each normalized Fourier column k the sharper test is

    1+2 r(k) ≤ [48+(2+18 beta)d] C(k)/d².

Here C(k) is the full signed equal-time structure factor. Trace control cannot replace this estimate at k=0. For example at the abstract matrix level take D=I, C=(I+11*)/2 with 1 the all-ones vector, M=C^(-1), H=2I. All Gram inequalities hold, yet R=C−I/2 has eigenvalue N/2 on the constant mode. Taking the PF3 equality model, its squared return is (N/(N+2))^b, tending to one if b/N tends to zero. This is a test of the inference, not a Wilson counterexample.

## PF5. Return to the bare mark without discarding the projection error

Write X for the column map of centered traces. Compress PF4 to X using G*X=D, without applying functional calculus to a compression. The stationary structure matrix C_t=X* T^t X obeys

    C − C_(2b) ≥ b D (bM+F)^(-1) D ≥ D H^(-1) D.

Indeed M+F/b ≤ H. This pays an absolute decrement at every momentum already at b=1. In a translation channel the upper bound on C_(2b)(k) is exactly

    [C(k) − d²/M(k)] + [d²/M(k)] r(k)/(b+r(k)).

The first bracket equals the squared norm of X_k−G_k d/M(k). Its full spatial dependence can be probed without differentiating psi twice. With Y_k the Fourier sum of the bare −Delta u_i−grad S dot grad u_i and A_k the matching sum of d_x log k[grad u_i] on one lifted row, G_k=Y_k−2 E_row A_k. For two independent conditional rows A_k,A'_k at the SAME x,

    M(k) = E[(Y_k−2 A_k) conjugate(Y_k−2 A'_k)].

They can be taken as the literal past and future by reversibility, with holonomies oriented out of x. Thus the subtracted projection term needs a signed three-slice contact, with no long temporal extrapolation. Next estimate the low-frequency determinant C(k)M(k)−d² by comparing this contact with the equal-time connected sum on the same stationary law. A large C(k) alone need not make R(k) large. The orthogonal complement still needs a bound even if every divergence direction is paid. No identification of stationary vacuum loss with the periodic BC5 relative-energy ratio, no change of ordered limits or new required gate. B2/L5 and the other ledger obligations remain open at their previous scopes.

## Checks

[Local checker](../../scripts/check_ym_perron_flux.py) tests the clock polynomial, tilted S³ second moments and PF2, projection and evolved return on a coupled two-circle transfer at two quadrature resolutions. The plot stress-tests rank-one concentration. Numerical controls are not 4D equilibrium integration. Analytical derivation only, no kernel or independent acceptance.

## TG108 — which bare plaquettes lose a uniform fraction?

13 December 2026. Johl Brown / DASHI, ChatGPT-assisted synthesis on d0e66dd7e.
[Calculation diagram](diagrams/YMSpatialContact.puml).
Use the original Wilson measure of PF1. The other inputs are
[stationary moments §9, (9.2)](YMClayTerminalAllGroupUniformMarkedUV20261204.md),
[opposite-edge Ward frame P.205–207](YMClayTerminalSignedPlaquetteSusceptibility20261207.md)
and [positive transfer §2](YMClayTerminalSlabSameHCurvature20261204.md).
M. Lüscher, *Construction of a selfadjoint, strictly positive transfer matrix
for Euclidean lattice gauge theories*, DOI 10.1007/BF01614090.
The spatial variation argument and estimates below are DASHI deductions.
The retained packet in #1597 (0f7ddaa9f, DASHI/Reasoning/ZetaRetainedPacketExact.agda)
motivates the mixed test only. There is no finite phase model of the Wilson law assumed.

### Joint contact on the original three slices

Fix the middle slice. Write L± = Y − 2 A± = G + η± in PF5, centering each
row noise conditionally. The two outward rows, including their gauge lifts,
are independent given that slice. Thus L− L+* has four pieces

    GG* + η− G* + G η+* + η− η+*.

Only the first survives conditional expectation. Reusing one row instead
adds 4F after averaging. A mixed product can have positive variance even
though its conditional mean vanishes. In particular the two rows do not
supply a missing mean term to PF5. Spatial correlations inside G survive.

For a centered Fourier mark X take d = ⟨X,G⟩, linear in G. For any orthogonal
resolution R_i of the middle slice (including all successive conditional
differences AND the last retained projection), put C_i = ‖R_i X‖²,
M_i = ‖R_i G‖² and d_i = ⟨R_i X,R_i G⟩. Then for C > 0

    CM − |d|² = C Σ_i ‖R_i(G − X d/C)‖²
              = C Σ_i (M_i − |d_i|²/C_i)
                + Σ_{i<j} C_i C_j |d_i/C_i − d_j/C_j|².

Set zero-mass slopes to zero and keep their M_i. Expand the first line by
orthogonality and the second by weighted variance. Even perfectly aligned
individual pieces can disagree on their slopes. This is where collective
loss of overlap can occur. The same identity holds for the clock cost by
augmenting G with the centered row score divided by √b and X with zero.

For additional actual PF1 fields block the cost M+F/b as [A,H; H*,B]
and the mark pairing as [D;E]. Eliminate the first coefficient by square
completion. The gain over D* A⁺ D is exactly

    (E−H* A⁺D)* (B−H* A⁺H)⁺ (E−H* A⁺D).

Here ⁺ is the inverse on the range. Every null combination has zero
divergence and hence zero pairing, including after elimination. This proves
the range conditions even with duplicates. Adding separate loss bounds
would count shared directions twice. No extra Wilson field is presumed.

### Spatial variation bound, including overlapping marks

Work first on an even periodic rectangle admitted by (9.1), sides at
least four. Use **all** spatial plaquettes of each of the three orientations.
Write X = β(s−E s) for one orientation, with s the normalized deficit.
Take unitary Fourier sums on the spatial grid, or on its stride-two
sublattice for PF5. The variance at a site is at most

    U = 2 exp(J₀/24)/θ²,   θ = 1/192

after taking infinite temporal length at fixed spatial cutoff by (9.2).
We prove the following bound on each diagonal structure factor, with n_i
grid sites and grid angle k_i = 2π l_i/n_i in each direction.

    C_X(k) ≤ U Π_i h_i(k_i),
    h_i(0) = n_i,      h_i(k_i) = 1/|sin(k_i/2)| otherwise.        (SV1)

To see this, transform any subset of transverse directions first, holding
the remaining coordinates fixed. Call the resulting complex mark W.
In the next axis its support has width w = 0 for a slice or 1 for a
crossing face. Let K be the positive transfer along **that spatial axis**
on the finite rectangle. For width zero B is multiplication by W.
For width one B is the one-step kernel with W inserted before integrating
the crossing links. Each real face insertion is symmetric under reflection
exchanging its bounding slices, by inversion of the crossing links and
the real trace. The transverse coefficients are unchanged by this reflection.
Thus B is complex symmetric in a real eigenbasis of K. The conjugated
insertion is B*. Centering subtracts a multiple of K for width one.

For stride l = 1 or 2, period n and m = 1,…,n−1 the covariance is

    c_m = Tr(B K^(lm−w) B* K^(l(n−m)−w)) / Tr(K^(ln)).

Adjacent slabs use K⁰ = I. Contact c₀ = E|W|² uses the actual squared
mark, never the separated formula. In a real eigenbasis every summand
has weight |B_ij|² times two nonnegative eigenvalue powers. They are
symmetric after interchanging i,j and convex in the integer m by the
arithmetic-geometric mean inequality. Zero eigenvalues follow by continuity
termwise. Bounded slice marks and square-integrable slab kernels suffice
for these finite traces. Consequently c_m is real, nonnegative and
decreases to the midpoint before increasing again. Cauchy gives c₁ ≤ c₀.
The cyclic total variation is at most 2c₀. Multiplying the discrete Fourier
sum by 1−exp(ik) takes its first difference, giving h(k)c₀. At zero use
the direct sum bound. The sum is precisely the variance of the next
unitarily normalized Fourier mark. Repeat in the remaining axes, then
take the stationary limit. No independence between spatial axes is used.

### Consequences for the actual source

For the SU(2) stride-two single-orientation packing put
K(k) = C(k)(M(k)+F(k)/b)/d² in PF5's **unscaled** convention. For β ≥ 2,
βd ≥ 12β/(4+6β) ≥ 3/2. Hence PF2–3 give

    1 ≤ K(k) ≤ [48/(βd)² + (18+2/β)/(βd)] C_X(k) ≤ 34 C_X(k).
    mean_k K(k) ≤ 34 U,       fraction{K(k)>R} ≤ 34 U/R.          (SV2)

This pays the requested bound on every region |sin(k_i/2)| ≥ ε > 0
with constant 34 U/ε³, for every integer b ≥ 1. The mean follows by
Parseval, without summing the singular envelope. Likewise PF4 improves
to mean r ≤ 17 U and mean squared divergence return ≤ 17 U/b.
These are cutoff and volume independent on the stated calendar.

There is a stronger existing lower frame than the disjoint PF5 test.
For any admitted fixed compact connected simple G and faithful representation
use P.207 directly on the full stride-one grid. Its coefficient norm
bound and 1−x^(2b) ≥ (1−x²)/(1+x²) for 0 ≤ x ≤ 1 yield, for β sufficiently
large and the same three-orientation matrix of normalized marks,

    C_X(k) − C_X,2b(k) ≥ c_G I,
    C_X(k) ≤ Tr(C_X(k)) I ≤ 3 U Π_i h_i(k_i) I.
    C_X(k) − C_X,2b(k) ≥ [c_G/(3 U Π_i h_i(k_i))] C_X(k).          (SV3)

This includes all cross-orientation correlations by positivity and
translation invariance. Spatially invariant combinations under axis
cycling are allowed when their momentum support stays in the stated
region. For the full grid the fraction of momenta with any relative
loss below δ is at most 3 U δ/c_G by the mean trace. In particular a
bad subspace of vanishing density can still contain the entire physical
window. For fixed physical momentum k = a p, the product estimate can
cost order a⁻³ at fixed physical volume. At zero it costs the grid size.
Neither iterating a compressed loss nor excluding these modes is valid.
The fixed-smear P.408 endpoint and periodic BC5 remain open.

### Single-link SU(2) check independent of P.207

In PF3 put q = E(1−z²)/3 and J = 3z−t(1−z²). Integrating the axial
density gives E[J h] = E[(1−z²) h′] for smooth h. Taking h = 1,z,J
and using E z² = 1−3q gives E J = 0, E zJ = 3q and E J² = 6−15q.
Thus Var z ≥ 3q²/(2−5q). For a plaquette axis with axial cosine c,

    Var(u | exterior) ≥ [1−c² + 3c²/(3+2t)]/(4+t).

Use transverse variance q, vanishing mixed terms and q ≥ 1/(4+t).
The axial lower constant is sharp at large t. Indeed r=t(1−z) has
density proportional to exp(−r)√(r(2t−r)) on (0,2t) for t>0.
Integrating the derivative of r times the density against 1 and r
gives Var r = E r − Cov(r,r/[2(2t−r)]) ≤ E r ≤ 3/2 by monotonicity.
The lower bound times t² tends to 3/2. For the stride-two packing choose
the same oriented base link in each plaquette. No face contains two chosen
links, so conditioning on the entire remaining history gives independent
variances. Conditioning only on the slice b steps away increases expected
variance. Thus even without PF2 the unscaled loss matrix dominates
3 I/[(4+6β)(3+12β)] for b ≥ 1.

### Verification scope

[Joint rows](../../scripts/check_ym_joint_contact.py),
[score enrichment](../../scripts/check_ym_flux_enrichment.py),
[spatial transfer](../../scripts/check_ym_spatial_variation.py) and
[single-link integration](../../scripts/check_ym_wilson_contact.py)
test the identities, adjacent slabs, complex orientations, duplicate
scores and a slow zero mode. The finite laws do not simulate the full
four-dimensional stationary measure. [Agda](../../DASHI/Reasoning/YMThreeSliceContact.agda)
covers finite signed conditional sums and [Lean](../../Artifacts/ym-terminal-frontier/ScalarScoreTimeBudget.lean)
covers scalar square completion and bounds. Both are source only.
See also [the exceptional row calculation](YMClayP408CoherentCurvature20261213.md#tg108--exceptional-rows).

### TG109 — spatial spectral monotonicity and soft infrared concentration

[Analytical owner](YMClayP408InfraredConcentration20261213.md). IC1–5 strengthen TG108 spatial transfer to separate scalar momentum monotonicity for actual bare and temporally averaged plaquettes; combine original §11 local covariance matching and Fejer subbox count for actual soft energy mass. Relative physical return vanishes uniformly on the growing paid region prod_i max(min(|k_i|,1),1/n_i)>=R^(-2+eta), eta>0, with all three orientations by PSD trace. The fixed-physical/zero momentum central bound can still cost N/R², and complete calibrated word-space B2/L5 is OPEN. No new mandatory criterion or stationary/periodic order identification. TG108 wall and exceptional-row payments retained. 97,104 exact plus 51,072 numerical controls PASS; Lean scalar source only; both Clay flags false.
