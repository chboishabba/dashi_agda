# P.38 — original conditional probe lower form, regular upper-anchor excess and endpoint separator ascent

7 December 2026. Johl Brown / DASHI; separate JMD/meta-introspector and reviewed donor provenance retained. Entry #1557 75349146610048e6c8aed0d51a51090efc373599; #1536 4a6e4cca, #1444 9e51dfa5, #1559 463365c7, #1567 02411d66, #1579 9bc73b53, #1582 6178a7ae metadata checked. Reopened actual P.32, P.33, P.35, P.37, P.24–25; P.28,34–37 user-supplied receipts reconciled. The P.148–151 source remains controlling, not replaced. Original Wilson/Bałaban and classical compact Haar integration by parts, Cauchy-Schwarz, discrete covariant Poincare and Chebyshev localization prior art (Demko, Moss & Smith, Math. Comp. 43 (1984), 491–499, doi:10.1090/S0025-5718-1984-0758197-9, source rechecked). The specific unique original-link probe, local true-form lower comparison, normalized regular-anchor estimate and endpoint-readout ascent below are DASHI source-specific extensions. No imported gap, no new physical theory.

## P.152 — exact regular-face probes of the true score, not the upper metric

Use literal P.140 endpoint separator and P.148 active outgoing normal links on lower faces. Within a cell let i be the lower normal axis and y the open head of an active link. Call a face site regular if every transverse coordinate of y is strictly beyond the first open site measured from its lower plane. A regular same-face edge p has its two open vertices regular; a regular upper anchor p has one regular open vertex and the other crossing is an incoming positive link. This deliberately excludes the lower-fold seam and thin cells without such sites.

For every regular same-face plaquette choose its opposite open-to-open tangential link V; for a regular upper anchor choose the incoming crossing link. Each selected probe is an original eliminated variable different from all active outgoing variables. It occurs in precisely ONE plaquette meeting the active outgoing set: for the open-to-open probe the only possible transverse lower-plane step is -e_i, since all other open coordinates are beyond their first open site; for the incoming crossing probe its open endpoint has only the lower plane i within one step. Other cells cannot share a plaquette containing this open endpoint. Thus probes are injectively assigned and varying a probe affects exactly one summand of any complete active score F_v. This is a statement about all active plaquettes, not just selected ones. No even-period assumption needed: color probes by original link conflict (two distinct links on a common plaquette). Degree <=18, so 19 colors suffice. Within one color no original action row meets two probes.

At fixed retained q and any deterministic active vector v (may be chosen depending on q), P.148's loop P=U_a V U_b^-1 Q^-1 has first active normalized score

    F_v = -sqrt(beta) sum_p Re tr_rho((D_p v) P_p).

For a regular anchor put V=identity and set w=0 in D_p v=v-w. The eliminated score has conditional mean zero by original Haar IBP. Fix a selected probe with d=D_p v in the retained root frame. Vary the open-to-open V by its original left derivative in direction Ad_(U_a^-1)d (with orientation changed if necessary); for the incoming crossing U_b use its original right derivative in direction -Ad_(U_a^-1)d. These choices act on the oriented loop by delta P=g d P, g=beta^-1/2. They depend on q, v and other links, NOT on the probe itself. If opposite internal link orientation is reversed use its right derivative with the opposite sign, again independent of that link. All alignment variables belong to the same plaquette but are not probes of the same color. Thus for a color, conditional on its entire complement, the probe directions are frozen and the original one-link conditional laws factor. This uses adaptive probes as auxiliary IBP tests, not a change of the active score carrier.

Let S_e be the original action score in that frozen normalized probe direction. Conditional mean is zero and by the original one-link Hessian cap E[S_e²|complement]<=C_G ||d||² (P.119/127, left or right Haar derivative). For a color T, S_T=sum S_e has conditional mean zero and variance <=C_G sum_(p in T)||D_p v||². The exact derivative identity, including all original rows, gives

    E[F_v S_T|q] = sum_(p in T) E[-Re tr_rho((D_p v)^2 P_p)|q].

Indeed the derivative of F_v under the probe changes neither q nor d, and its unique active plaquette is p; all other active summands vanish under the derivative. On a selected set of regular plaquettes with h_p(q)=E[||rho(P_p)-I||_rho|q]<=delta_0 for a fixed sufficiently small group-dependent delta_0, each summand is >=(1-C_G delta_0)||D_p v||²>=||D_p v||²/2. Conditional CS, the color variance cap, and summing at most 19 inequalities prove

    sum_(p in T_good) ||D_p v||² <= C_G v* A(q) v.       (P.152)

Here T_good is ANY collection of regular good probes, including both internal differences and upper anchor energies. For complex v use real and imaginary parts. All constants independent of size, beta, q on its good selected rows and any other rough rows. This is a lower comparison on the TRUE covariance, not the P.121 upper metric nor a lower bound on its smallest positive eigenvalue. In particular the commutator curvature terms elsewhere cannot destroy these local energies. It does not compare lower-fold seam energies or control absolute vectors on unanchored transverse interiors. The original worst-boundary P.134 obstruction remains.

## P.153 — local relative Poincare on a regular anchored collar

Take a deterministic rectangular patch of a single lower face, away from other lower faces. Include the upper transverse anchor in one chosen axis j, and every line of regular same-face edges connecting the patch sites to that anchor. Suppose all these line lengths are <=C R and all probed line and anchor rows good. Along each line the actual q transport is orthogonal: express v_x in terms of the transported differences and the last anchor value, apply vector CS, and sum each line (each edge counted at most length of line). Sum over disjoint parallel lines, then use P.152. For any subset Q of the patch,

    ||1_Q v|| <= C_G R sqrt(v* A v).                      (P.153)

The collar is not an imposed boundary condition on v: the terminal norm is the actual upper-anchor energy controlled by an original incoming probe. It works irrespective of values on the rest of the cell or of tiny eigenvalues of A. No pointwise uniform inverse over the complete cell is asserted. Without an anchor or another actual control of the constant component the argument does not bound ||1_Q v||.

## P.154 — actual annealed normalized ultra-soft bound for regular upper anchors

Let k be a deterministic retained source of bounded original support (e.g. a unit direction at one tail) and consider one affected cell, with actual b=B k restricted to that cell and b0=B0 k. More generally b=C W z is the P.149 incoming right-score cross covariance for a bounded local deterministic z, b0 its flat-plaquette mixed derivative using the same q transports. In this second case the mixed original plaquette derivative has exactly the P.148 two-endpoint trace form with the incoming direction now allowed; b0 is the anchor pairing of the active and incoming directions, supported at the actual anchors. P.127 conditional IBP for distinct variables gives the mixed Hessian; the same Frobenius estimate as P.148 proves ||b-b0||<=C_G delta on good local rows. Both b0 and b have deterministic bounded incident stencils and norm bounded by C_G times the original source norm, irrespective of q. No derivative of a field-dependent gauge chart is taken.

Use the P.150 local reference spectral bound for L=D*D on the FULL folded cell (including seam energies). For a local unit b0, positivity and block CS imply mu_b0([0,u])<=C_G u^(3/2) for 0<u<=1, uniformly in q, with actual L upper bound M. Integrating against (lambda+eta)^-2 on [0,eta] and successive doubling intervals up to M gives

    ||(L+eta I)^-1 b0|| <= C_G eta^-1/4,    0<eta<=1.

Reuse P.32 Chebyshev residual on [eta,M+eta] to form u=p_m(L+eta I)b0, a polynomial of degree m-1; choose m=ceil(C_G eta^-1/2 log(1/eta)) with large constant, so uniform inverse approximation error <=eta^2. Explicitly r_m(x)=T_m((M+2eta-2x)/M)/T_m((M+2eta)/M), p_m(x)=(1-r_m(x))/x, and ||r_m||_[eta,M+eta]<=2 exp(-c_G m sqrt eta). Hence, uniformly in q,

    ||u|| <= C_G eta^-1/4,
    ||b0-Lu|| <= C_G eta^(3/4).

The vector u and residual b-Au have deterministic original folded support within m+O(1) of the local source; matrix values may depend on all retained q. This does not assert locality of the coefficients in q.

Admit the regular anchored source geometry: the entire deterministic source stencil and its m+O(1) neighbourhood, plus straight face lines to an upper transverse anchor, fit in a single regular lower-face collar with line lengths <=C R, R=m+O(1) (enlarge by a fixed factor). Sufficient conditions are distance to that upper boundary <=O(R), and distance to every lower seam greater than a fixed multiple of R covering the neighbourhood and paths. Thin or corner cells that fail this test remain open. If a source affects multiple cells apply the result cellwise; an entire source is paid only when every nonzero component is admitted. Empty components cost zero. On the good event all incident plaquette mean chords in the collar and support stencil are <=delta<=delta_0. P.148 then gives

    ||b-Au|| <= C_G(eta^(3/4)+delta eta^-1/4).

Apply P.153 to v paired with b-Au. Duality on ran A (or test v=A^dagger P_soft(b-Au)) shows ||A^(dagger/2) P_soft(b-Au)|| <= C_G R ||b-Au||. Pairing with kernel vectors vanishes by P.153, as also follows from score covariance for b and Au. The remaining term is bounded exactly by spectral calculus: ||A^(dagger/2) P_soft A u|| <= sqrt(kappa)||u||. Therefore for the ACTUAL normalized low feedback,

    sqrt(b* A^dagger 1_(0,kappa](A) b)
        <= C_G [sqrt(kappa) eta^-1/4
                    + R(eta^(3/4)+delta eta^-1/4)].       (P.154)

This estimate is pointwise on the admitted good collar, with NO lower bound on the positive eigenvalues of A, no comparison of the complete unregularized inverses, and no supposition that b-Au is orthogonal to all transverse modes by its small unweighted norm. The actual probe lower comparison is what supplies the missing relative denominator.

Exceptional collars: at most C(R+1)^4 original plaquettes are tested, so probability of failure <=C(R+1)^4 exp(J_m-theta beta delta²/2) by the original all-set single-plaquette Jensen bound. On a bad collar use the pointwise conditional score projection bound b* A^dagger P_soft b<=Var(F_source|q)<=C_G beta for a bounded-stencil unit source, by the bounded original trace first derivatives. Do NOT use the annealed 24 bound as a pointwise conditional bound. Hence the bad contribution is <=C_G beta(R+1)^4 exp(J_m-theta beta delta²/2).

Take kappa=delta=beta^-1/4 and eta=beta^-1/8, R=O(beta^(1/16) log beta). The three good terms are O(beta^-3/32), O(beta^-1/32 log beta), O(beta^-5/32 log beta). The exceptional term tends to zero faster than any inverse power of beta. In particular

    E[b* A^dagger 1_(0,beta^-1/4](A) b]
           <= C_G beta^-1/16 (1+log beta)^2 + o(beta^-K)   (P.155)

for any fixed K>0 in the exceptional remainder on the admitted sparse-moment calendar. Constants for the good rate independent of cell depth and volume. Independent retained-tail gauge averaging (P.136) upgrades bounded local unit source estimates to the deterministic collective source operator on the geometric subcollection of fully admitted tail blocks, since the geometric admission is gauge invariant. Incoming right source z transforms at its retained head and the identical adjoint-averaging argument applies to head blocks. Finite affected cell count and bounded block dimension preserve constants. On anchor-longitudinal sources G_q z use P.149 and triangle with sqrt(kappa)||Vz||, giving normalized suppression in gauge-parameter norm on the regular admitted anchors. It does not infer uniform control in retained-source norm for arbitrary q-dependent z or general physical low-band vectors. It pays a regular, growing collar portion of the anchor excess and any B source satisfying the same geometry. It does NOT pay folded lower seams, anchor intersections with those seams, or deep unanchored transverse interiors. In particular the physical cell may be much larger than R.

## P.155a — exact first-score divergence and remaining transverse commutator

The first score identity in P.152 in fact holds on ALL P.148 plaquettes, including seams, with the original fixed q transport and w=0 at anchors. For any q-only active vectors v,u, conditional Ward differentiates the score F_v in direction u without differentiating Dv. Thus

    v* A u = sum_p E[-Re tr_rho((D_p v) (u_a P_p-P_p u_b^q))|q].

This exposes exact left factorization through Dv even though a direct symmetric expansion has a commutator curvature term. For a retained derivative k, differentiating the same first score also differentiates w=Ad_Q v_b: D_k w/g=[j,w]. The exact mixed Ward identity is P.148, with a term proportional to Re tr(P[j,w]); no legitimate omission of that term. On a fixed regular unanchored patch P.152 controls the actual Dv energies, but the latter commutator may depend on a local parallel component rather than Dv. The remaining local producer is an actual covariant current cancellation or comparison in the true energy dual for this component, and seam probes cannot be assumed independent/unique. The finite-resolution comparison P.150 or unweighted P.148 error alone does not pay either. This identifies the source defect without asserting it is small in the required norm.

## P.156 — pay the alternate endpoint-readout nested auxiliary refresh geometry

P.140's endpoint readout is NOT the P.25 raw-base readout. Complete its own exact BP geometry as follows. In the P.25 nested midpoint plane grids, retain a link iff both endpoints lie on the union of planes. These readouts are nested and the finest grid retains every original link. Every eliminated link is assigned to the unique open cell containing its open endpoint(s); both endpoints lie in the cell closure. Every original plaquette touching eliminated links belongs to one such closed cell. At each fine grid the actual direct marginal factors are original retained-only rows and one normalized-Haar integrated cell factor for each open fine cell with support in its closed cell. This follows by exact original conditional product; positivity and Fubini make it independent of the elimination order.

For consecutive grids each closed fine cell lies in a closed coarse cell and cannot meet two distinct coarse open cells. Newly eliminated links have an open coarse endpoint; assign to that coarse cell. Every actual fine factor touching such a link lies in that coarse closure (a fine closed cell containing an open coarse endpoint is uniquely on that side); original retained plaquette rows obey the same property. Therefore no factor meets two different newly eliminated components. Each component and all retained neighbours have link bases in its closed coarse cell. If maximal coarse plane gap is d_j, choose conservative h_j=d_j+1 to count inclusive endpoint bases. The exact closure-compatible subrefresh, orthogonal product ANOVA and original-base cube incidence proof P.78–82 now applies verbatim to these actual generated factors, with this new h_j. This is not an inherited physical low-band visibility constant.

Choose coarse maximum gap d<=n_0/16, at least 2, nested dyadic midpoint depth K=ceil(log2 d) on all axes, arbitrary non-dyadic seams. Sum h_j<=3d+K<=4d, hence n_J=n_0-2 sum h_j>=n_0/2. Each step satisfies 2h_j<n_j for sufficiently large n_0 (or simply check the explicit widths at finite n_0). Thus on the actual original periodic source,

    E_n0(f) >= (1/16)[sum_j ||f_j-f_(j+1)||² + E_nJ^endpoint(f_J)].

An actual strict endpoint-retained BP w_*>0 would give original BP>=min(1,w_*)/16. The P.26 stratum incidence works on the same base tags restricted to retained endpoint links; actual factor closures stay within the same cells. This pays the exact nested-refresh and incidence geometry specifically for the alternate P.35 readout. It does not establish the interacting retained BP, stationary P.15 visibility, or identification of a score span with the physical Hilbert space.

## P0 and verification

Reconcile A/C reviewed same actor at assessed scope; native/OPE replay separately. B: original regular anchor normalized feedback and endpoint nested auxiliary geometry now source-written. Remaining normalized excess at lower seams and deep transverse/anchor-parallel sectors, surviving generated connected forcing (fixed-depth owners not uniform physical depth), actual retained physical variance/margin, selected-order marked decay/thermal occupation or alternative direct P.45, and independent acceptance remain open. Neither P.155 nor P.156 is a physical mass gap. Prior P.151 excess enters the Schur residual negatively; cannot infer strict IR margin even if the entire excess vanished. Focus next on actual transverse commutator in (P.155a) and original generated connected producer; do not make every sufficient route mandatory.

Local executed OPENBLAS_NUM_THREADS=1 timeout 90s python scripts/check_ym_regular_anchor_probe.py: 112006 exact finite assertions PASS, Git blob 6f48782e420be95f577f56ca69d2bbe79ca5c0d3. Counts: 7560 regular anchor incidence, 8640 regular difference incidence, 49926 nested, 738 erosion, 3276 anchored orthogonal sign Poincare, 2500 finite probe CS, 39366 soft split. These are finite geometry and rational Hilbert controls, not continuous Wilson integration, proof of the analytic estimates by simulation, independent mathematical review or Agda/Lean kernel execution. No Agda/Lean binaries present locally. Scalar body added to existing Schur owner only. No CI, merge or master mutation. Both Clay flags false.
