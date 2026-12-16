# TG113 — generated intercolumn Hessian: annealed weighted locality

14 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry #1589 dd4a21e66529abb9b55b4418b383cc405e367090. Continue B2/L5 only. Reuse the literal forest-anchored coupled-column switch (transverse.1–3), nonincident family theorem, generated action column.action.1–3, and complete isotropic obstruction in [P.408](YMClayTerminalFixedSmearUrsellCylinder20261208.md); [TG112](YMClayP408AllTimeColumnSoft20261213.md), [P.277](YMClayTerminalPhysicalSeparatorResidual20261208.md), [original all-set moment §9](YMClayTerminalAllGroupUniformMarkedUV20261204.md), and BC5 in YMClayP408RetainedBridgeAmplification20261210.md. Wilson DOI 10.1103/PhysRevD.10.2445; Lüscher DOI 10.1007/BF01614090; classical conditional log-partition differentiation, replica covariance, Hölder, Schur row bound and normalized Haar integration by parts. Preserve separate JMD/meta-introspector/donor/reviewer provenance. The new deduction is an annealed mixed derivative bound on the actual generated intercolumn action, not a new Fourier or conditional mixing theorem, and not the full physical covariance.

## GH1. Weighted switch on the original pair law

Work on the original admitted nonaliased finite periodic Wilson law with normalized action X_p=beta s_p. Select a nonincident family of deterministic coupled column blocks B, all in a fixed spatial link direction, with the actual omitted-root forest as in transverse.1–3. Each block has W selected columns and weighted congestion b, both bounded uniformly. The conditional complement Q includes all original unselected links; keep the actual normalized exterior marginal nu. Given Q the block histories are independent, with all interactions inside each block retained. For one block draw two independent histories conditional on Q (other blocks can be included as independent conditional spectators). Their original unconditional full marginals are the Wilson law.

Let F,G be real local block functions with separated temporal support intervals, allowing their actual retained arguments. Take K nested switches of the whole chosen block, as in transverse.2, including both blank arcs. The two differences Delta F, Delta G have invariant absolute product, and each switch reverses their product. For any Q-measurable test W0 (not the number W of selected columns), the weight |W0| and phase sign Cov_B(F,G|Q) are invariant. Write P=prod_j |tanh(D_j/2)| for the invariant orbit factor on original pair law. The actual signed orbit integration, with the complete original normalization, gives

    E_nu |W0| |Cov_B(F,G|Q)|
        <= (1/2) E_pair |W0| |Delta F Delta G| P.                 (GH1)

This is the weighted version of the original switch; the phase is chosen only after fixing Q. No moments of a switched hybrid are substituted for original-law moments. For complex marks insert the Hermitian difference product and a unit phase; subsequent bounds identical. By transverse.1–2, t0=theta/(8b), R=(4 J W+1)/t0 under the original uniform action moment with constants J,theta, one has

    E_pair P <= exp(-K exp(-R))+exp(-K)=Psi(K),  0<=P<=1.

For fixed 1<=p<infty and conjugate exponent p', Hölder exponents p',2p,2p in GH1 give

    E_nu |W0| |Cov_B(F,G|Q)|
       <= 2 ||W0||_(p') ||F||_(4p) ||G||_(4p) Psi(K)^(1/(2p)).

Indeed ||Delta F Delta G||_(2p)<=4||F||_(4p)||G||_(4p) by the two ORIGINAL marginals, and ||P||_(2p)<=Psi^(1/(2p)). For p=1 use the L-infinity weight norm. Duality therefore proves

    ||Cov_B(F,G|Q)||_Lp(nu)
       <= 2 ||F||_(4p)||G||_(4p) Psi(K)^(1/(2p)).                (GH2)

The mark functions need not be uniformly bounded in cutoff; finite-cutoff bounded marks with uniform stated moments suffice. The constants in this bound do not require the TG112 worst-exterior small slope for beta/log(1/a). They depend on fixed W,b, the original uniform moment admission and p. For growing W,b the explicit R must be retained. For disjoint bounded temporal stencils K>=d_t-C with d_t shortest cyclic base-time separation and fixed padding C, when positive. For small d_t use ordinary conditional Cauchy and Hölder. This supplies exponential temporal locality on each selected coupled block, not a worst-Q contraction.

## GH2. Original normalized exterior derivatives

For each retained original link e and a fixed unit Lie basis direction let D_e=beta^(-1/2) times the corresponding left-invariant derivative. Multi-indices e include the Lie direction. At fixed beta and finite cutoff all derivatives can be taken under compact integrals; use ordered derivatives, or the symmetrized Hessian if the directions refer to the same link. Write S=S_ext+sum_B S_B, where every original row incident to selected links appears in exactly one block, with all other rows in S_ext. The actual generated action, up to a constant, is

    S_eff(Q)=S_ext(Q)-sum_B log int exp(-S_B) dH_B.

Use the exact induced conditional law, no new kernel and no frozen generated coefficients. For the block score A_(B,e)=D_e S_B, zero if no incident row, one obtains

    D_e S_eff=E[D_e S|Q],
    D_e D_f S_eff=E[D_e D_f S|Q]
                    -sum_B Cov_B(A_(B,e), A_(B,f)).              (GH3)

The mixed covariance has its negative sign, each original row appears once, and the unmarked exterior marginal uses all generated partitions.

The normalized single-row score of X_p=beta(1-Re tr(rho(U_p))/dim rho) is bounded in absolute value by C_G sqrt(X_p): after cyclic permutation of the derivative insertion use a skew-Hermitian representation generator Y, Re tr Y=0, and the normalized chord identity X_p=beta||rho(U_p)-I||_rho²/2. Inverse-oriented link derivatives give the same bound by unitary conjugation and sign. At most a fixed number of incident rows enter A_(B,e). The inherited original exponential moment bounds every fixed L^r norm of these scores uniformly. The twice-normalized original row derivative has deterministic bound C_G, since beta cancels the two beta^(-1/2) factors; it vanishes unless e,f touch the same original plaquette. All scores A_(B,e) have fixed temporal stencil radius at most a fixed integer, even though Z_B is the full time-period partition. Apply GH2 to separated scores. For overlapping stencils ordinary conditional Cauchy and the same original moments suffice. It follows for every fixed p as above that

    ||Cov_B(A_(B,e),A_(B,f))||_Lp(nu)
         <= C_(G,p,W,b) exp(-c_(G,p,W,b) d_t(e,f)).             (GH4)

This concerns the induced interaction entries themselves, not only localization of the value of the action or of a mark. On the original stationary cylinder the same statement follows at fixed spatial cutoff if the inherited uniform moment and periodic-to-stationary convergence apply: condition on the finite exterior windows first, use bounded conditional functions and their martingale limit, or keep GH1 on finite original periods for P.408. No exchange of selected continuum period order is needed for the periodic statement.

## GH3. Volume-free weighted interaction operator

Assume a uniform bound W_* and b_* on the chosen deterministic blocks. At any given time a block touches at most C_G W_* retained link/derivative labels, including adjacent temporal links. A retained link touches at most six original plaquettes and hence at most six blocks. A mixed generated Hessian entry is exactly zero unless the two retained derivatives share a block or original row. At any fixed target time the number of possible f for a fixed e is therefore bounded by a constant depending on W_* and G, not spatial volume. The same column bound holds with e,f interchanged. For H_ef=D_e D_f S_eff, GH3–4 then imply, for some sigma>0,

    sup_e sum_f exp(sigma d_t(e,f)) ||H_ef||_Lp <= C,
    sup_f sum_e exp(sigma d_t(e,f)) ||H_ef||_Lp <= C.           (GH5)

Take sigma strictly below the GH4 exponential rate and sum the two cyclic time arcs, counting time zero once. All constants independent of original spacetime volume and cutoff on the stated moment admission. There is no claim of a bound on the expectation of a random operator norm, which would require controlling a supremum over e at once. Instead the actual entrywise Lp Schur estimate plus Minkowski gives for any deterministic signed or complex coefficient arrays u,v,

    ||sum_(e,f) u_e H_ef v_f||_Lp <= C ||u||_2 ||v||_2.

If their time supports are separated on both arcs by d, or the sum is restricted to pairs d_t>=d, the same argument gives

    ||sum_(e,f:d_t>=d) u_e H_ef v_f||_Lp
        <= C exp(-sigma d)||u||_2||v||_2.                       (GH6)

Consequently on a fixed positive physical blank separation tau, the direct generated Hessian interaction tail is O(exp(-sigma tau/a)), even multiplied by any retained Q-measurable weight of polynomially capped L^(p') norm (and deterministic coefficient arrays of polynomially capped norms). These are actual finite-period bounds; no derivative of an approximate action, no absolute error summed over the spatial volume, no uniform tilted-law claim. If a moving normalized witness needs a weight not controlled relative to its actual reflected denominator, GH6 alone does not bound its relative BC5 error. Likewise higher mixed derivatives or repeated generated eliminations do not follow simply by taking products of GH5.

For completeness the same-source signed annealed Hessian has the exact identity, by retained Haar integration by parts,

    E H_ef = E[(D_e S_eff)(D_f S_eff)]
           = E[D_e D_f S] - sum_B E Cov_B(A_(B,e),A_(B,f)).

The first term is the actual retained score Gram, positive semidefinite for real deterministic directions. This is a cancellation/Schur identity with complete generated normalization, not positivity of individual Hessian entries or a lower bound on retained physical directions.

## GH4. Scope of actual advance and B2/L5

GH6 pays the long-time DIRECT interaction created by a single fixed-width nonincident family elimination, uniformly in number of blocks; even mutually interacting columns within each selected block are included. It does not prove decay of correlations propagated through a chain of near-time and spatial retained interactions. A finite-range action can have arbitrarily long correlation length. The original conditional broad-sheet control and the retained common slow-variable control therefore remain valid: they defeat an inference of a mass gap from an upper locality bound. The surviving physical covariance Cov_nu(QF,QG) still needs strict witness-relative attenuation at fixed physical scale (or direct BC5/P.408). No all-scale generated interaction lower bound, no arbitrary-width extension, no absolute-row Dobrushin contraction at isotropy. No new compulsory criterion and no replacement of physical H by auxiliary Hessian or gradient. All source/reconstruction, group and verification boundaries unchanged. Both Clay flags false.

## Verification

Local OPENBLAS_NUM_THREADS=1 timeout 90s Python scripts/check_ym_generated_column_hessian.py: 3,092 exact rational/integer assertions PASS; Git blob 0956cfaddca3cbae072cb858315ffeefdd791cee. Positive finite spin fixtures with actual coupled columns and two disjoint periodic switch cuts, exact orbit factorization and signed weighted identity, formal mixed derivative of normalized partition, original nonincident lattice plaquette inventory, exponential weighted Schur row/tail. Local illustrative generated Hessian diagram rendered and inspected. These controls do not verify continuous Wilson integration or inherited moment proofs. Lean scalar inequality appended, source only (no Agda/Lean executable available). No manual CI or merge. B2/L5 remains open.
