# P.37 — original folded covariant current, curvature defect and exact excess-feedback cut

7 December 2026. Johl Brown / DASHI; original Wilson/Balaban, classical trace calculus, discrete gauge geometry and resolvent comparison credited separately; separate JMD and donor provenance retained. Entry #1557 ed8dda7a; #1536 4a6e4cca; #1444 9e51dfa5. Current #1579 6079b36c, #1582 612f661d, #1559 f28f4eed metadata checked; #1567 dc63d515 relative observation frame and #1580 3a022559 uniform spectral-tail distinction retained, not imported as physical premises. Reuse P.127, P.136, P.140–147 on the literal alternative endpoint separator. No new physical actor or bare replacement Gibbs law.

## P.148 — exact plaquette current and curvature-defect decomposition

Keep the ORIGINAL positive-link left tangent coordinates used for A and B in P.140–146. At a fixed cell and a plaquette meeting an active pinned normal link, its open vertices are either one vertex or two adjacent vertices: in each transverse direction an open coordinate is a product condition, so three open vertices cannot occur. The plaquette has exactly two crossing edges. Orient them for this trace calculation from the retained endpoints a,b toward the open cell, inverting an original link if necessary. The other path on the retained boundary is Q from a to b, of length one or two, and the remaining open path is V (identity for one open vertex). Cycle/invert the real trace to the loop P=U_a V U_b^-1 Q^-1. If a crossing edge is an original incoming link, its original left tangent is a free-tail coordinate; set its tangent to zero when restricting to the active A block. This does NOT replace the score chart by the crossing orientation.

At fixed q write v for the first active tangent at a, w=Ad_Q v_b for the other at b, zero at any missing active endpoint. Use g=beta^-1/2 and the normalized representation trace, with Lie vectors identified with their skew-adjoint representation matrices. Let j=(d/dt at zero Q(t))Q^-1/g be the retained-path source current for a retained left direction k. It is the signed sum of at most two transported original link tangents (including inverse legs), so |j|<=sum over the path |k_e|. The derivative does not depend on eliminated variables. Write J_p=-j and D_p v_active=v-w. Then the actual varied loop for the mixed derivative is exp(gs v) P exp(-gs w) (Q Q(t)^-1), where Q Q(t)^-1 has first derivative -g j. In particular the normalized action Hessian in active directions and its mixed derivative are

    a_p(v,w)=-Re tr(v² P+P w²-2 v P w)
             =-Re tr((v-w)² P)-Re tr([v,w] P),
    b_p(v,w;j)=Re tr(v P j-P w j)
             =Re tr(P j(v-w)+P[j,w]).

The signs follow by cyclicity and beta g²=1. At P=I these are |v-w|² and -<v-w,j>=<D_p v_active,J_p k>. Formula holds for one active endpoint by setting the other to zero; no discarded upper-anchor term. Retained-only plaquettes or plaquettes with no active direction contribute zero to this mixed block.

At fixed q, average the displayed derivatives under the literal conditional Wilson law, by P.127 (Haar integration in the eliminated variable). Thus, with D the direct sum of D_p, J the direct sum of J_p and L=D*D,

    A=L+K,                 B=B0+R,             B0=D*J.       (148.1)

These are exact identities on the P.35 carrier. K and R are the sums of the displayed trace differences with P replaced by its deviation from I, including the commutator terms; no imaginary or antisymmetric curvature contribution is dropped. The fixed retained transports make L the same covariant folded graph with upper Dirichlet anchors used in P.141. Gauge transformations at retained vertices intertwine all four operators, including J in its chosen plaquette-root frame. K and R have the original plaquette stencil, and J has uniformly bounded operator norm by bounded path length and original incidence.

Write h_p(q)=E[|rho(P)-I|_rho|q]. The trace/Frobenius bound gives for each plaquette block ||K_p||+||R_p||<=C_G h_p (R_p is in the original source coordinates). P.135's sparse moment gives E h_p²<= E c_p²=2 E s_p<=2J_m/(theta beta), with J_m the admitted log moment constant (distinct from current J). For deterministic coordinate directions v,k, bounded row and column incidence yields

    E||K v||² <= C_G beta^-1 ||v||²,
    E||R k||² <= C_G beta^-1 ||k||².                       (148.2)

For example square each output sum by its bounded number of incident rows, then use the plaquette moment for each fixed input norm and sum each occurrence at most the bounded column incidence. On any principal active region whose incident h_p<=delta the operator error ||K_Q||<=C_G delta by the same finite-row estimate; for a local retained source k with its adjacent rows good, ||Rk||<=C_G delta ||k||. These are actual annealed coordinate error estimates, not inverse-weighted ones. The original P.134 obstruction already prohibits that inference.

## P.149 — exact longitudinal Ward weld and anchor cut

At each retained vertex take a deterministic Lie parameter z_x (with zero on open sites), and define its actual retained gauge direction (G_q z)_e=z_tail-Ad_(q_e) z_head. In the conditional cell let Vz be the original outgoing active direction z_tail, and Wz the incoming crossing direction at its pinned endpoint, implemented by the right shift U_e -> U_e exp(-gt z_head) on the original incoming edge. Gauge invariance of each incident original plaquette gives the exact cell action score identity

    F_(G_q z)^cell+F_(Vz)+F_(Wz)^right=0.

A cell action includes its plaquettes touching eliminated links; retained-only plaquette scores vanish on the retained gauge direction. Centering conditional scores does not change the identity (each eliminated left/right constant-coordinate score has mean zero by Haar invariance). Let C be the conditional mixed covariance of original active scores and these incoming right scores. Since the two coordinate families use distinct original links, conditional Ward gives C as their mixed original Hessian, hence it has nonzero entries only when the two crossing edges share a plaquette. By P.140 geometry these are precisely possible upper-anchor plaquettes (not lower-to-lower seams). Consequently

    B G_q z = -A Vz-C Wz.                                 (149.1)

For any q-measurable gauge parameter with C Wz=0 (in particular z vanishes at every incoming endpoint of upper-anchor plaquettes), the original ultra-soft normalized feedback obeys pointwise

    (G_q z)* B* A^dagger 1_(0,kappa](A) B G_q z
       = (Vz)* A 1_(0,kappa](A) Vz
       <= kappa ||Vz||².                                  (149.2)

This pays the anchor-free longitudinal source sector in its gauge-parameter norm. It is not an estimate in ||G_q z|| alone: a uniform gauge-parameter reconstruction would be another theorem. General retained sources are not all longitudinal. This calculation uses the right score only in the exact gauge identity, not as a replacement of the original pinned left-score space. At upper anchors the incoming score term must remain. Equation (149.1) is on the literal original fixed q and hence may be used for q-dependent G_q z without misapplying the deterministic-source estimate (148.2).

## P.150 — all-frequency reference feedback and actual finite-resolution comparison

Let G0=B0* L^-1 B0 (L invertible at every finite nonempty folded boundary because the deleted-seam lower reference faces each have upper anchors). This is the COVARIANT reference current projection, not a claimed approximation of the actual Gibbs probability law. Since D L^-1 D* is the orthogonal projection onto ran D, G0<=J*J<=C_G I pointwise. P.144's folded scalar heat bound and the nonnegative shifted-walk domination of the orthogonal connection heat kernel give, at every q,

    sup_x Tr 1_[0,u](L)_xx <= C_G u^(3/2),   0<u<=1.

For a fixed retained unit direction supported on one tail, B0 k is supported on its bounded original incident plaquette stencil and has uniformly bounded norm. The compression trace inequality of P.146 and geometric bands all the way to zero thus give

    k* B0* L^-1 1_(0,u](L) B0 k <= C_G sqrt(u).

Likewise the reference ridge difference on this local source is <=C_G sqrt(eta), 0<eta<=1: low lambda<=eta pays the preceding bound, intermediate dyadic bands (t,4t] pay C sqrt(t) eta/t, summing to C sqrt(eta), and lambda>1 pays C eta. Anneal and apply the same independent retained-tail gauge averaging as P.136. Because the local bound holds for every direction supported on a single tail, the averaged operator norm (or its signed quadratic bound when comparing two operators) follows from the bounded-dimensional tail blocks. Thus

    || E(G0-G0_eta)|| <= C_G sqrt(eta),
    G0_eta=B0*(L+eta I)^-1 B0.                             (150.1)

Now compare G_eta=B*(A+eta I)^-1 B with G0_eta on the SAME original q law. Both A and L are finite-range PSD uniformly bounded by M (take M>=24 plus a harmless incidence cap). For a fixed unit source supported at one retained tail, b=Bk,b0=B0k are bounded and supported in a deterministic bounded active stencil S. Let Q be its graph r-neighbourhood. The resolvent expansion

    (H+eta I)^-1 = 1/(M+eta) sum_(j>=0) [(M I-H)/(M+eta)]^j

applies for H=A,L and principal submatrices (0<=H<=M). For j<=r the quadratic expressions on the local b or b0 agree with those in the corresponding principal submatrix by finite propagation. The operator tail is <=eta^-1 exp(-c eta r), 0<eta<=1, for a constant c>0 depending only on M. This is uniform even on exceptional q. The graph ball contains <=C(r+1)^4 original active sites. The good event that all its incident h_p<=delta has failure probability <=C(r+1)^4 exp(J_m-theta beta delta²/2), by conditional Jensen and the sparse moment. On the good event, ||A_Q-L_Q||<=C delta and ||b-b0||<=C delta. The resolvent identity gives

    |b*(A_Q+eta)^-1 b - b0*(L_Q+eta)^-1 b0|
       <= C(delta/eta+delta/eta²).

On the exceptional event use the uniform C/eta bound on the two ridge quadratics, not a bound on the unregularized inverse. Annealing and independent-tail gauge averaging (applied to the signed difference, using arbitrary unit directions within each tail) gives

    || E(G_eta-G0_eta)|| <= C_G [
       delta/eta² + eta^-1 exp(-c eta r)
       + eta^-1 (r+1)^4 exp(J_m-theta beta delta²/2)].       (150.2)

Here no independence between b and the covariance is assumed. For beta sufficiently large choose delta=beta^-1/4, eta=beta^-1/16 and r=ceil(C eta^-1 log beta) with C large enough to make exp(-c eta r)<=beta^-4. All terms vanish uniformly in volume, physical cell depth and retained source support. This establishes actual finite-resolution feedback convergence to the covariant current reference on the original annealed law. It does not establish the limit of the actual unregularized pseudoinverse.

## P.151 — exact asymptotic excess-feedback weld, not a claimed gap

Set G=B*A^dagger B and U_kappa=B*A^dagger 1_(0,kappa](A) B. P.119/P.136 give ||E G||<=24 and positivity. Choose kappa=beta^-1/4, eta=beta^-1/16, eps=beta^-1/32. The difference G-G_eta is positive with eigenvalue multiplier eta/(lambda+eta) on the normalized feedback. Its difference from U_kappa, in annealed operator norm, is bounded by

    24 kappa/eta
       + C_G[sqrt(eps)+beta exp(J_m-theta sqrt(beta)/2)/kappa]
       + 24 eta/(eps+eta),

using P.146 on the intermediate band and positivity on the two other bands. Combining (150.1–2) gives the actual asymptotic identity

    || E(G-G0-U_kappa)|| <= o_beta(1),                     (151.1)

with an explicit sum of the displayed errors uniform in volume and depth. In particular E G >= E G0-o_beta(1) I. Vanishing full normalized ultra-soft feedback is now EQUIVALENT on this calendar to convergence of the actual total annealed feedback to the reference current projection. This is a signed excess-feedback criterion: the remaining positive correction is exactly the unresolved ultra-soft overlap. It is not a proof of that vanishing. For example A=s²,B=s has G=1 despite small raw B and vanishing ridge at eta>>s²; the original P.134 supplies the physical frozen-boundary version. The Schur residual C_RR-G inherits a negative ultra-soft correction, not an automatic lower bound.

P0: pay that excess by original connected source response/curvature or bypass this sufficient architecture with actual physical P.45. General generated multi-contact forcing, same-readout retained visibility/window and strict physical IR margin, normalized thermal occupation or direct ordered periodic exclusion, selected actor and independent review all remain open. No new physical spectral gap claimed, no transfer between distinct stationary and periodic actors. Both Clay flags remain false.

Local exact regression: scripts/check_ym_covariant_current.py, 7800 assertions PASS under 90s timeout, Git blob bb6f408befb41ea9eb5fe5880d818a11788fe998. Exact rational SU2 trace/commutator identities, ridge/soft excess split and small raw defect counterexample; not continuous Wilson integration, general compact-group numerical verification or formal kernel acceptance. No CI, master write or merge.


## 9 December 2026 — P.149 supplement: actual non-Abelian holonomy coercivity on complete raw hyperplanes

Johl Brown / DASHI, ChatGPT-assisted. User-directed Step 4, not a new spectral receiver. Entry branch readback of P.98 sep.trial.7 blob 66a00a51ef7439b81f248500e99cf6f87ff321db; preserve the actual raw gauge direction and anchor condition (149.1–2), P.63 separators, original P.119 normalized shift Hessian, original P.411 conditional product geometry, and P.408 sole physical endpoint. Classical graph connection Laplacian and synchronization/frustration geometry: Bandeira, Singer and Spielman, DOI 10.1137/120875338; numerical covariant-Laplacian probes of Yang–Mills: Greensite et al., DOI 10.1103/PhysRevD.71.114507. These are prior art, not imported physical gap results. Standard compact Lie representation, Haar change of variables, finite nets, Chernoff, path Cauchy–Schwarz, geometric-series inverse localization credited separately; distinct Wilson/Balaban, JMD/meta-introspector and donor/reviewer provenance retained. New result is an actual high-probability simultaneous covariant derivative floor and its precise neutral obstruction. Not a claim of novel graph Laplacian theory or a physical Hamiltonian inequality.

### H1. Uniform actual one-link holonomy displacement, no regularity assumption

Use the ORIGINAL finite nonaliased periodic Wilson law on a four-dimensional rectangular lattice, compact connected simple G, faithful finite-dimensional unitary action representation, normalized positive invariant Lie metric, beta>=1, g=beta^-1/2. Let pi be any FIXED finite-dimensional real orthogonal representation without invariant vectors (complex unitary can be realified). Denote d=dim(pi). The adjoint is an example. Compactness of the unit sphere and connectedness give

    b = inf_(||v||=1) max_(||X||<=1) ||d pi(X) v|| > 0.

Otherwise a unit v would be killed by every Lie derivative, hence fixed by the connected group. Uniform Taylor remainder in the fixed representation gives constants t0>0 and tau>0 such that for every unit v a unit-bounded X can be chosen with

    ||pi(exp(g t0 X))v-v|| >= 2 tau g.

Choose t0 small independently of beta and v. The direction may depend on fixed exterior data and v, but is held fixed in the one-link conditional integral. A chosen positive private link occurring once in a literal plaquette P=A U_e B admits the exterior-fixed right shift U_e -> U_e B exp(g t0 X) B^-1, taking P to P exp(g t0 X). Inverse occurrence can instead be shifted on the left, with the sign reversed. Work at each fixed exterior. Write nu for the full normalized one-link conditional of the ORIGINAL action, including every one of its incident original plaquettes, and R_t(U)=exp(S(U)-S(T_t U)). Haar substitution gives E_nu R_t=1. The P.119 normalized one-link Hessian bound |d_t² S(T_t U)|<=M_G holds for both left and right shifts, uniformly in the exterior, from the literal trace derivatives and beta g²=1. Consequently R_t²<=exp(M_G t²) R_(2t) and E_nu R_t²<=exp(M_G t²). The pushed law of T_t uses R_(-t), with the same bound. The full action of frozen links is irrelevant only because it is constant in this exact conditional integral.

Let A_v={||pi(P)v-v||>=tau g}. For each U at least one of U,T_(t0) U belongs to A_v: the two rotated vectors differ by at least 2 tau g by orthogonality. With p=nu(A_v), the likelihood estimate and CS imply

    1 <= p + exp(M_G t0²/2) sqrt(p)
      <= (1+exp(M_G t0²/2)) sqrt(p).
    nu(A_v) >= p0=(1+exp(M_G t0²/2))^-2 > 0.               (HC.1)

All constants depend only on fixed G/action/representation. No joint event or direction supremum claimed yet. This is not a pointwise lower bound on curvature or an estimate assuming a regular exterior; it is a uniform lower tail under the actual conditional probability. No need for the original all-set upper moments.

### H2. Exact independent private links and simultaneous coherent block probes

In any complete three-dimensional coordinate hyperplane of the original torus, partition its coordinate box into nonwrapping rectangular blocks with side lengths in [L,2L], L>=8 and each side of the hyperplane at least L. One way: consecutive length L intervals, with the final short remainder merged into the preceding interval. Within a block B select anchors x spaced by four in each coordinate, at coordinate positions 1,5,9,... relative to the lower block corner and <=side-2. At each x use the literal positive plaquette in the first two tangent axes and take its positive direction-2 link at x+e1 as private. Call the anchor count m, with c L³<=m<=C L³ (for L>=8). Distinct private links share no original action plaquette, including any face using the fourth axis. Indeed parallel private links can share a face only with bases displaced by a single transverse unit, which is excluded by the four-spacing and the one-unit margins even when the block covers a periodic side. Condition on ALL original links outside this finite private set for this block, including all other slices. The conditional law of private links is the exact product of their full individual conditionals. Distinct blocks and hyperplanes need not be independent; later use only a union bound.

For every root r in B and each anchor x choose the ordinary coordinate-order path r->x staying inside B, detouring around a private link if encountered: replace that oriented link by a three-edge path around the elementary face in the third tangent direction, choosing the side that stays inside B. The parallel displaced link is not private by spacing, and the two transverse links are not private. Reverse the detour for reverse traversal (the third coordinate is the same at both ends of the private link). Thus paths are deterministic, avoid ALL selected private links, have length <=C L and all their ordered transports T_(r,x) are fixed by the conditional exterior. Use the convention T transports from x to r. Across all ordered pairs (r,x) with r anywhere in B and x an anchor, each internal original link occurs with total multiplicity <=C L^4. To see this first allow all possible targets, not only anchors: a coordinate-order path crosses a specified axis-i edge only when the already traversed target coordinates and untraversed source coordinates match that edge; the remaining other-coordinate choices cost at most (2L)^2 and the two axis-i positions at most (2L)^2. A detour sends the count of the original private edge only to a bounded number of nearby edges, each of which can receive such contributions from at most a fixed number of nearby private edges. Count repeated traversals with multiplicity. Constants independent of field/volume. This is the actual full 3D block geometry, not a single chosen line.

Fix exterior, root r and unit vector v in its pi fiber. Apply (HC.1) with transported direction pi(T_(r,x)^-1)v at each anchor. The m events are independent conditionally on the exterior (one private link per event), each with probability >=p0. The elementary exponential Markov estimate with parameter log 2 gives

    Pr(number of successes < p0 m/2 | exterior)
       <= exp[-c0 m], c0=p0(1-log 2)/2>0.

Take a deterministic Euclidean epsilon-net on the unit sphere with epsilon=tau g/4 (shrink tau if needed), of cardinality <=(1+2/epsilon)^d by maximal disjoint-ball volume packing. Union over net vectors and all roots. The function ||(pi(P_x)-I)pi(T^-1)v|| is 2-Lipschitz in v, uniformly in the actual holonomy and transport. For every unit v, at least p0 m/2 anchors then have norm >=tau g/2, on the SAME event. Thus, except on a conditional event of probability <=C_(G,pi) L³ beta^(d/2) exp(-c_G m), simultaneously at every root and for every v (including fields chosen after seeing ALL links),

    sum_(x anchors) ||(pi(P_x)-I)pi(T_(r,x)^-1)v||²
          >= c_(G,pi) (m/beta)||v||².                    (HC.2)

Use the event defined by the actual simultaneous quadratic lower forms, not by one particular choice of net, so it is gauge invariant and is measurable in this hyperplane's original links. The displayed conditional probability is uniform; unconditional bound follows by integration. No conditional independence of plaquettes themselves after removing the exterior.

### H3. Actual quenched connection-Laplacian floor

For ANY site field z in the fixed representation, define its actual covariant link derivative on positive internal block links e=(x,y),

    (D_U z)_e=z_x-pi(U_e)z_y,   E_B(z)=sum_(e in B internal) ||(D_U z)_e||².

Transport telescoping along any ordered path of length k, using isometric transports, gives squared endpoint error <=k times sum of the edge energies, including multiplicities. In particular at an anchor x,

    ||(pi(P_x)-I) z_x||² <=4 sum_(e in P_x) ||(D_U z)_e||².

For w_x=pi(T_(r,x)^-1) z_r, ||w_x-z_x||²<=C L sum_(e in path(r,x)) ||(D_U z)_e||². Since ||pi(P_x)-I||<=2,

    ||(pi(P_x)-I)w_x||²
       <=2||(pi(P_x)-I)z_x||² +8||w_x-z_x||².

Apply (HC.2) to z_r and sum over r. The plaquette incidence is bounded, |B|<=C L³ and m>=c L³; the path congestion proved above bounds the total path-edge energy by C L^4 E_B. Therefore

    c (m/beta) sum_(r in B)||z_r||²
         <= C [|B|+L*L^4] E_B(z),
    E_B(z) >= c_(G,pi)/(beta L²) sum_(r in B)||z_r||².     (HC.3)

The estimate holds simultaneously for all site fields on the actual random configuration, including arbitrary measurable/adaptive z; there is no averaging of z or fixed-direction assumption. Sum over the disjoint blocks, then include the nonnegative links omitted at block seams. In each complete coordinate hyperplane the actual connection Laplacian D_U^*D_U consequently has lower bound lambda=c_(G,pi)/(beta L²), in dimensionless lattice units, on the good event. Its norm is <=12 by degree six and squared triangle. For the complete fixed physical periodic four-dimensional torus with mesh a, use the original selected logarithmic calendar beta=O(log(1/a)), beta>=1, and L=max(8,ceil((log(1/a))^(2/3))). All original sides at any fixed positive physical periods eventually exceed L. Union over all blocks of all four families of coordinate hyperplanes, at most C_period a^-4; probability of any failure bounded by

    C_(period,G,pi) a^-4 L³ beta^(d/2) exp(-c_(G,pi) L³). (HC.4)

This is superpolynomial in a on that ordered calendar, since L³>=log²(1/a). No limit interchange, uniform-in-infinite-volume estimate at FIXED beta, or assertion about arbitrary frozen full connection. The high-probability statement includes short rough components automatically, as (HC.1) holds for arbitrary exterior; no deletion of regular correlations or restriction of the normalized probability needed. The actual good event is on the original field, not an auxiliary independent-link ensemble.

On the good event, for the hyperplane connection Laplacian A, expand A^-1=M^-1 sum_(j>=0)(I-A/M)^j, M>=12. Finite propagation and the spectral interval [lambda,M] bound the operator between site supports at graph distance D by lambda^-1 (1-lambda/M)^D. Hence the quenched connection inverse has exponentially localized kernel with microscopic range O(beta L²), and the exact gradient-range projector D_U A^-1 D_U^* inherits localization with one-link padding. This range times a goes to zero. For fixed physical separation or a truncation radius ceil(C beta L² log²(1/a)), polynomially bounded test coefficients on the good event leave superpolynomially small tails. DO NOT average an unbounded inverse on the failure event; only remove that event in polynomially bounded marked pairings or use a genuinely bounded truncated/ridged operator. This is spatial coordinate localization of the gauge gradient projection, not decay of the physical time transfer.

### H4. Actual raw separator weld to the existing longitudinal gauge source

Take pi=Ad. On the original literal P.63 separator consisting of a union of complete coordinate base planes with all outgoing positive links retained, every retained base belongs to a full 3D hyperplane whose tangent links are present. Every pinned vertex not itself in this union is the head of a retained link from a base in it. On the single original good event for the chosen plane family, sum (HC.3) over the retained hyperplanes. A link is tangent to at most three selected planes and a vertex may appear more than once, which only strengthens the lower bound on the union. For a pinned head outside the union use any one incident retained link to bound ||z_head||²<=2||z_tail||²+2||z_tail-Ad_q z_head||²; bounded outgoing incidence controls the sum. Thus the literal gauge gradient G_q of P.149 on the graph of all pinned endpoints obeys

    ||z||² <= C_G beta L² ||G_q z||².                    (HC.5)

For each deterministic separator the requisite good event for its planes is measurable in its retained q and inherits (HC.4) from the original law. This supplies actual growing-cell gauge-parameter reconstruction with a polylogarithmic cost, not a uniform constant. No general claim for a punctured grid missing its planes or an arbitrary nonlinear chart. It is not the folded reference L of P.150, or the true conditional score matrix A_F. For the precise anchor-free longitudinal admission of (149.2), including C W z=0, insert (HC.5) and the fixed incidence bound on V to obtain on the good event

    (G_q z)^* B^* A^dagger 1_(0,kappa](A) B (G_q z)
          <= C_G kappa beta L² ||G_q z||².                (HC.6)

Thus a shrinking ultrasoft window with kappa beta L²->0 has vanishing relative feedback on these actual longitudinal sources, even q-adaptive on the event. The earlier chosen kappa=beta^-1/4 is NOT covered by this bound; no deletion of the entire P.151 ultrasoft correction or the transverse/incoming-anchor sectors. Polynomially bounded source tests can discard the rare failure in bounded observables, not infer integrability of an inverse. This is a paid portion of an existing gauge reconstruction request, not a required route to P.408.

### H5. Actual fundamental SU2 noncommuting plaquettes, and exact neutral obstruction

For SU2 let p,q be the actual plaquettes in planes (1,2) and (3,4) based at the same site, each with the positive direction-2 or direction-4 private edge at x+e1 or x+e3 respectively. Their two private edges do not share any original action plaquette: a common face must be in axes (2,4), but their bases differ in both other axes. Conditional on all other links their actual laws are independent. For quaternion holonomies P=(a,xi), Q=(b,eta), exact algebra gives

    ||Ad_P v-v||²=4||xi cross v||²,
    1-Re(P Q P^-1 Q^-1)=2||xi cross eta||².

Apply (HC.1) first to P in a fixed unit direction, so |xi|>=tau g/2 with conditional probability >=p0. Given P on that event apply (HC.1) to Q in direction xi/|xi|, permissible by the conditional product. Thus for the original normalized Wilson law,

    Pr(beta² [1-Re(P Q P^-1 Q^-1)] >= tau^4/8 | exterior)
         >= p0².                                        (HC.7)

The scalar commutator observable is gauge invariant, genuinely zero in a commuting pair, and this is a uniform nonperturbative lower tail for it even under arbitrary exterior. For a deterministic packed collection of such pairs (anchors separated by at least four in a lifted box, with appropriate seam margins), all private link face inventories are disjoint; the same Chernoff argument gives a positive fraction of successful pairs except with exp(-c m) conditional probability. This is noncommutativity of actual fluctuating holonomies, NOT a coefficient of a new commutator term in the original Wilson action, nor a proof that this scalar observable clusters.

The key Step 4 distinction: apply (HC.1–3) to the orthogonal complement W_nontriv of the invariant tensors in any fixed finite tensor representation, for example Ad tensor Ad. Orthogonality gives an EXACT decomposition of the actual connection derivative, for every original U, into the ordinary scalar gradient on W_inv and the covariant derivative on W_nontriv. The invariant metric tensor sum_A T_A tensor T_A is fixed by Ad_U tensor Ad_U, and the holonomy defect vanishes there pointwise for every plaquette and every beta. On its scalar factor the ordinary periodic gradient has nonzero eigenvalues 4 sum sin²(pi k_i/N_i), including long-wave eigenvalues tending to zero in lattice units. Thus the proven color coercivity cannot suppress the singlet by a holonomy-only operator argument. This is an exact auxiliary-operator obstruction, NOT a physical massless Yang–Mills state or a counterexample to Clay. Gauge-invariant composite marks depend on scalar amplitudes and the full interacting law; they are not simply adjoint sections, and a tensor singlet of this operator is not a reconstructed physical state. Even a nonzero commutator expectation or lower tail cannot control its separated connected response. The renormalized physical Hamiltonian is NOT a^-2 D_U^*D_U, and no operator domination follows from (HC.3). The old master YMBochnerWeitzenbockHamiltonianDominationBoundary local payload does not establish a same-actor OS operator identification or uniform error absorption. Do not set those flags from the present estimate. Similarly the actual action Hessian has additional signed curvature terms, not just the covariant scalar Laplacian. A weak-coupling small curvature upper moment is not an error bound below the new lambda.

The actual contribution to Step 4 is suppression and localization of nontrivial color transport/gauge-gradient modes on the full source, plus the precise unresolved neutral transfer after that suppression. Keep the original regular and short-rough connected scalar interaction, the incoming Maxwell reference cancellation and physical clock in §57/P.408. The same physical endpoint d_w(n)<=A_w q_G^n for common q_G<1 remains OPEN. No additional terminal criterion, no implication of a spectral floor on the physical H_G or a continuum theory. Both Clay flags false.

### H6. Verification

Local OPENBLAS_NUM_THREADS=1 timeout 90s Python [checker](../../scripts/check_ym_holonomy_coercivity.py), executed 561931 exact assertions PASS, final byte-matched commit aca1f957c095b11e339bbf085f1e32d2d4e25f74, blob 23956be292199c539856412880b1d8dffde410bc. Literal 3D rectangular/whole-period packed private links with all original 4D incident plaquettes, paths avoiding private links, path congestion, exact finite diagonal SO3 subgroup gauge-covariant telescoping/energy controls, rational SU2 Cayley quaternion commutator/adjoint action and invariant tensor, exact Bernoulli Chernoff arithmetic. These are finite algebra/geometry controls, not continuous conditional Haar integration, proof of the all-group analytic estimates independently, or sampling the Wilson vacuum. [Visualization](../../scripts/plot_ym_holonomy_coercivity.py), commit 8e20f3447b563440451aa7ad958d79cb3573e160, blob 245761a49a9a55aa5f135c0d682025d36e4b12a2; rendered and inspected. Schematic only. Neither Agda nor Lean executable on local PATH; analytic proof source-written, no independent acceptance, CI, merge or master mutation.
