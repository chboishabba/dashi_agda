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
