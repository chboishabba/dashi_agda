# P.27 — connected spectral response of the actual temporal anchor

7 December 2026. Johl Brown / DASHI; separate JMD/meta-introspector provenance retained. Parent #1557 b366899501a9c031370260e2b3bd527d283e3357; #1536 4a6e4cca and #1444 9e51dfa5 metadata rechecked. Reopened actual slab §§24–25, generated §§56–57, P.26 and NativeReplicaConnectedCancellation/ConnectivityAB. This is an all-group extension of the existing SU(2) §24 connected second-order calculation, not a new terminal criterion or a proof of the full source-path bound. Ordinary analytical proof, independent review pending.

## 1. P.98 — actual temporal spectral support bound

Fix a compact connected simple G and the original faithful finite-dimensional unitary representation rho. Use the original temporal-only normalized product convolution C on spatial raw links and its gauge-invariant restriction. Retain the original positive spatial plaquettes on tori of side >=3 (four distinct links per face). Write b_p=Re tr rho(U_p)/dim rho minus its product Haar mean, B=sum_p b_p. The constant removed from the original spatial action cancels in all transfer eigenvalue ratios. Put K_s=exp(sB/2) C exp(sB/2) and T_s=C^(1/2) exp(sB) C^(1/2), with the same positive nonzero spectrum (§24). All operators are on the original finite-volume Haar Hilbert space; gauge projection commutes with C and B. Write D for maximum link-face incidence (D=4 for the ordinary 3D spatial torus), M=sup_p ||b_p||_infinity<=2.

The one-link eigenvalues r_R are strictly positive by the character expansion §24.4, r_triv=1 and r_R<=r_*=1-c_G/beta<1 for nontrivial R by §25.1 (reduce c_G if necessary). The product Peter-Weyl decomposition includes all intertwiner multiplicities; its product eigenvalue for a representation tuple is prod_e r_(R_e). The support of a tuple is its nontrivial links. Choose one fixed nontrivial irreducible sigma. The original four-link gauge-invariant character loop chi_sigma(U_p) is nonzero, centered and has C eigenvalue r_sigma^4. Hence the upper centered physical edge q satisfies r_sigma^4<=q<=r_*.

For this fixed sigma, 1-r_sigma<=C_sigma/beta for beta>=1: the real normalized character differs from 1 by at most a constant times dist(g,1)^2 (Taylor at identity, compactness elsewhere); the original temporal density satisfies E dist(g,1)^2<=C/beta by the same two-sided quadratic action and Haar chart Gaussian integral estimates as §25.1. The normalizing integral also has the matching lower bound c beta^(-dim G/2) by integration over the beta^-1/2 ball. The imaginary character expectation cancels by inversion. Thus -log(r_sigma^4)/[-log r_*] is bounded by a finite group/representation constant N_G for large beta, and on the remaining compact beta interval by continuity and strict positivity. Every representation tuple in the q eigenspace has at most N_G nontrivial links, even for arbitrary coherent superpositions. Indeed q<=r_*^number of nontrivial links. This is a statement about the actual bare temporal spectrum, not a sparsity assumption on the interacting eigenstate.

## 2. P.99 — first connected response, uniform in cutoff and volume

Let P_q be the full product convolution spectral projection at q, and H_e the orthogonal projection onto nontrivial representations at link e. These projections commute with C. For a scope U let H_U=1-prod_(e in U)(1-H_e), the indicator of a nonempty support intersection in that representation decomposition.

Each centered b_p is a sum of nontrivial irreducible real character plaquette functions. On an input trivial on its four links it creates a nontrivial representation on every one of them, with no constant term. Thus it strictly lowers the C product eigenvalue on such input; all spectator links unchanged. Self-adjointness gives both sides of the exact identity
    P_q b_p P_q=P_q H_p b_p H_p P_q.
The same identity holds for a spectral interval I=[l,h] with h*r_*^4<l; use P_I instead, and the corresponding bound on support number from l. No eigenbasis locality of arbitrary interacting states is assumed.

For a unit vector psi in the q eigenspace, sum the quadratic forms BEFORE taking their total norm:
    |<psi,B psi>| <= M sum_p ||H_p psi||²
                   <= M D sum_e ||H_e psi||² <= M D N_G.
This holds on the full eigenspace at the physical q and hence on its gauge-invariant part. Vacuum derivative of log lambda0 at s=0 is exactly zero. Since T'_0=C^(1/2) B C^(1/2), all first directional slopes of log eigenvalues in that cluster are eigenvalues of P_q B P_q (restricted to the physical subspace). Consequently each first excitation-ratio slope ell'=d_s log(lambda_exc/lambda0)|0 obeys |ell'|<=M D N_G. This is uniform in volume, beta>=1, degeneracy and choice of unit vector. For the right derivative of the upper edge take the maximum slope.

For d_b(s)=1-q(s)^b, (25.1) then implies the actual initial relative response bound
    |d_s log d_b(0+)| <= M D N_G b q^b/(1-q^b)
                       <= M D N_G b exp(-c_G b/beta)/(1-exp(-c_G b/beta)).    (P.99)
Under the existing candidate logarithmic beta(a) calendar and b a->tau>0, the right side tends to zero. This is an actual initial source derivative, not an integral over a nonzero interacting interval. The first derivative vanishes exactly in the fundamental SU(2) sector of §24.2, which is stronger there.

## 3. P.100 — exact reciprocal cancellation at second order, all groups

At fixed finite beta and spatial volume define the reduced spectral function
    F_q(z)=(q+z)/(q-z) if z!=q; F_q(q)=0.
The value zero at resonance denotes exclusion of the entire eigenspace, not division by zero. The full C spectrum can be used throughout because the original gauge-invariant sources preserve the gauge subspace. For an analytic real eigenbranch of T_s from q (including a split degenerate cluster), with unit initial vector psi chosen to diagonalize the first-order compression, ordinary differentiated eigenvalue equations give
    (log lambda_exc)''(0)=<psi,G_q psi>,
    G_q=P_q B F_q(C) B P_q.
Indeed T''_0=C^(1/2) B² C^(1/2) and the reduced-resolvent second derivative divided by q is P_q B² P_q+2 P_q B C (q-C)^(-1)_(P_q^perp) B P_q. The missing P_q B P_q B P_q term cancels the square of the first log derivative on the chosen first-order eigenvector. This is not a claim that every branch's first and second matrices commute. At the vacuum use G_1 and the constant vector 1. The compact operator is analytic at each finite lattice, with isolated positive clusters; the usual real analytic branch splitting is sufficient.

For distinct plaquettes p,r with disjoint RAW LINK scopes, the exact identity is
    P_q [b_p F_q(C) b_r + b_r F_q(C) b_p] P_q=0.             (P.100)
Proof: use a product eigenbasis of C, grouped into p, r and spectators. For any two external tuples with product eigenvalue q, nonzero ordered matrix elements require unchanged spectators and changes only in those two disjoint scopes. The intermediate eigenvalues x,y for the two orders satisfy xy=q². The local matrix element products are identical since the supports are disjoint. If x=q then y=q and both terms are excluded. Otherwise F_q(x)+F_q(y)=0 by the reciprocal identity. Sum over the product basis, including all degeneracies (the same argument applies to matrix elements in any fixed eigenspace). The reduced spectral function is bounded at this finite cutoff, so the basis expansion is legitimate. The proof applies also to q=1, and to arbitrary real coefficients multiplying the plaquette sources. Do not replace the paired signed sum by the sum of its absolute terms. No simple-cycle-only gauge fixing or relative orientation deletion is used.

For an ordered pair of overlapping scopes, including p=r, put U=p union r and
    v_pr=<1,b_p F_1(C) b_r 1>.
If an external tuple is trivial on U, both insertions leave the spectator tuple unchanged. To return to total eigenvalue q the final tuple must again be trivial on U; its only intermediate local eigenvalues z give total q z. Then F_q(q z)=F_1(z), including the excluded z=1. Hence
    A_pr=P_q b_p F_q(C) b_r P_q-v_pr P_q
        = H_U A_pr H_U.
The corresponding left statement follows by applying the same argument to the adjoint (r,p). Combining with P.100,
    G_q-<1,G_1 1>P_q = sum_(p,r: p intersects r) A_pr.      (P.101)
These equalities are source-specific connected cancellation on the actual spectral excitation, even when it is delocalized or degenerate.

## 4. P.102 — quantitative second-order response and denominator separation

Let delta_q=dist(q,spec(C) minus {q}) in the full product Haar spectrum; delta_1 analogous. The norms of reduced spectral functions are <=2/delta_q and <=2/delta_1. Thus ||A_pr||<=2 M²(1/delta_q+1/delta_1). Each occupied link belongs to at most 8 D² ordered overlapping pairs (count p containing e or r containing e, and at most 4D choices for the other). With the exact support identities, for any unit psi in P_q,
    |<psi,(G_q-<1,G_1 1>P_q)psi>|
       <= 16 D² M² N_G (1/delta_q+1/delta_1).               (P.102)

For every FIXED beta this is uniform in spatial volume, including the full-product reduced-resolvent denominator. Proof: q>=r_sigma^4=q_min>0; any product eigenvalue >=q_min/2 uses at most log(q_min/2)/log(r_*) nontrivial links and each nontrivial eigenvalue is >=q_min/2. The compact one-link convolution has finitely many such eigenvalues (with multiplicity); hence all possible product values in this range lie in one finite set independent of volume. Distinct values of that set have positive minimum separation; the remaining lower spectrum is at distance >=q_min/2 from q. The corresponding delta_1>=c_G/beta. No uniform-in-beta inverse bound on delta_q is inferred: nearly coinciding different representation products are real possible denominators. Grouped resonant clusters require an actual common-cluster effective operator, not replacing delta_q by the vacuum gap. The bound is not a proof of a radius of convergence uniform in volume or beta.

For each analytic branch ell(s)=log(lambda_exc/lambda0), the exact slab curvature is
    (log d_b)''=-b Q/(1-Q) ell'' - b² Q/(1-Q)² (ell')², Q=exp(b ell).
At the temporal anchor P.99 and P.102 bound its terms. At the upper envelope use the appropriate one-sided branch and do not differentiate through a crossing twice without justification.

## 5. Whole-path weld, reverse cut and controls

P.99 is an actual all-group initial relative response payment; P.100–102 are actual signed second-order cancellation and fixed-beta volume-uniform estimates, not another sufficient terminal criterion. The correct continuation of §25, §56–57 and P.26 is to transport the connected projection to the actual interacting spectral band, retaining vacuum-normalized dressed excitations, all source spectators and resonant channels. Source mixed derivatives are conditional connected jets of the actual generated factors; P.100 is an initial identity they must reproduce, not a claim that two disjoint bare plaquettes still commute through the interacting resolvent. In particular the raw sum B acting on the vacuum has norm growing as sqrt(number of plaquettes) when centered plaquette characters have nonzero variance (orthogonality by unmatched Haar link). One cannot bound off-band coupling by the compressed first-order bound or discard extensive disconnected terms before the vacuum subtraction. The existing §56 fixed-depth connected jets and §57 incoming contraction do not yet control this dressed projected forcing at growing physical depth. The integrated positive part of (25.1) still needs a uniform bound along the full actual s in [0,beta(a)], including possible gap crossings, thin/mixed sectors and physical selected-actor correspondence. No independent Dobrushin or marked normalization prerequisite added to the stationary route; direct periodic P.45 remains alternative.

Prior art: ordinary Peter-Weyl/Haar character theory, analytic self-adjoint spectral perturbation, linked-cluster cancellation, Wilson/Luscher/Balaban, and the existing DASHI §24/25 construction. Related weak perturbation stability literature: D. Yarotsky, Quasi-particles in weak perturbations of non-interacting quantum lattice systems, arXiv:math-ph/0411042; Ground states in relatively bounded quantum perturbations of classical lattice systems, arXiv:math-ph/0412040. These abstracts concern weak quantum Hamiltonian perturbations; no theorem is imported for the original Wilson transfer logarithm, much less for the full isotropic trajectory. Johl Brown/DASHI source-specific projection and connected weld; JMD/meta-introspector provenance separately retained.

Local exact script scripts/check_ym_anchor_connected_response.py: OPENBLAS_NUM_THREADS=1 timeout 90s Python, 16842 exact assertions PASS; local git hash-object 8ea961f2b824ecc1ab3a638f834ee56c19c78d91. Tests arbitrary finite tensor local source matrices, degenerate product spectral values, both orders of disjoint insertion, exact resonance exclusion, vacuum subtraction, and actual periodic spatial incidence. These are finite algebra and incidence controls, not a continuous compact-group spectral computation. Existing Agda Schur owner extended with denominator-cleared reciprocal identities, no new postulates; no Agda executable locally, kernel replay pending. No CI, merge or master mutation. Reviewed A/C scope unchanged; no Clay mass-gap claim.
