# P.49 — original signed plaquette Ward frame and exact coherent susceptibility cut

7 December 2026. Johl Brown / DASHI research direction and source-specific synthesis, assisted derivation; preserve distinct JMD, meta-introspector and reviewed donor provenance. User-supplied original SU2 signed transverse-staple variance construction credited as the inspiration and separate fundamental-SU2 route, not claimed as a new derivation here. P.46 centered staple Ward, P.47 relative-staple mixed receiver and P.48 periodic susceptibility remain canonical. Classical Wilson/Lüscher/Bałaban, Haar Schwinger–Dyson, Casimir, conditional covariance, pressure convexity and exponential Jensen methods credited separately; no priority claim for these classical tools. New weld is original opposite-edge mixed Ward receiver WITH the mixed action derivative (unlike P.47), its signed dense conditional upper/lower contact form on the same physical actor, and signed extension of the exact periodic susceptibility route. Entry #1557 97118e8f1e327459ca6fef751f5787dfb280e492; #1536 a6c7d9b1, #1444 ae7fc107, #1567 923c9e7d, #1559 b91e27ca, #1579 e1ea23bf, #1582 b7d01681 metadata checked. Targeted master search and original SparseChessboardBidi20261119 (blob d6b33126a588dce208cb331f7652a77e0f8d9f17), actual AllGroupUniformMarkedUV20261204 (blob 2bd49de79b5124d3131ae81022b8b6a15be85e0c, §§3,9) and PhysicalBridgeDivergence20261207 (blob 043b21e6b5141de3ff802ab081faf513c5ebc930) reopened. No exhaustive transitive audit. Prior-art search includes Chatterjee, The leading term of the Yang–Mills free energy, JFA 271 (2016), arXiv:1602.01222: leading free-energy asymptotics, not the required pointwise curvature of pressure. No inference of derivative convergence from free-energy convergence. P.49 tranche numbering distinct from original terminal equation P.45.

## P.205 — exact opposite-edge signed Ward receiver, all admitted groups

Use actual original compact connected simple G with fixed faithful unitary rho, normalized real Frobenius metric on its Lie algebra, original periodic nonaliased lattice periods >=3 subject also to the original admitted moment calendar. Let X_p=beta s(P_p), s=1-Re tr_rho. For each original plaquette p choose either pair of opposite parallel original positive edges u,v. Their tails are joined by a single original transverse edge T and heads by another R; T,R exclude u,v. Up to inverse and cyclic trace the actual plaquette word is W=U_u^-1 T U_v R^-1. No other original plaquette contains both u,v: same parallel edge direction and adjacent transverse coordinate fix the plane and unique elementary face on periods >=3. This is distinct from P.47's two-face rectangle (there the probes share NO original action row).

Write D_{u,a}=beta^-1/2 X_{u,v_a}, D_{v,a}=beta^-1/2 X_{v,Ad_(T^-1)v_a}, using actual left-invariant generators and orthonormal Lie frame v_a. Their coefficients are frozen in both probes, so the derivatives commute and are individually divergence free for Haar at fixed other links. On original Wilson action S let F_{u,a}=D_{u,a} S and F_{v,a}=D_{v,a} S. Define
    h_p=-sum_a (F_{u,a} F_{v,a}-D_{u,a}D_{v,a} S).
The signed mixed action derivative is essential because the original face couples the probes. Unlike P.47 do NOT factor the two-link law. The density derivative identity D_u D_v exp(-S)=(F_u F_v-D_u D_v S) exp(-S) holds at fixed other links. Integrating either derivative by Haar gives
    E[h_p | outside u]=E[h_p | outside v]=0,
    E[h_p f]=-E sum_a D_{u,a}D_{v,a} f.
This works also on the full actual extended stationary middle bridge with u,v spatial middle links: temporal rows participate in F_u,F_v and mixed S derivatives; exterior/Perron factors are constant in both. Invariance follows by adjoint-covariant contraction between tails; no nonphysical fixed gauge used.

For q!=p the mixed derivative of X_q vanishes exactly by incidence. At p the two normalized shifts combine as
    U_u^-1 exp[g(t-s)v_a] T U_v R^-1,   g=beta^-1/2.
Therefore with C=-sum_a v_a² and Wtilde=T U_v R^-1 U_u^-1,
    E[h_p X_q]=delta_pq b_p,
    b_p=E Re tr_rho(C Wtilde)=dim G+O_G(beta^-1/2).
Here tr_rho(C)=dim G by the actual metric. The error is bounded by the admitted first chord moment. Casimir not required scalar or irreducible rep. This exact diagonal receiver is for original PLAQUETTES, not the P.47 relative staples; no SU2-specific spherical covariance or nonnegative weights. On sufficiently large beta, b_p>=dim G/2 uniformly in original volume and choice of either probe pair.

The original normalized action score has local bound C sqrt(beta) sum_(q incident u)c_q, c_q=||rho(P_q)-I||. Fixed fourth moments from the admitted original all-set moment bound its L4 uniformly. The normalized mixed action derivative has deterministic uniform O(1) bound (finite incidence and beta g²=1); thus ||h_p||_2<=C_G. Each h_p depends only on the two bounded original stars and the transporter; pairings with disjoint supports vanish by exterior centering. Bounded overlap gives
    ||sum_p z_p h_p||²_2<=C_G sum_p |z_p|².               (205.1)
All tests use the full original measure, including the signed Hessian contact. This is a local Gram upper bound on Ward probes, not a connected upper variance estimate of plaquettes.

## P.206 — original signed dense conditional variance and exact colour Hessian comparison

Take any original independent link set I (no original plaquette contains two selected links), q its complete original complement, and A(I) the original faces touching I. For each p in A(I), choose u in I and v its opposite edge. Thus q excludes u; v is retained and may be known in q. P.205 needs only centering outside EITHER probe, not both, for this conditional comparison. For F_w=sum_p w_p X_p with arbitrary real or complex deterministic weights on all original plaquettes, including any unrefreshed rows, choose H=sum_(p in A(I)) w_p h_p. Then E[H|q]=0 and
    <H,F_w-E[F_w|q]>=sum_(p in A(I)) |w_p|² b_p.
The Gram bound and Cauchy–Schwarz give the actual lower conditional variance, uniformly in growing support and coefficient signs:
    E Var(F_w|q)>=c_G sum_(p in A(I)) |w_p|².
For the upper bound, given q the I links factor under the true original law. Each refreshed star contributes only its at most six original incident marked plaquettes; distinct star residuals are orthogonal at fixed q. For each star apply finite CS and conditional expectation contraction and then original second moment:
    E Var(F_w|q)<=C_G sum_(p in A(I)) |w_p|².             (206.1)
No independence of original plaquettes or latent means. The exact deterministic coefficient lower and upper refer to beta-normalized deficits X; for unnormalized real trace or deficit plaquette sums both bounds acquire beta^-2. This recovers the supplied signed SU2 scale and extends it by a different actual geometric argument to admitted all-group periodic and stationary original moments. It also proves the unconditional signed lower frame for arbitrary plaquette support by choosing opposite probes independently for every p and using (205.1) directly, or by averaging independent colours covering all links. No need for private links across the whole marked family. Geometric admission periods>=3 does not extend the underlying moment calendar to arbitrary odd periods.

Let C_full denote the covariance matrix of X under the actual full law, C_I=E Cov(X|q), C_lat=Cov(E[X|q]). Exact total covariance gives C_full=C_I+C_lat and on the entire coefficient space
    c_G diag(1_A(I)) <= C_I <= C_G diag(1_A(I)).
This is an actual pointwise-in-original-coupling annealed Hessian contact bound. In the exact one-colour generated action F_R(j;q)=-log int exp[-S+sum j_p X_p] dH_I (retained-only terms included), its source Hessian at j=0 is -Cov(X|q), so the contact contribution has its true NEGATIVE sign in the generated action. Its annealed magnitude is two-sided comparable to the incident coefficient norm. The surviving positive full pressure curvature C_lat is not controlled from above. This is the exact location of the noncontact signed synthesis obstruction.

## P.207 — actual stationary signed physical form and its limitation

Take purely spatial elementary plaquettes of the actual middle slice X0, mark f_w=sum w_p(X_p-E X_p). Select opposite spatial probes and use the full original extended stationary triple with both physical bounding slices Z. Each h_p is centered given Z. Its conditional projection m_p=E[h_p|X0] retains exact diagonal pairing and collective upper Gram. The already-written P.44 B1 two-ended predictor yields for the coefficient analysis map A f=(b_p^-1 <m_p,f>)_p
    ||A f||² <= C_G <f,tanh(aH_a) f>,
    A f_w=w.
Therefore <f_w,tanh(aH_a)f_w>>=c_G||w||² for arbitrary signed/complex spatial plaquette weights. The contact negative energy norm of sum z_p m_p is <=C_G a||z||². In particular any f_w in a fixed physical energy band (0,E] must have ||f_w||²>=c_G||w||²/tanh(aE); approximate band realization gives the same P.198 receiver test. This extends the signed lower form from relative-staple to elementary curvature marks. It is NOT a uniform physical gap: a local mixed Ward contact is still null in its own separated periodic marked kernel when at least one probe is interior with all its action factors inside the slab and partner exterior to it. Positive conditional fluctuation is not positive noncollapsed continuum state norm. No identification of the dense selected family with elementary plaquette span.

## P.208 — exact pointwise isotropic contact removal from signed susceptibility

Use P.200–202 actual one-slice real signed spatial profile w repeated in time, Q=sum w_p²>0, B_t=beta sum w_p s(P_(p,t))/sqrt(Q), at b=0. Define F=sum_t B_t and its exact susceptibility chi_0=Var(F)/L. Choose any original independent link set I on the full periodic lattice; need not be time invariant. For q its complete complement, (206.1) gives
    chi_0 = L^-1 E Var(F|q) + L^-1 Var(E[F|q]),
    0 <= L^-1 E Var(F|q) <= C_G.
If a fixed fraction of the coefficient mass lies on incident faces the first term is also >=c_G times that fraction. Thus on the actual original isotropic law, a chi_0 differs from a L^-1 Var(E[F|q]) by at most C_G a. With physical calibration z_a the difference is <=C_G a |z_a|². Whenever this last term vanishes, the exact pointwise sufficient criterion in P.203 is equivalent to vanishing of the scaled coherent latent variance, not to contraction of the thermal sector. This is a genuine volume-uniform upper estimate on the removed susceptibility at the original coupling, with arbitrary signed spatial weights; it is NOT an upper estimate for the remaining latent mean. Multiple colours may remove additional contacts only with their actual subsequent conditional geometry and costs. No assumption original independence persists after elimination.

## P.209 — signed periodic susceptibility average using actual all-set exponential moment

For deterministic real spatial w (signed), let W1=sum |w_p|, Q=sum w_p², M=max |w_p|>0, V=sum_(p,t) w_p s(P_(p,t)), V no longer nonnegative. P.48's monotone nonnegative-source proof cannot be used directly. Reuse instead actual AllGroupUniformMarkedUV §§3,9:
    E_0 exp(theta sum_(p in U) X_p) <= exp(J |U|)
for each deterministic distinct original plaquette subset U with theta,J fixed on admitted calendar. Constants absorb original J/24 convention. The moment holds on the original isotropic law only. For arbitrary deterministic 0<=u_p<=1, Jensen using auxiliary independent Bernoulli inclusion with probability u_p gives
    E_0 exp(theta sum_p u_p X_p)
      <= E_mask E_0 exp(theta sum_(p in mask) X_p)
      <= prod_p (1+u_p(exp(J)-1))
      <= exp((exp(J)-1) sum_p u_p).
No physical independence. For |b|<=theta beta/M set u_(p,t)=|b w_p|/(theta beta). With psi(b)=log E_0 exp(-b V) obtain
    -C |b| L W1/beta <= psi(b) <= C |b| L W1/beta.
Upper by the weighted exponential moment, lower by Jensen and actual first moment. Perturbed law retains positive spatial couplings if |b| M<beta (shrink theta if necessary); in any case its transfer remains positive by multiplication congruence. All temporal rows and clock unchanged. For h>0, 2h M<=theta beta, convexity bounds both endpoint derivatives by secants across [-2h,2h]:
    psi'(h)<= (psi(2h)-psi(h))/h<=3 C L W1/beta,
    psi'(-h)>= (psi(-h)-psi(-2h))/h>=-3 C L W1/beta.
Exactly psi''(b)=Var_b V and chi_b=beta² psi''(b)/(L Q), so
    (1/(2h)) int_(-h)^h chi_b db <= C_G beta W1/(h Q).   (209.1)
This is the actual upper averaged response for arbitrary signed spatial profiles, no tilted sparse moments required. Same-mark temporal reflection/transfer positivity, even for signed w, then gives the P.201 arbitrary temporal form upper and P.202 actual doubled positive soft relative-energy marked bound
    (1/(2h)) int_(-h)^h C_b^soft(r;E) db
         <= C_G exp(tau E) a beta W1/(tau h Q).
The actual same-period reference, adequate blank arcs and mark calibration from P.202 retained. For bounded M and W1/Q, h=beta^-1 gives O(a beta²) on the admitted logarithmic calendar for signed profiles; one may also take h=c beta/M (fixed sufficiently small c), giving O(a M W1/Q), a stronger averaged rate over a fixed RELATIVE coupling window. That wider window need not describe the selected continuum tuning. Different profiles use different perturbed families, not a simultaneous bound on the whole signed spatial covariance operator. Mark calibration multiplies by |z_a|². Neither variant pays the original pointwise b=0, nor the complete dense-word terminal exclusion. P.203 narrow-peak obstruction remains valid and cannot be defeated by local lower frame or convexity alone.

## P.210 — controlling terminal and actual verification

User's signed SU2 local covariance insight has an independent all-group opposite-edge Ward implementation, with signed mixed Hessian retained. P.205–207 pay actual signed elementary plaquette lower, conditional upper and original stationary form on admitted moments. P.208 identifies and bounds the exact isotropic susceptibility contact O(1) and leaves precisely the coherent latent susceptibility. P.209 extends the actual averaged periodic spectral upper to signed spatial profiles, including growing support, but not isotropic pointwise upper. Remaining P0: prove actual calibrated coherent latent upper (or a strict joint invariant-sector physical margin or direct ordered selected P.45), full physical state visibility and independent verification. Neither finite-scale conditional variance nor averaged source spectral suppression establishes noncollapse or mass gap. A/C reviewed scope, selected order, native/OPE and independent analytical/formal acceptance distinct. Both Clay flags false.

Actual local OPENBLAS_NUM_THREADS=1 timeout 90s python scripts/check_ym_signed_plaquette_ward.py: 31276 exact assertions PASS, git hash-object 93d03240eafbfead22879e2e55193f57193b2dba. Exact finite 3D/4D opposite-edge incidence, rational SU2 transported trace derivatives, correlated two-variable discrete mixed signed-density receiver, weighted Bernoulli product identity and conditional covariance splitting. No continuous Wilson integration, independent analytical proof review, numerical physical spectra or Agda/Lean kernel acceptance. No CI, master mutation or merge.
