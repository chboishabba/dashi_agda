# P.82 — finite Schur-horizontal transport on the actual compact conditional Wilson law

8 December 2026. Johl Brown / DASHI source-specific synthesis, ChatGPT-assisted. Original Wilson/Bałaban, JMD, meta-introspector and donor attribution remain distinct. Classical Haar integration by parts, Schur complement, Hellinger distance and Cauchy–Schwarz are prior mathematics. Entry PR #1557 b9f3a1e9d8780679d522fd614f9894e4de81f10c. Reopened WholeCut §§26,36–40,56–57, original P.79–80 and current ledger. Preserve actual high-relative and geometric root budgets. Concurrent P.81 (quadratic Ward clusters, e5ace204) is complementary: exact separated score-pair cancellation and Casimir energy contacts address raw relative score observables, whereas this result controls finite compensated conditional-law movement. Neither pays the remaining calibrated retained energy correlation. Renumbered P.82 to preserve its ownership. No new measure or global regular conditioning.

## P.364 — finite reference displacement and exact original-source path

At fixed admitted finite J, use the existing complete compact Haar chart Q,V and actual S=g^-2 s(U(Q,V))-log j_J, g=beta^-1/2. Write H=L_v*L_v, B=L_v*L_q, K=L_q*L_q-B*H^-1 B as in §56. The flat relative quadratic form has the exact identity
    E(v,q)=1/2 <v+H^-1 Bq,H(v+H^-1 Bq)>+1/2 <q,Kq>.
For retained direction k and h*=H^-1 Bk, translation (q,v)->(q+tk,v-th*) leaves the first term exactly invariant. The increment is solely t<k,Kq>+t²<k,Kk>/2. If h is a truncation, the coefficient of the relative linear term is t(Bk-Hh). This is the geometric meaning of §56.1's cancellation; no claim that full compact action is quadratic or that K has an infrared floor.

For the actual finite path choose a lifted terminal box with a fixed rooted spanning tree of the coordinate-order paths in §26.1 (enlarge it to cover the localized inverse test). Choose a deterministic normalized retained direction k in the common root frame supported off the chosen tree, with fixed finite support. Keep every tree link determining the frame fixed. Choose h as the §56.1 truncation of H^-1 Bk, with the actual embedding and weighted tail O(g). Rotate directions back to the original coordinates by the frozen frame at each Q. Since the tree links do not change, the frame is constant along the whole path, not merely frozen infinitesimally. All the necessary relative frame changes at each Q are product orthogonal adjoint changes as in §26.1, and likewise constant along the path. Work only in this admitted local tree-fixed direction class; do not assume that arbitrary Q-dependent directions have this property.

Let Phi_t(Q,V)=(Q_t,V_t) be the simultaneous left translations exp(gt k) in retained coordinates and exp(-gt h) in relative coordinates in that frame. They preserve the actual product Haar reference: disintegrate it over fixed tree variables, then apply the product left translations to the remaining factors. Phi_t is a one-parameter group, inverse Phi_-t. The same argument gives a Haar-preserving retained flow phi_t and fibre isomorphism psi_t. This uses the full compact inverse chart including its actual Jacobian inside S, not an exponential-coordinate Lebesgue replacement. All marks/spectators retained. At fixed J and fixed direction, the original finite-stencil Hessian row bounds (§36.1, §56.4), with the localized inverse norm, give
    |X² S| <= M_J,k
uniformly on the compact source, where X=d/dt along Phi_t. The normalized factor g cancels the beta in the original second derivative. The finite-volume and weighted inverse truncation requirements remain those of §56; M does not grow with the total lattice volume at fixed J,k. No claim of physical-depth uniformity.

![Inspected geometric reference diagram](diagrams/YMClayTerminalFiniteHorizontal20261208.svg)

## P.365 — actual annealed likelihood and finite conditional Hellinger bound

Let mu denote the full normalized compact original law. The flow is divergence-free for the reference. Put A=X S and M=M_J,k. Haar integration by parts gives E_mu A=0 and
    E_mu[A exp(lambda A)]=lambda E_mu[(X A) exp(lambda A)].
Hence E_mu exp(lambda A)<=exp(M lambda²/2) for real lambda (use -X for negative lambda). Taylor along the same flow gives S(Phi_t x)-S(x)<=t A(x)+Mt²/2. For r_t=d(Phi_t*mu)/dmu, change variables gives the exact identity
    E_mu r_t² = E_mu exp(S(Phi_t x)-S(x)) <= exp(Mt²).
Consequently the likelihood r_t^Q of phi_t*mu_Q relative to mu_Q satisfies ||r_t^Q||_2<=exp(Mt²/2), by conditional Jensen. This is on the full original compact law. It does not require global regularity.

Let p_Q(V) be the normalized conditional density in product relative Haar. Pull the shifted fibre back to the original coordinates:
    p_t(V|Q)=p_{Q_t}(psi_t V).
It integrates to one because psi_t preserves relative Haar. Define H_Q(t)^2=int (sqrt(p_t)-sqrt(p_0))² dH(V) (no factor 1/2). Differentiating the actual numerator and its actual partition gives
    d/dt sqrt(p_t)=-1/2 sqrt(p_t)[A(Phi_t(Q,V))-E_mu(A|Q_t)].
Thus its squared Hilbert-space speed is F(Q_t)/4, with F(Q)=Var_mu(A|Q). No approximation of the conditional law or its normalization has been made.

By existing §56.1, after applying the same rooted frame and truncated horizontal inverse, ||A-E(A|Q)||_4<=C_J,k g (fixed support/embedding). Thus ||F||_{L²(mu_Q)}<=C_J,k² g². Conditional Jensen, the marginal likelihood above and Cauchy–Schwarz now give
    E_mu_Q F(Q_t) <= exp(Mt²/2) C_J,k² g².
Apply Hilbert-space Cauchy–Schwarz along the actual density path and average:
    E_mu_Q H_Q(t)^2 <= (|t|/4) int_0^|t| E_mu_Q F(Q_{sgn(t)s}) ds
                      <= (C_J,k²/4) g² t² exp(Mt²/2).
The whole full compact conditional kernel is close after compensation in annealed Hellinger distance, for bounded normalized local t. This is stronger in test class than the finite threshold comparison of §40; not a comparison of unconditional retained laws or a uniform conditional bound for arbitrary frozen exterior.

Total variation of the two fibre laws (half L1) is <=H_Q(t) by the square-root factorization and Cauchy–Schwarz. For deterministic t, pushing the original joint law by Phi_t and comparing it to the law with the SAME shifted retained marginal but actual target fibre mu(.|Q_t) therefore costs at most C_J,k g |t| exp(Mt²/4)/2 in total variation. The retained marginal is not reset to the original one. The statement controls any bounded measurable test on the full relative fibre, not just local smooth polynomial marks.

## P.366 — bounded adaptive one-direction displacement and calibrated limitation

At each Q, for every |t|<=T, the same path Cauchy–Schwarz gives
    sup_(|t|<=T) H_Q(t)^2 <= (T/4) int_-T^T F(Q_s) ds.
After averaging:
    E sup_(|t|<=T) H_Q(t)^2 <= (C_J,k²/2) g² T² exp(MT²/2).
Consequently even a bounded adaptively chosen scalar displacement t(Q,auxiliary), along this SAME tree-fixed direction, has a fibre-kernel comparison budget in expectation. For a random displacement depending on V this is only a kernel evaluation bound at t(Q,V), not a statement that the adaptive transformation of the conditional law preserves Haar or that its pushed-forward law has this density. For Q-dependent t, the target-fibre comparison can be coupled conditional on the original Q and auxiliary parameter if the auxiliary does not depend on V. No unproved likelihood for adaptive transport is used.

For an arbitrary common relative test f the exact weighted comparison is
    |E_(p_t) f-E_(p_0) f|² <= 2 H_Q(t)^2 (E_(p_t)|f|²+E_(p_0)|f|²).
The bounded-test case follows immediately, but a growing calibrated mark needs its own weighted moment bound. Since beta~log(1/a), O(g) alone cannot absorb polynomial a^-D calibration. This transport therefore does not discharge P.71's physical weighted gate or P.79's low-order parity-cut budget: a compensated translation is not the raw coordinatewise orientation flip, and no identification with the active rows has been proved. Likewise the relative-only quadratic backbone needs §39's separate whitening/local reintegration; the retained-only K and nonlinear marginal remain.

## P.367 — remaining cut and acceptance

P.79 high-relative and P.80 geometric exceptional bounds unchanged. New paid subproblem at ordinary-proof conditional level: finite tree-fixed Schur-aligned movement of the actual original normalized full conditional fibre law with annealed Hellinger O(g) at fixed J. Remaining actual producer: a scale-normalized collective horizontal transport with a physical relative/calibrated norm (not raw bounded-test TV), actual low-relative signed obstruction or alternative direct marked decay, and strict coherent retained physical dynamics. Use §57's signed cochain contraction for incoming residuals, not as a mass gap for the retained reference. P.77 annular exclusion on the full dense family remains the direct terminal target. E1/D2/N1/G1, native correspondence and independent acceptance remain open. No global regularity or all-depth constants asserted.

Formal [finite rational identities](../../DASHI/Physics/YangMills/BalabanFiniteHorizontalTransportExact.agda) reuse the existing rational RingSolver/ProofLevel convention: exact residual expansion, aligned increment, two-component Lagrange identity and centered-score constant cancellation; conditional/pending kernel. [Regression](../../scripts/check_ym_finite_horizontal_transport.py) locally executed under 90s cap: 3289 exact symbolic/integer checks and 72 numerical compact torus comparator checks PASS. Exact checker blob c9311803bbf318518ca4e2f1e2c9cbf79ad1da28. Compact comparator is not the Wilson integral; numerical quadrature is not exact rational evidence. SVG source blob 698bfed20f76e98414355726ff9ad4800aac7b3f matches rendered and inspected source. Formal blob 5018966b0d0a4534b22ccfc68f249af0c131879f. No Agda/Lean kernel, no Lean synchronization, no continuous Wilson integration, no CI/master/merge, no subagents. Both Clay flags false.
