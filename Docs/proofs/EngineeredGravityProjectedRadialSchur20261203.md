# W56 — Orbit-projected gravitational mixed radial Schur lower bound (3 Dec 2026)

Scope: conditional W51 neutral classical equilibria, time-symmetric spherical canonical perturbations, finite scalar trial subspace and arbitrary accessible kinetic directions subject to the analytic kinetic coercivity premise. Not full radial scalar coercivity, dynamical or nonspherical stability, nonlinear prepared current continuation, or physical admission. Recovered W55 actual head 46b5d334c244f45e3f9c2d188eb309bd60c70c9d and proof blob 210b6645c540359d56b877d1fab6379e6cfb5547, W55 kinetic checker edaa2ead162d51f685c060f562c67ef1d800d9bc and orbit checker 499967db61edce8978203e6af6ff9ebae4fd99fa source bodies. Exact W51 dependency reconstructed locally and verified Git blob a54aab98eed1f9846d35e37d8d9f5d557468dc58. Targeted audit only. Prior art: Hadzic and Rein, radial Einstein–Vlasov coercivity, https://arxiv.org/abs/1205.6198; Hadzic, Lin, Rein, https://doi.org/10.1007/s00205-021-01647-2. Those theorems do not prove the coupled KK scalar result.

## 1. Exact mixed-block elimination

In W50 canonical radial formula use v=d/C (d is total even distribution perturbation), kinetic norm int r²/sqrt(F) int C v² d³p dr; all angular factors 4pi divided out. W=N/sqrt(F). Put a=m_KK m_KK'/e, b=p_r²/(2e), A2=int f0(e²-p_r²)²/(4e³)d³p, J=int f0 a(1-p_r²/e²)d³p. Here prime on mass denotes q derivative. The mass-constrained perturbation u=delta F/F splits as u_d+U_eta, with
u_d(r)=-[int_0^r s² W(s) int d e d³p ds]/[r F W],
U_eta(r)=-[int_0^r s² W((S+V')eta+F q' eta') ds]/[r F W].
The linearized constraint and adjoint weight are W50/W55 identities. The density second variation follows by expanding e1=a eta+b u in rho2=f0(e2+u e1-u² e/4)+2d(e1+u e/2) under the momentum integral. Thus, relative to the fixed-metric form, the extra integrand at weight r²W is
u int d (e+p_r²/e) d³p + u T_eta - A2 u²,
T_eta=J eta+2F q' eta'.
The kinetic-only block A obeys W55 sufficient inequality A>=a0 I with a0=1-alpha-beta. The pure scalar block G includes the W55 fixed-metric direct field and particle terms plus int r²W(U_eta T_eta-A2 U_eta²)dr. Cross terms can be collected using the Volterra adjoint. In the kinetic Hilbert space the mixed Riesz field B_eta is
B_eta=N[a eta + U_eta(e+p_r²/e)/2 - (e/2) int_r^infty (s/F(s))(T_eta(s)-2A2(s)U_eta(s)) ds].
For compact scalar perturbations and finite matter support this adjoint integral is finite and terminates beyond both supports. The exact quadratic form is Q(v,eta)=<v,A v>+2<v,B_eta>+G[eta]. No metric-independent projection substituted into A.

For closed accessible kinetic subspace S=closure ran D, assume analytic kinetic bound a0>0 and the form domains needed for the variational inverse. The compressed A_S=P_S A|_S yields exact Schur minimum G-<P_S B_eta,A_S^-1 P_S B_eta>. If Pi0 projects orthogonally onto the closed E,L invariant subspace of ker D, then ||P_S B_eta||²<=||B_eta||²-||Pi0 B_eta||². Consequently the sufficient lower bound
inf_S Q >= G-(||B_eta||²-||Pi0 B_eta||²)/a0
holds for each scalar direction, with no finite kinetic basis or equality of projection and transport range required. Conditional positivity of this bound gives positivity on the joint space S times the chosen scalar space; for full scalar coercivity one must control the complement and quantitative norm. It does not require actual existence of the minimizer as a smooth generator.

## 2. Executed numerical evaluation

scripts/check_engineered_gravity_w56_radial_schur.py executed locally with OPENBLAS_NUM_THREADS=1 timeout 90 python, exit 0. Exact Git blob 05bea7c5a8e5c88abb48e2439c10f5c617b09f81 matched remote, W51 dependency exact blob independently matched. Four background BVPs n=3,4, f=.1,mu=.2,qe=.001, L=50,eps=5e-6,tol=1e-8,64 momentum nodes. Scalar shapes exp[-(r/s)^2](1-r²/36)^3, s=.4,.8,1.6 on eps<=r<=6, zero beyond 6. Comparison norm int r² W(F eta'^2+mu² eta²). Separate interior/exterior grids (1001,2001 nodes per interval), 24x12 local momentum quadrature held fixed, orbit quadrature E,L² 16²/32² and turning-point radial nodes 32/64. Evaluate A lower coefficient from W55 formula, G and mixed Gram K via local momentum measure, Pi0 mixed Gram P via conditional orbit averages; independently compare mixed Gram K_orbit to K. Cubic splines interpolate U_eta and adjoint tail. Four cases (n,grid,a0, relative K measure mismatch, minimum projected lower-form Ritz value):
3,1001,.9517112722268523,1.2164925448346413e-9,.45281094
3,2001,.9517113006460519,2.2225824328341663e-10,.45281096
4,1001,.952039896314315,1.2079643320558202e-9,.45296251
4,2001,.9520399245404599,2.2377787234783903e-10,.45296253.
Fine projected lower-form eigenvalues n=3 [.45281096,.97208619,1.01486690]; n=4 [.45296253,.97209004,1.01483668]. Unprojected sufficient lower-form minima -2.85701768 and -2.85588899; negativity of these lower bounds is NOT proof of an unrestricted negative direction. Both projected sampled matrices positive, max grid/quadrature eigenvalue change below 1e-4 asserted. These are numerical evaluations of an analytic sufficient bound, not certified lower bounds on exact background or full scalar space. W55's fixed-metric results remain a separate comparison. No interval arithmetic, central/asymptotic enclosure, local momentum-quadrature refinement, scalar-basis complement control, or proof of single allowed radial interval for every orbit. Outer mass perturbation can persist beyond r=6, but scalar variation and local density second-order source vanish there in this time-symmetric radial model. Adjoint weight of exact background includes propagation.

## 3. P0 closure

Next certify a0 and control the scalar trial complement using the projected nonlocal kernel, then attach general momentum constraints and nonspherical metric variations. W54 stationary prepared family and accessible magnetic obstruction remain distinct; this radial test does not construct a new current branch. W42 pressure-supported kinetic source, actual augmented spectrum and mode kinetics, common invariant receiver and preparation/work remain open; no new results claimed in these independent lanes. No CI or formal kernel acceptance. All twelve programmes and 36 terminal obligations retained; no physical promotion.
