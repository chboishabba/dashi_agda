# P.22 — averaged fixed-physical-cube ingress, joint split and periodic support estimate

7 December 2026. Entry DASHI #1557 1b7d95d255bd0cbd09fc61818d03425080404372. Authorship and provenance: Deep Bhattacharjee, Ushashi Bhattacharya, James Montgomery Lockwood and Tristan Romanov (BBLR), *One Cube Estimate Implies the Yang–Mills Mass Gap*, 4 November 2026, v7, CC BY 4.0, https://hexagonmath.org/2610.00341v7; archived code v4.37.0, https://doi.org/10.5281/zenodo.23992883; repository moved from creelie/4Y-M to https://github.com/anaxia-research/4Y-M; pinned release commit 0dd5192d35e17002836d6b2eda9680e599c5e013. Read actual PDF pp.38–40, 56–57, 60–63, 88, 178 (printed page numbers); Definition 62, Lemma 63, Theorems 64, 66, 100–101, Proposition 109, Theorems 110, 114, Corollary 102 and 166 / Proposition 167 limitations. Read pinned YangMills/AveragedCondition.lean blob ca3fea2d79f3d6a10fb4dc916116c3fd65638dc6: finite geometry, SU(2) Fricke identity and arithmetic, not analytic Haar or transfer proof. No upstream code copied. Credit BBLR and the specific contributions stated in their provenance: Lockwood constrained cubes and metric composition, Romanov forest Hessian and research continuation, Bhattacharya proof checks and editing, Bhattacharjee project and main constructions, with their reported AI assistance. Bałaban, Wilson/Lüscher, conditional projection and finite-speed Markov chain comparison are prior art. The weighted loss optimization and physical-support finite-periodic weld below are new DASHI derivations by Johl Brown / DASHI (separate JMD provenance retained). No claim to originality of the BBLR split, BP or known abstract Hilbert inequalities. No external kernel replay or independent acceptance of the entire 385-page work.

## 1. Imported scope and original owner mapping

Use BBLR cube V_x = all positive links whose BASE points lie in x+[0,n)^4 (not the P.21 free-edge cube, which only includes links with both endpoints inside). For the literal original normalized periodic Wilson measure mu let P_x be conditional expectation on links outside V_x. Put

    E_n(f)=n^(-4) sum_x ||f-P_x f||².
    BP(n,w): E_n(f)>=w Var_mu(f) on gauge-invariant f.

This is an averaged auxiliary cube-refresh form, NOT the OS Hamiltonian or the stationary physical slab Dirichlet form. Every link lies in n^4 cubes on an admitted torus, and possible interacting cube neighbors number at most (2n+1)^4. BBLR Thm 64 proves finite-volume decay, Cor 65 passes to a torus limit, Thm 66 yields physical mass at least 16 w/(625 e² ell) if n_k a_k<=ell with common w>0, for torus limits taken at each cutoff before continuum, with the stated nontrivial continuum reconstruction. The all-group extension is discussed in their Thm 321 and Table III. Do not transport this result directly to the October donor's mesh-then-volume limit. The paper itself notes the missing finite-torus/time-extent alternative (p.88). Finite coarsest SU(2) torus results have a growing but bounded volume range; not H1 on every required torus and not all G. Bare strong coupling does not meet the weak-coupling tuning. BBLR distinguish local neutral-sector BP from global centre-charged obstructions; global BP sufficient here, not claimed necessary for selected Clay B.

Reuse DASHI YMClayPhysicalCubeDobrushinFromGibbsExact (fixed physical cube, stronger uniform row response, not BP); BalabanFiniteRGTotalCovarianceExact (actual disintegration and orthogonal variance); Core.CoarseFineRelativeFibreExact (complete reopening, no Markov-lumpability requirement); BalabanP33EffectiveSchurGapStepExact (existing signed scalar/Schur form); P.16 actual ordered periodic chart, calibrated mark and sparse moments; P.18 same-period positive relative spectral measure; P.20–21 stationary normalized low-band event control. Master and previous P.21 cross-PR audit retained. BBLR BP uses different link-base geometry than P.21: when transferring events use the explicit edge/plaquette collars, not equality of these boxes or their counts.

## 2. Whole-system joint split and new weighted exterior-loss bound

Use BBLR Def.99 and Thms 100–101: with actual local gauge-covariant map c, fine law mu' and coarse c_*mu', Q=E[.|c], fine exterior projection X_x=P_{F_x}, H_x=P_{F_x join sigma(c)}, and coarse exterior projection G_x onto coarse variables whose entire dependence avoids the fine resampling cube (as in Prop.109). All are orthogonal projections on the SAME fine L² law (coarse lifted), X_x<=H_x, Q<=H_x, G_x<=X_x,Q. Let p=Qf, r=f-p. Exact Pythagoras:

    E'=Phi+D, Phi=n'^(-4) sum_x ||f-H_x f||²,
    D=n'^(-4) sum_x ||(H_x-X_x)f||².                 (P.60)

This is BBLR Prop.109(i); on retained p the exact omitted exterior information is ||(X_x-G_x)p||², since G_x<=X_x. Preserve it rather than assume a Haar refinement at beta>0.

Use the BBLR Thm 114 hypotheses, expressed on the actual fine law:
(F) ||r||²<=C_F Phi;
(X) for retained g with G_x g=0, ||X_x g||<=rho ||g||;
(D) ||sum_x (I-Q)X_x g_x||²<=R sum_x ||(I-Q)X_x g_x||² for such g_x.
Assume rho<1. Set q=1-rho²>0, g_x=p-G_x p, S=sum_x ||g_x||², s=sum_x ||(H_x-X_x)g_x||². Since H_x g_x=g_x, s=sum(||g_x||²-||X_x g_x||²)>=q S. With A_x=H_x-X_x an orthogonal projection, A_x p=A_x g_x, because G_x p lies in both ranges. Hence

    sum <A_x f,A_x g_x> = s - sum <r,(I-Q)X_x g_x>.

For complex f take real part; Cauchy–Schwarz and (D),(X) bound the absolute cross term by rho sqrt(R S) ||r||. The direct-sum Cauchy–Schwarz then gives, when S>0,

    sqrt(D) >= (sqrt(q C) - eta sqrt(Phi/q))_+,
    C=S/n'^4, eta=rho sqrt(R C_F)/n'^2.            (P.61)

For S=0 the right side is zero. Derivation: sqrt(D) >= [sqrt(s) - rho sqrt(R S)||r||/sqrt(s)]_+/n'^2; substitute s>=qS and (F). This uses the exact joint form, not two independent estimates on E'. With 0<delta<1, for x,y>=0 one has (y-x)_+² >= (1-delta)y² -(1-delta)x²/delta: when y>=x the difference is (delta*y-x)²/delta, and when y<x the right side is nonpositive. Thus

    E' >= [1-(1-delta)eta²/(delta q)] Phi
           + (1-delta)q C.                          (P.62)

Rather than requiring rho²+eta<1 and paying a linear eta loss at each scale, choose delta=2eta²/(q+2eta²) for eta>0; eta=0 use (P.61) directly. Then

    E' >= Phi/2 + q²/(q+2eta²) C.                   (P.63)

Use actual support incidence C>= (bn/n')^4 E_c(p) for straight-path blocks (BBLR Prop.103 / Thm 110 counting; for other maps prove their own incidence, including halos). Thus the exact split is paid with C_A=2 C_F, C_B=(n'/(bn))^4 (q+2eta²)/q². For physical-size-preserving n'=bn and q uniformly bounded away from zero, the tower's coarse product is bounded if sum_j rho_j² and sum_j eta_j² bounded, since log C_B=-log q+log(1+2eta²/q). The fibre constant only needs uniform C_F, not a product of C_F. This is a sufficient squared-leakage budget, not a proof of (F),(X),(D) on tuned Wilson. If n' differs from bn, include the telescoping physical-size ratios; actual donor odd subdivisions require integer geometry and actual support incidence, not a forced dyadic calendar.

Reverse solve the actual remaining numerical producer: on the tuned family (F) = genuine conditional fibre form including thin/mixed defects, (X) = actual exterior information relative to retained readout (not probability of rare roots), (D) = localized frame bound on these signed leakage vectors, coarsest H1 = actual retained BP. P.16 annealed fixed-mark covariance alone does not give operator norm rho or R. P.21 event exclusion does not establish (F) or H1. The new loss target permits square summability in a suitable scale-dependent geometry; do not demand the stronger linear eta budget without need. No extra requirement to pay this BP route if direct P.3/P.45 or P.59 wins.

## 3. Direct periodic physical-support L² finite-speed comparison

Alternative to using BBLR Thm 66 with reversed limits. Work on any admitted finite periodic original Gibbs law and use rate n^-4 for each cube update. Generator L=n^-4 sum_x(I-P_x), semigroup K_t=exp(-tL), centered invariant subspace. If BP(n,w), ||K_t f0||₂<=exp(-wt)||f0||₂. No assertion K_t is physical time.

For two gauge-invariant L² functions f,g supported in finite link-base sets S_f,S_g, let A=|{x:V_x meets S_f}|/n^4, B similarly for g. If a base support fits in an r-side lattice box, A<=(r+n-1)^4/n^4 (periodic projection may only decrease the count). At fixed physical cube side bounded below and compact mark support this gives bounded A,B independent of lattice cutoff. Let q_n=(2+1/n)^4<=625/16. As in BBLR Lemma 63, take the first k-1 overlapping-cube neighborhoods of S_f so the restricted update evolution K^Y_t f depends on no link updated by any cube meeting S_g; choose k=floor((d+2)/n)-2>=1, d the minimum periodic sup distance of link bases. The same elementary adjacency geometry as Lemma 63/Thm 64 works with these base-point cubes. For small d use ordinary covariance Cauchy–Schwarz. No propagation of a field difference through arbitrary nonlocal interactions asserted; Gibbs plaquette locality is used.

Use independent Poisson schedules (per-cube rate n^-4); full and restricted sequences use the SAME clocks, restricted sequence replacing suppressed moves by identities. For a deterministic ordered schedule with no chronological dependency chain of length >=k from outside Y to the target support, the corresponding two conditional-expectation compositions applied to f coincide pointwise: read the sequence backwards from the support, extending it by the actual plaquette neighbors only when a cube hits the current support. The event of a possible chain depends on the clock schedule alone, not on the field. Each composition is an L² contraction on the same mu. Taking the Bochner average over schedules yields

    ||(K_t-K_t^Y)f||₂ <= 2||f||₂ p_t,
    p_t <= min(1,(A/q_n) sum_{m>=k}(q_n t)^m/m!).   (P.64)

Count the terminal cube choices n^4 A, each predecessor at most q_n n^4, and use the factorial moment integral t^m/m! times n^(-4m) for each specified ordered clock sequence; reversing time gives the same count, repeated cube indices allowed at distinct times. This is an L² version of the BBLR finite-speed comparison using schedule-only exceptional events. No sup norms or independence of field configurations. Center f and g first. Duhamel and self-adjointness give Cov(f,g)=<K_t f0,g0>+ integral_0^t <K_s f0,Lg0> ds. For cubes disjoint from S_g, (I-P_x)g0=0; on the remaining cubes K_s^Y f0 is exterior-measurable, so the restricted pairing vanishes. Since ||(I-P_x)g0||<=||g0||, obtain

    |Cov_mu(f,g)| <= ||f0||||g0|| [e^(-wt)+2 B integral_0^t p_s ds]. (P.65)

At t=k/(e² q_n), the elementary tail bound sum_{m>=k} z^m/m! <= e^z z^k/k! <= exp(-(1-e^-2)k) (z=k/e²) gives

    |Cov| <= ||f0||||g0|| [exp(-w k/(e² q_n))
                + 2 A B k/(e² q_n²) exp(-(1-e^-2)k)]. (P.66)

BBLR Thm64 already proves the finite-volume sup-norm version and its infinite-volume physical gap. Here (P.66) improves the prefactor to physical-support cube counts and actual centered L² norms. For fixed ell0<=na<=ell, common w>0, actual reflected word supports in compact physical boxes, and uniform centered Euclidean L² bounds on the calibrated words, this is a uniform physical exponential bound (with a polynomial separation prefactor absorbable into any smaller common exponent) directly on the donor's admitted periodic source. Take actual full mesh limit at fixed suitable period then its prescribed period extraction; for each fixed separation the periodic shortest arcs agree eventually and support sizes are unchanged by translation. The bound yields mixture-centered exponential covariance, hence P.1–P.3 same-actor spectral exclusion; use smooth separated positive-time tests and actual phasewise dense family, not an unproved point-lattice limit. It is stronger than plateau-free P.3 because it can force phase-mean constancy. If only signed connected estimates are available, retain the P.18/P.45 alternative.

CRITICAL missing input: actual donor positive-time word Euclidean L² on the finite periodic law (or a uniformly bounded L² replacement matching the dense reflected moments). P.42 only bounds the bare calibrated insertions polynomially in 1/a. Ordinary continuum separated moments do not bound f†f at overlapping arguments; neither OS reflected norm nor fixed-cutoff normalization equals Euclidean L². Therefore P.66 does NOT yet close the donor order-of-limits weld. Do not substitute the donor's reflected norm into P.66 without an actual time-padded comparison. One can instead prove a direct same-period signed reflected estimate or use BBLR torus-first theorem with actual source-order correspondence.

A useful reverse obstruction follows even from polynomial P.42: for R~beta² and na~a beta² shrinking, supposing uniform BP(n,w)>0 on the actual donor periodic sequence would make the P.66 exponent at every fixed positive separation beat all polynomial mark and support prefactors (A,B at worst polynomial in 1/a). The actual separated centered correlations would tend to zero, contradicting nonzero selected trace two-point if the uniform global BP bound held across the ordered family. Thus P.21's shrinking-box rare-event success cannot be turned into a common positive BP at that scale on the nontrivial tuned family. More generally a diverging w/(na log(1/a)) along the relevant limits leads to the same obstruction when n a shrinks and the polynomial bound holds, with the bounded geometric q_n and w<=4 (BBLR Thm64). Use fixed compact smears with actual positive separated trace in the selected donor, and P.1's mixture variance if invoking mixture noncollapse. This is a necessary scaling check, not a positive gap proof. If source mixture covariances all vanish, P.1 positivity would force the selected centered correlations to vanish by the actual continuity/full-support transfer, contrary to the reviewed trace. No direct inference of physical transfer eigenvalues from the auxiliary cube generator on finite tori.

## 4. P0 disposition

A reviewed donor retained. C reviewed same witness, OPE replay and native correspondence separate. B now has a well-attributed alternative physical-cube path:
H1 coarsest actual retained BP; H2 actual split via (F),(X),(D) with bounded C_F and square-summable rho,eta, actual geometry ratios; H3 original selected order via P.65–66 plus actual uniform physical Euclidean L² mark/replacement or an independently paid reflected comparison. These H labels here are BBLR-route inputs, not new terminal names or mandatory independent tasks. P.21 stationary physical low-band visibility and retained window remain separate; auxiliary BP cannot be identified with actual low-band visibility without a proof. Prefer the first successful original selected-family B route. Thin/mixed, actual retained physical margin and same-H transport remain genuine source gaps. For all compact simple G match group, action, real/complex normalization and the actual donor clock. No stronger all-phase conclusion required than selected B.

## 5. Acceptance

Local OPENBLAS_NUM_THREADS=1 timeout 90s Python Fraction script scripts/check_ym_cube_split_physical_support.py: 18242 exact finite assertions PASS; local git blob c1ccd029cc3a762f91b8b0b93d85b6ebaaf3fbf6. Controls: weighted positive-part bound and exact slack, conditional projections on three finite positive laws, split tower recurrence, periodic physical-support origin counts, finite range support propagation. Not a continuous Wilson calculation, Poisson comparison kernel replay, uniform tuned (F),(X),(D), BP, or continuum proof. Existing Schur Agda owner extended with scalar algebra and upward split body; no Agda or Lean binary available locally, no kernel/CI/merge. No external code copied or proof-level promotion. Both Clay flags remain false.
