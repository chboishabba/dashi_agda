# P.51 — arbitrary-period separated marked time difference and reverse physical rate test

7 December 2026. Johl Brown / DASHI source-specific synthesis and research direction; preserve distinct JMD, meta-introspector and reviewed donor provenance, classical Wilson/Lüscher/Bałaban transfer and thermal spectral mathematics. Entry #1557 0dcf9c7fed22bb99936ee87ad84f50359804fa9a; read [P.50](YMClayTerminalPeriodicFrequencyCut20261207.md), especially P.214, and the [selected actor plan](../roadmaps/YMClaySelectedActorCompletionPlan20261207.md). The P.51 tranche is distinct from terminal marked equation P.45. No change of measure, actor, cutoff order or physical calibration. No new formal postulate. The actual interacting exponential rate remains open.

## P.216 — two separated placements suffice

Take the original positive transfer P, S=P tensor P, D=A tensor P^f-P^f tensor A, Z=Tr S^L, and the same P.29 C_D(r)=Tr(S^(L-2f-r) D S^r D*)/(2Z). Define C(t)=C_D(t-f), K(t)=(C(t)+C(L-t))/2 for f<t<L-f. Both blank arcs strictly positive. No coincident mark. Let d be any positive integer with f<t<t+d<L-f and 2t+d<L. No requirement d divides L, and d need not exceed f: the two experiments at t and t+d are separate traces, not simultaneous additional insertions.

For each unequal positive eigenvalue pair lambda_i>lambda_j>0 of S, put q=lambda_j/lambda_i, Delta=-log(q)/a, s=ad and
    A_ij=lambda_i^L (|D_ij|^2+|D_ji|^2)/(4Z (lambda_i lambda_j)^f).
The unordered contribution to K(t) is A_ij(q^t+q^(L-t)). Equal-eigenvalue terms are static; zero eigenvalues contribute zero because both blank arcs are strictly positive. Subtracting gives the actual original time-difference response
    J_d(t)=K(t)-K(t+d)
          =sum A_ij q^t (1-q^d)(1-q^(L-2t-d)) >=0.       (216.1)
Both factors are nonnegative, strictly positive for each unequal positive pair. For infinite spectra, truncate increasing finite spectral subsets, use positivity and absolute convergence of both actual separated traces at each admitted placement, then pass to the limit. The proof requires no cyclic Fourier completion, synthetic period, inverse power of S or coincident Euclidean L2 norm.

## P.217 — uniform finite-band detector on the actual selected calendar

Let t0<=t be another admitted reference before the midpoint, and let the physical period p=La, T=a(t-t0). For the positive relative-energy band delta<=Delta<=m with delta>0, let M_[delta,m](t0) be the sum of both actual directed C(t0) contributions restricted to the band (a single direction is bounded by the same expression). Since t0<=L/2, M<=2 sum_band A_ij q^t0. Equation (216.1) yields
    M_[delta,m](t0) <=
       2 exp(m T) J_d(t) /
       [(1-exp(-delta s))(1-exp(-delta (p-2at-s)))].       (217.1)
This is a finite cutoff inequality, not a decay assumption. All calibration factors must be included in D and hence in J and M. In particular it keeps high-high transitions and nonselfadjoint separated words.

At fixed physical word width and reference separation t0 a -> tau0, choose d by ordinary rounding so ad -> s>0 and t by rounding so a(t-t0)->T for each fixed T>=0. On every sufficiently fine mesh of every sufficiently large actual period the blank arcs and midpoint inequalities hold, without a divisibility condition. With the prescribed mesh-first, period-next order, define R_D(T)=limsup_p limsup_a J_d(t). If for every actual selected calibrated word there is a finite word-dependent B_D and common m_G>0 with
    R_D(T) <= B_D exp(-m_G T) for every T>=0,
then for 0<delta<=m<m_G the ordered limsup of M is zero by (217.1) and T->infinity LAST. The remaining original P.45 test uses its actual reference and normalization; a nonnegative compactly supported bump in the positive subgap ratio range is bounded by the corresponding band. Existing dense-word, vacuum and selected limit identifications still must be checked. No claim of zero-energy exclusion or continuum noncollapse from this inequality alone.

## P.218 — reverse test, near-static caveat and finite-period contraction

For one pair, on admitted t>=t0,
    J_pair(t) <= q^(t-t0) J_pair(t0),
since q^(L-2t-d) increases as t increases, so the mirror factor decreases. If the pair energy is at least m, this is <= exp(-m T) J_pair(t0). Split pairs into (0,epsilon), [epsilon,m] and (m,infinity). For the first part J_pair(t)<= (1-exp(-epsilon s)) A_ij q^t0; for the middle J_pair(t)<=A_ij q^t0; for the last use the contraction. Therefore
    J_d(t) <= (1-exp(-epsilon s)) K(t0)
              + K_[epsilon,m](t0) + exp(-m T) J_d(t0).   (218.1)
Here K_band is symmetrized restricted trace, and equal-energy static contributions cancel from J. Since K_band is at most the average of the two directed restricted traces, either use their sum or apply the band criterion at both orientations. If the calibrated separated reference K(t0) has finite ordered limsup B_D and all compact positive bands below m_G vanish on the selected calendar, apply (218.1) first at each fixed T, then epsilon->0 and m->m_G from below. This gives R_D(T)<=B_D exp(-m_G T). Thus the direct rate criterion is equivalent to compact-band exclusion under the extra separated-reference boundedness hypothesis. No uniform coincidence norm is involved. Without a reference bound, a growing near-zero mass can survive the small factor 1-exp(-epsilon s), and the converse cannot be inferred.

Do not infer a common decay rate from one early ratio or a finite number of comparisons. A mixture with weight 1/10000 at transfer ratio 0.9 and weight 1 at ratio 0.2 has first ratio below 1/4 but ratio at step 20 above 4/5. Finite-period mirror suppression also becomes artificially strong near the midpoint. Neither is an interacting Wilson counterexample; both are controls against an invalid proof of a lower spectral threshold.

## P.219 — source and implementation boundaries

The time-difference route closes the divisibility/stride restriction of P.214 for this alternative positive receiver. It does not prove the P.50 coherent Stieltjes radius or supply an interacting physical rate. P.213 fixed-depth removed covariance applies to elementary normalized Fourier profiles under its original calibration, not automatically to separated general words. To finish through P.51, derive a uniform-in-physical-time exponential upper for the surviving calibrated original J using the original signed connected hierarchy (or an equivalent strict physical margin), with a common mass over the selected dense word family. A fixed-depth halo whose constants depend on depth is not such an estimate. Keep physical noncollapse and continuum existence, positivity, and vacuum identifications as their own obligations.

[Exact regression](../../scripts/check_ym_periodic_time_difference.py): local 48,184 exact assertions PASS; expected git blob c5631b3ca713f0bc6f1b4523800d9f3c6e58e52c. Rational factorization and nonnegativity, strict blank arcs, nondivisible periods, actual doubled finite transfer with complex nonselfadjoint A and zero/equal eigenvalues, band upper, reverse split and early-rate negative control. [Agda scalar proof](../../DASHI/Physics/YangMills/YMClayPeriodicTimeDifferenceExact.agda) uses existing rational ring and nonnegative scaling owners; source written, kernel not run. [Visual proof generator](../../scripts/visualize_ym_periodic_time_difference.py) illustrates 17-step nondivisible geometry and long-period scalar decays; rendered and inspected locally. The plotted curves are analytical comparators, not measured Wilson data. Local Python/SymPy only; no continuous Wilson integration, independent analytical review, CI, kernel, master mutation, merge or Clay promotion.


## P.220 — dense signed removed covariance at positive physical separation

Reopened actual [all-depth averaged fibre §§27.2,36.3–36.4](YMClayAllDepthOrthogonalGeneratedWholeCut20261204.md) at the current branch. The donor already states fixed-depth removed conditional covariance decay at separated physical placements; P.50 consumes the local halo to bound its full four-dimensional row. The new specialization is a uniform dense spatial bilinear comparison with an explicit separation exponent and its use in P.51. It is not a new halo proof.

On an admitted fixed periodic depth J write X_{x,o,t}=beta s(P_{x,o,t}) for actual normalized original spatial plaquette marks. The source halo for these marks gives
    E|Cov(X_{x,o,t}, X_{y,o',t'} | Q_J)|
       <= C_J beta² exp(-c_J d((x,t),(y,t'))).
Use the literal fine-torus graph distance after changing fixed-J constants as in P.213. A finite plaquette/stencil displacement can be absorbed in C_J. With periodic time distance rho=min(|t-t'|,L-|t-t'|), the fine-lattice Manhattan distance splits as rho+d_spatial(x,y). If an equivalent chart metric is used, decrease c_J by its fixed-depth comparison factor. Consequently each spatial row and column of the integrated absolute conditional covariance matrix between the two slices has sum bounded by
    R_J(rho)=C'_J beta² exp(-c'_J rho).               (220.1)
Indeed the sum over shortest spatial representatives is at most the finite orientation count times ((1+exp(-c'_J))/(1-exp(-c'_J)))³, independent of the spatial side lengths and support sizes.

For any deterministic signed/complex spatial profiles u,v (zero extend on their slices), let B_u(t)=sum u_{x,o} X_{x,o,t}, and similarly B_v. The elementary Schur argument applies without positive entries: for a nonnegative envelope M_{ij}, Cauchy–Schwarz with measure M_{ij} yields
    (sum M_{ij}|u_i||v_j|)^2
       <= (sum M_{ij}|u_i|²)(sum M_{ij}|v_j|²)
       <= R_J² ||u||² ||v||².
Therefore
    E|Cov(B_u(t),B_v(t') | Q_J)|
       <= R_J(rho) ||u||_2 ||v||_2.                  (220.2)
Hermitian covariance uses conjugation on one profile. This is an annealed bound at the original isotropic law, not a supremum over retained Q or a bound on the retained covariance. No positivity of the conditional off-diagonal matrix is needed.

At each of the four actual placements in the symmetrized P.51 difference for a real elementary slice mark with ||u||_2=1, use total covariance:
    Cov(B_t,B_t') = E Cov(B_t,B_t'|Q_J)
                      + Cov(E[B_t|Q_J],E[B_t'|Q_J]).
This does not require Q_J invariant under time translation. Calibrate by z_a; at fixed physical placement with shortest physical separation >=tau_*>0, the difference of the full J_d and its retained conditional-mean counterpart is bounded by 2 C'_J |z_a|² beta² exp(-c'_J tau_*/a), allowing a fixed rounding margin in tau_*. Hence it vanishes for each fixed placement on the logarithmic bare calendar whenever a log(1+|z_a|² beta²)->0. This includes every fixed polynomial physical calibration, even ones for which P.213's sufficient condition a |z_a|² log^4(beta)->0 fails. The limit is taken mesh first at fixed p,T,J, then period, and only then T->infinity. The retained difference need not itself be positive at finite cutoff; full J_d is positive by P.216. This transfer does not assume full coincident L2 bounds or deduce one.

The actual fixed-depth halo is still an analytical input on its admitted chart. P.220 is for dense signed elementary spatial marks. A general separated word needs its actual conditional mark geometry and calibrated local-product bounds; do not identify it with this elementary sum. The common exponential upper on the surviving retained conditional means remains the interacting P0 producer. Fixed-depth removal is now compatible with polynomial physical calibrations at separated positions, not merely small elementary frequency calibration. No bound uniform at physical blocking depth follows.

[Separated halo exact regression](../../scripts/check_ym_separated_halo.py): 1,344 exact assertions PASS, git blob b08e792c0d212aaa35f32168d470e7bfff0f66b8. Arbitrarily signed rational kernels on finite 3D periodic spatial grids, exact row/column majorants, complex rational profiles and Schur inequality. Comparator only, not continuous Wilson or analytic halo verification. Ordinary proof written; independent analytical and formal acceptance pending. Both Clay flags remain false.
