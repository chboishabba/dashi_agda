# P.24 — exact separator refresh ascent and growing-period relative spectral test

7 December 2026. Johl Brown / DASHI, distinct JMD/meta-introspector provenance retained. Entry #1557 513dec774c79e915e8f83e1ef5a94161a8d83617; base/master c67d5d0e; #1536 4a6e4cca, #1444 9e51dfa5, #1567 a4634e15 (changed-file inventory), #1291 e637a9a2, #1573 6ea8bb49. Reopened P.18, P.22, P.23 and existing total covariance/Schur owners; targeted default-branch search. Do not imply exhaustive transitive audit of all PRs. Use original periodic Wilson Gibbs law on the actual donor calendar, not the stationary law or an alternate Yang–Mills theory. BBLR (Deep Bhattacharjee, Ushashi Bhattacharya, James Montgomery Lockwood, Tristan Romanov), *One Cube Estimate Implies the Yang–Mills Mass Gap*, v7 4 Nov 2026, Definition 99, Proposition 109, Theorems 100–101,114, https://hexagonmath.org/2610.00341v7; joint split and BP criterion prior art. Conditional factorization of Gibbs graphical models, orthogonal ANOVA/Hoeffding decomposition and conditional expectation are standard mathematics. The original-coordinate separator-closure refresh comparison, telescoping geometric budget and positive growing-period test below are the DASHI cross-weld in this source. No claim to originality of general block-dynamics comparison, nor to external theorem acceptance.

## 1. Change the geometry, not the Wilson measure

P.23 stationary normalized pair-tail estimate is still open on thin/mixed extensive fibres. Do not require this simultaneously with a successful periodic BP route. P.22's F/X/D conditions concern a particular averaged map and prescribed update geometry. A different retained readout admits an actual exact solution of the auxiliary conditional fibre and exterior information problem.

On the literal finite periodic link lattice, retain a set S of ORIGINAL positive-link coordinates. Write its complement as disjoint nonempty blocks B_i with the property that no original interaction factor contains variables from two different B_i. Let N_i subset S be all retained neighbours appearing in factors incident on B_i. The retained readout C is the complete raw S projection (equivariant under original gauge action, not a claimed gauge-invariant minimal holonomy readout). Keep all separator links and spectators. At fixed retained s the original normalized Gibbs conditional law is the product of block laws nu_{i,s|N_i}. Integrating out all B_i gives the actual retained marginal with factors

    Z_i(s|N_i)=int prod_{rows touching B_i} W_row(s,u_i) dH_i(u_i).

Rows entirely in S retained once; no shared action rows between blocks; all normalized Haar factors and original positive Wilson weights retained. This equality is exact for arbitrary finite beta, rough/flat configurations and every compact group with the actual positive Gibbs density. Gauge action on the selected coordinates is a product of left/right translations, so the conditional projections are equivariant under the original site gauge action; gauge-invariant tests remain gauge-invariant. No division by group orbit volume, gradient gap, or choice of local center well is needed. Gauge redundancy on S is not removed or assigned a physical excitation.

Existence on the original donor's generally non-dyadic tori: use positive link BASE coordinates as in BBLR. In each periodic axis retain at least one base layer between consecutive intervals of eliminated bases, including the wrap seam; retain all four outgoing link coordinates at a retained base. The Cartesian products of remaining intervals are B_i (all four outgoing coordinates). An original plaquette uses bases x, x+e_i, x+e_j and therefore cannot touch two distinct eliminated boxes, since their intervals are separated by a base layer. Period lengths need not be divisible by a chosen block size; shorten the final interval, preserving the separator. This is not the free internal-edge cube of P.21. All crossing plaquette rows explicitly go into their actual B_i or retained-only factors. For later exact marginal factors, thicken the separator to at least the actual factor range so no factor meets two eliminated blocks; this may increase retained complexity and is not an assumed arbitrarily cheap RG map.

## 2. Close the refresh region under its eliminated components

Use an original BBLR base cube V_x of n cells in each dimension on the periodic torus, n <= side. Write P_V for conditional projection onto outside V and Q for conditional projection onto S. For a given V define

    I_V={i:B_i subset V},
    K_V={s in S intersect V : every B_i with s in N_i belongs to I_V},
    U_V=K_V union union_(i in I_V) B_i subset V.

Let X=conditional projection outside U_V, H=conditional projection outside U_V plus S, G=conditional projection onto S minus K_V. Then X<=H, Q<=H and G<=X,Q as subspace inclusions. For every retained p=Qp,

    X p = G p.                                             (P.78)

Proof: given all S, the outside eliminated observations belong to blocks not in I_V. Their conditional product density depends only on neighbours outside K_V by its definition, even if a not-contained block is partially inside V (we keep that whole block outside U_V). Hence the outside eliminated observations are conditionally independent of the updated retained coordinates given S minus K_V. Disintegration gives (P.78), not a worst-boundary small variation bound. No claim that this holds with the unmodified exterior of V or for the averaged holonomy map in P.22.

Write f=p+r, p=Qf, r=(I-Q)f. The original cube conditional variance dominates the subrefresh conditional variance because U_V subset V. Pythagoras for X<=H gives the joint split

    ||f-P_V f||² >= ||f-X f||²
        = ||f-H f||² + ||(H-X)f||².

A=H-X is an orthogonal projection and Ap=p-Gp is retained. Thus <Ar,Ap>=<r,Ap>=0, also for complex f, giving

    ||f-P_V f||² >= ||f-H f||² + ||p-Gp||².               (P.79)

This is the P.22 actual joint split with exact zero exterior leakage and zero mixed frame term on these closure-compatible subrefreshes; no square-summability estimates necessary for this chart. The comparison loses only geometric refresh incidence, not a product of mixing constants. It is NOT a proof of the originally specified BBLR straight-path-map X/D hypotheses or P.23 physical low-band visibility.

## 3. Actual cutoff-independent fibre constant and multiscale ascent

Suppose each eliminated block has base support in an enclosing nonaliased periodic box of side <=h, and every base in a block lies within sup-distance h of each retained neighbour in N_i (choose h one larger than maximum original interval side if needed). Require 1<=h and 2h<n. Given S, the conditional product law has exact orthogonal ANOVA decomposition into terms indexed by subsets of the eliminated components, with empty term Qf. The projection H for V integrates precisely the components in I_V, so its residual variance is the sum of squared conditional ANOVA terms having a nonempty intersection with I_V. Every nonempty term contains at least one component, and every component is wholly contained in at least (n-h+1)^4 cube translates. The count is obtained from the enclosing box, one interval of n-h+1 eligible origins per coordinate; no independence of cube translates asserted. Integrating over S and summing proves

    n^-4 sum_V ||f-H_V f||² >= ((n-h+1)/n)^4 ||(I-Q)f||². (P.80)

All components, including all bad fields, are refreshed as complete conditional blocks. Even a rare normalized center well in a block has its correct conditional variance; no gradient escape estimate or probability-only suppression. Components touching an updated retained coordinate are included in full. Thin/mixed information on the actual separator is retained, not dropped. This pays an actual uniform conditional fibre constant for this geometry.

If s in S has base in the h-eroded cube of side n-2h, every block incident on it is contained in V. Hence its coordinate belongs to K_V. The G variance in (P.79) therefore dominates the retained conditional variance for refresh of the eroded cube on S. For the actual marginal mu_S define E_m^S using rate m^-4 over all original lattice cube origins, updating only retained coordinates inside the cube (empty refresh contributes zero). This is auxiliary cube dynamics on the marginal, not physical transfer and not the ordinary Wilson action of a rescaled lattice. Combining (P.79–80) yields

    E_n^mu(f) >= ((n-h+1)/n)^4 ||f-Qf||²
                  + ((n-2h)/n)^4 E_(n-2h)^{mu_S}(Qf).   (P.81)

For example choose h<=n/8 with n>=8, giving coarse coefficient >=(3/4)^4 and fibre coefficient >=(7/8)^4. Conditional projection on the literal separator, including arbitrary exterior and all group sectors, is the actual source producer of the two terms. It is possible in a single step to eliminate interiors of boxes of a fixed positive fraction of the desired physical cube size. Do not assert the marginal dimension is bounded at that physical scale: its retained interfaces may have order a^-3 coordinates per cell, and their induced interaction is not necessarily weak or Wilson form.

Nested version: on each actual marginal choose a new literal retained subset S_{j+1} subset S_j with certified factor separators of range h_j and cube side n_{j+1}=n_j-2h_j>0 measured in original base coordinates. Let f_j=E[f|S_j], f_0=f. Repeated (P.81) telescopes:

    E_(n_0)(f) >= (n_J/n_0)^4
         [sum_(j<J) ||f_j-f_(j+1)||² + E_(n_J)^{mu_{S_J}}(f_J)]. (P.82)

Indeed the jth fibre coefficient is ((n_j-h_j+1)/n_0)^4 >= (n_J/n_0)^4; all coarse coefficients telescope. The variance tower is exact. Therefore if the surviving retained law has E_(n_J) >= w_* Var for its gauge-invariant tests, then

    BP(n_0, (n_J/n_0)^4 min(1,w_*)).                      (P.83)

A bounded total erosion sum h_j/n_0 with positive final ratio suffices, without accumulation of exterior leakage. The nested geometry must actually be realizable at each stage of the generated factor graph; the one-stage original construction above is explicit, the existence of an arbitrary dimension-reducing nested tower at bounded erosion is NOT asserted. This alternative is useful if actual retained separator interactions can be solved. On a massless model the final retained margin cannot be assumed positive; the exact comparison would otherwise contradict the massless obstruction. On the Wilson trajectory the actual retained IR margin remains unknown. For fixed physical n_0 a and n_J a bounded below and common w_*>0 this would pay P.22's periodic auxiliary BP, not directly the selected mass gap.

## 4. Direct ordered-periodic exclusion at growing separation, no volume-uniform marked prefactor needed

Reuse the literal P.18 same-period positive measure mu_(a,p,b) for a calibrated reflected word b at fixed reference padding, physical period p and actual shift h_phys=k_a a>0 (use an admitted aligned increment or its proved limit). At every finite admitted index j with both blank arcs positive, c_j=int x^j dmu. For j,j+1,j+2 admitted define

    D2_j=c_j-2c_(j+1)+c_(j+2)
        = int x^j (1-x)^2 dmu >=0.                        (P.84)

No positivity of the first finite periodic decrement is required and x>1 terms do not cancel the positive-energy signal. The same expression is the reflected covariance of the translated difference of the word, using F minus its shift by k_a on each reflected side; arrange both shifts to increase their separation by k_a, and keep all intra-word supports distinct. The linear-combination pairings are not simultaneous overlapping insertions. For any compact bump phi supported on [q,s] subset (0,1) with q=exp(-h_phys m), at finite mesh (use fixed q and aligned shift),

    int phi(x)(1-x)dmu <= ||phi||_infty q^(-j)/(1-s) D2_j. (P.85)

This is positivity and x^j>=q^j, 1-x>=1-s on the support. Choose j=j(p) with h_phys j(p)/p -> xi in (0,1/2) so both blank arcs including the two increments and marked intervals fit for all sufficiently fine mesh at each p. At fixed p this j is fixed for the inner limit. If an actual bound on this ONE growing-separation second decrement satisfies

    limsup_(a->0 at fixed p) D2_(j(p)) <= exp(-gamma_G p+o(p))

with gamma_G>0 common across the dense marked family (sublinear prefactor may depend on fixed word and test width), then P.85 proves P.45 for every m<gamma_G/xi. Take the donor's prescribed period extraction next, and if needed the point-smear width limit last. No convergence of growing-j moments to continuum moments is assumed or used. P.18 only needs its known FIXED moment convergence to identify the positive continuum spectral measure. This avoids the need for a finite-volume ground-state removal or stationary limit exchange on this route. It kills the phase plateau without demanding mixture purity. At fixed physical test width establish the common exponent, then use the width-after-period limit on fixed moment pairings as P.18; no uniform width prefactor necessary for the interval exclusion. This is a sufficient all-phase route via existing phase-continuity/density P.3, stronger than a selected-only proof.

Consequent weakening of the P.22 marked transport task: given actual uniform fixed-physical periodic BP(n,w) and P.66, it suffices to produce L2 representatives of the translated-difference words on time slabs of bounded physical duration, with their centered Euclidean L2 norms after inner limsup growing at most subexponentially in physical period p. No spatial compact-support localization is required: support may occupy the entire spatial torus. The normalized count A of cubes meeting such a slab is O(p^3) for n a bounded above and below; similarly B. At j(p) separation, k_chain in P.66 is proportional to p, so its polynomial A B k_chain factor is subexponential. Then P.84–85 pay the ordered selected spectral exclusion if these representative covariances equal the original differences, or are approximated with error smaller than the required exponential bound at j(p). Exact finite conditional projection onto the two boundaries of a short slab gives a representative and preserves its pairings with a disjoint exterior mark; two disjoint slabs allow both replacements. Its Euclidean norm is NOT automatically bounded by the reviewed OS reflected norm. A half-period reflection split proves a norm identity on its antipodal pair of cuts, but two disjoint short slab representatives do not follow from that identity. The actual required temporally localized norm or direct growing-period signed bound remains open. Do not use bare polynomial-in-1/a P.42 as a subexponential-in-p bound after taking the mesh limit. Thus P.84–85 remove the spatial collar/volume-uniformity demand, not the real normalized mark theorem or retained physical BP.

## 5. External cross-check and precise remaining P0

Rechecked BBLR v7 and *Lattice Yang–Mills at Weak Coupling*, posted 20 Nov 2026, doi:10.20944/preprints202611.1282.v2, Bhattacharjee, Bhattacharya, Lockwood, Romanov, Ikailo John Sessford and Sanjeevan Singha Roy (CC BY 4.0), conclusion p.143 and Appendix L pp.190–191. Their order-of-limits and weak-coupling thermal/score hypotheses are explicitly unproved. Appendix L's slice-wise spatial flow preserves reflection positivity under the stated support hypotheses, but not by itself continuum convergence or normalized spectral retention; it is a possible temporally localized mark candidate only if matched to our actual donor dense words. Do not import new flowed actor by fiat. The v3 SU(2) single-volume thermal criterion (24/26 Nov) remains a conditional separate route. No new external theorem imported beyond previously attributed BBLR split and finite-speed criterion.

Actual P0 on the separator route: (1) derive a strict positive fixed-physical retained cube margin on the explicit induced separator law, including all interactions, winding/neutral modes and retained interface DOF, or further exact compatible decimation with bounded total erosion; (2) actual temporally localized normalized marked comparison or direct growing-period second decrement; (3) use P.84–85 with P.18/P.3 on the same selected actor. This is not a demand to separately solve stationary P.23 thin/mixed overlap; that remains an alternate route. The eliminated conditional fibre and exterior leakage problem is paid exactly for the particular closure-compatible periodic separator geometry, rather than by assuming a positive gap. A/C reviewed donor retained, same witness OPE replay/native correspondence and trust separate; actual all-group positive physical mass remains open.

## 6. Execution and scope

Local OPENBLAS_NUM_THREADS=1 timeout 90s python scripts/check_ym_separator_exact_refresh.py: 98336 exact assertions PASS, git hash-object 6e5f71a8e49a0c8e88f02aa635d75f739606e2ee. Three exact nonproduct periodic 6-site finite-spin laws with singleton eliminated components test actual conditional expectations, joint split, coarse closure and fibre; 4D original face-base seam separator incidence, telescoping width comparisons, positive finite moment measures including x>1 and plateau. These are finite controls, not a continuous Wilson calculation, generated separator mixing estimate, normalized mark bound, Agda/Lean replay or Clay proof. Existing BalabanP33EffectiveSchurGapStepExact extended with rational split and signed moment proof bodies; no new postulates or kernel claim. No CI, master change or merge. Both Clay flags false.
