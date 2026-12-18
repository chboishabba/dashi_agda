# TG111 — zero-mode retained wall score and uniform soft interior payment

13 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Initiated at TG109 30143a8b7866c0ad24fb2405465b209befaf52e0; committed on concurrent TG110 f737f1932a0dcfe3dec983c46e64c3c7f2bb294f, preserving its stronger matched-curvature results. User-directed actual zero-mode zeta/hyperfabric continuation. Reuse [P.408 spatial/replica square](YMClayTerminalFixedSmearUrsellCylinder20261208.md), [P.91 original base-wall factorization](YMClayTerminalGradientMidpointNestedSeparator20261207.md), [P.205–208 actual signed Ward and conditional variance](YMClayTerminalSignedPlaquetteSusceptibility20261207.md), [TG108](YMClayP408PerronFlux20261213.md), [TG109 IC1](YMClayP408InfraredConcentration20261213.md), [TG110 MC4–6](YMClayP408MatchedCurvature20261213.md), and P.299 joint-seam obstruction in YMClayTerminalPhysicalBoundaryInnovation20261208.md. Read original RHGRHIndexedZeroZetaPhaseResidualWeldExact (0ee6ef8452e6a8b9a1d14b118cd9584c2d5fe0c0), ZetaIrrationalFibreCommutingSquareBidiExact (d7da930fd05a3457b4b0968035ca4f448a3400f5), YMClayR445TimeKResidualHyperfabricExact (b41ce47ac40cdafd4f93e6e333e2d431fe3e3679), Clay369ResidualSufficiencyDichotomyExact (45f0e400680486b67970e84aec0ef34428a16450), and #1597 ZetaFaceReopeningExact (f7063e4f02f4eb3f0e9ef2f0ca6188c199d16c2d). Classical conditional expectation/projection, finite character orthogonality, conditional log partition derivatives, spectral calculus, Lüscher positive transfer (DOI 10.1007/BF01614090), Wilson (DOI 10.1103/PhysRevD.10.2445), Terras finite Fourier analysis (DOI 10.1017/CBO9780511626265). Preserve original donor/JMD and distinct source provenance. New deduction: soft spectral contact bound on the admitted Wilson slab; not a new Fourier theorem or identification of a finite phase model with the Wilson field.

## ZW1. Actual charged zero-mode square

On the original stationary history probability mu take three INDEPENDENT complete histories with the same source law. For q=1,2 and zeta a primitive third root, L_q F=3^(-1/2) sum_r zeta^(-qr) F(X_r). The norm squared is Var_mu(F), including complex marks: off-copy expectations are products of means and the coefficients sum to zero. Inner products polarize to centered covariances. A spatially invariant mark need not vanish in the charged replica sector.

For a retained sigma field W of one history, Q_W conditional expectation and Q_W^(3) conditional expectation onto the three independent copies of W, independence gives E[F(X_r)|W_0,W_1,W_2]=E[F|W](X_r). Hence

    Q_W^(3) L_q F = L_q Q_W F.

The same holds for every difference of nested conditional projections. The induced wall score, not just the eliminated fluctuation, is transported. If spatial-axis symmetry is also used take a rotation-complete bundle of wall inventories with their transported laws, or average over rotations/translations; one arbitrary fixed wall need not be invariant. Replica q is not physical spatial momentum. Unit phase, scalar zero, observed cancellation, gauge null and vacuum are distinct. No independent-cell approximation of the full history or common random wall shared by the replicas is assumed.

## ZW2. Full-space conditional innovation and physical soft bound

Use original normalized positive stationary transfer T=e^(-a H_a), central-slice isometry J into L2(mu). Work on original physical gauge-invariant central-slice space; J* is corresponding conditional expectation/projection. Retain the entire exterior of slab (-b,b), including complete physical slice at b, and any actual P.91 walls inside. Original raw gauge lifts in the disintegration are not additional physical degrees of freedom. Define

    A_W=J*(I-Q_W)J, B_W=J*Q_W J=I-A_W.

Conditional variance on W is at most that conditional on the single future physical slice at b. By stationarity, reversibility and original Markov/transfer identity that latter variance is ||f||²-||T^b f||². Consequently

    0 <= A_W <= I-T^(2b) <= I.                                  (ZW1)

For E>=0 let P_E=1_[0,E](H_a) and delta_E=1-exp(-2baE). Then P_E A_W P_E<=delta_E P_E, so ||P_E A_W^(1/2)||²=||P_E A_W P_E||<=delta_E. Thus

    ||P_E A_W f||² <= delta_E <f,A_W f>.                         (ZW2)
    X* A_W P_E A_W X <= delta_E X* A_W X                         (ZW3)

for any mark synthesis X. No inverse momentum, rate assumption or cell count occurs. The bound is on the full central Hilbert space, not a compressed transfer. In particular ||P_E A_W f||<=sqrt(delta_E)||f||. For nested history projections Q_0=I >= Q_1 >= ... >= Q_j retaining the same time boundary, sum the actual innovations BEFORE J*. Orthogonality gives sum_i ||(Q_i-Q_(i+1))J f||²=<f,A_W f> for final W. ZW2 applies to this sum; no factor in number of levels, no assumption that the reopened central-slice increments are orthogonal.

## ZW3. Uniform actual contact upper at all spatial coefficients including DC

Take normalized centered bare spatial plaquette marks X_p=beta(s_p-E s_p), all three orientations on the central slice as P.207. Use admitted stationary TG109 window gR^38<=1 and embedding sides >C R^7. Select P.91 spatial grid gaps at most ell extended through temporal slab. Retain all outgoing links based on a wall, both temporal ends and outside. Original Wilson finite-range Gibbs factorization makes open-cell interiors conditionally independent at this W, including seam gaps; this is direct original factorization even after exact marginalization. Each spatial marked face has free links in at most one cell; assign each such face once. Wall-only faces do not fluctuate conditionally. For arbitrary deterministic complex weights w,

    <X_w,A_W X_w> = sum_c E Var(X_(w,c)|W)
                 <= sum_c Var(X_(w,c)).

Each marked cell inventory lies in a translated radius-R patch for ell<=R/C and has at most C ell^3 faces. TG109 IC1 extends to joint orientations by the same exact-curl projection/Wick Schur upper and entrywise local degree-4 errors for fixed orientation pairs. Thus C_G(||w_c||²+R^-2 ||w_c||_1²) bounds each cell variance. Cauchy and disjoint assignment yield

    X* A_W X <= C_G (1+ell^3/R²) I.                             (ZW4)

Independent of spatial volume, slab width b and prior refinement count. For ell<=c R^(2/3), b=1, ZW3 gives

    X* A_W P_E A_W X <= 2 C'_G a E I.                           (ZW5)

This is an absolute O(aE) soft squared norm for the eliminated physical innovation of every unit coefficient, including k=0, without N/R². Multiplication by cutoff calibration z_a multiplies squared upper by |z_a|². No uniform calibrated word conclusion without this payment.

### Concurrent TG110 weld

Under the admitted MC1/MC4 conditions M=floor(beta^(1/16)), MC4 gives actual bounded covariance operator on an M-box for joint orientation marks, by its row sums of P_pq², M^-2 |P_pq| and M^-4. Repeat the same conditional-cell argument with ell<=cM: the contact cap is O(1), so ZW5 remains O(aE) on this larger cell size. Under MC6 embedding sides >1000 W0, W0=floor(M^(17/8)), its actual O(M^(1/2)) covariance upper on W0-boxes gives contact O(M^(1/2)) for ell<=c W0, hence soft upper O(aE M^(1/2)) for b=1. These are deductions from the concurrent analytical bounds, not new verification of them. For fixed physical E on logarithmic coupling calendar both vanish. MC6's separated exterior response is not applicable to a wall immediately adjacent to a mark; no transfer of its distant-exterior cap to the b=1 temporal seam is claimed.

### Two-sided contact after translation average

Take a finite conflict coloring of original spatial links (bounded degree; two links sharing a face conflict). For each color take its free central links, an independent set I. W is a subobservation of complete exterior of I, so P.206 gives lower conditional variance c_G sum_(p incident I)|w_p|². Average over colors: every face touching a free central link counted at least once. Average next over all spatial translations of the wall grid on stationary invariant law. Probability a plaquette base is not on a spatial wall >=1-sum_i(1/ell+1/n_i), as each axis has <=ceil(n_i/ell) planes, using the chosen regular grid with one seam remainder. At a non-wall base both outgoing spatial edges are free. For ell>=12 and admitted large n_i this is bounded below by a positive constant. For translation-averaged positive form Abar, ZW1 and upper cap hold, and

    c'_G I <= X* Abar X <= C'_G I                               (ZW6)

in either O(1) contact window above. Abar commutes with translations; averaging operators is not a new independent conditional law. Lower contact is not relative physical gap.

## ZW4. The surviving generated score is the central residual

For a real mark X_w introduce exact conditional tilted partition Z_W(t;W)=E[exp(t J X_w)|W]. At finite cutoff on the compact finite slab the mark is bounded. At t=0 the first log derivative is Q_W J X_w and the second is Var(J X_w|W). Retained-only terms must be included. Complex coefficients follow by polarization. Total covariance is exactly

    X*X = X*A_W X + (Q_W J X)*(Q_W J X).

At every nested wall level the added contact is squared norm of its actual conditional-score martingale difference, orthogonal in same history measure. No repeated generation of independent neutral covariance. Final wall term is covariance of complete induced source score, not bare wall plaquettes. Exact physical decomposition X=A_W X+B_W X implies

    | ||P_E X_w|| - ||P_E B_W X_w|| |
      <= sqrt(delta_E <X_w,A_W X_w>)
      <= sqrt(2 C'_G a E)||w||   (b=1, O(1) contact window).

Thus it is the induced wall score reopened by J*, not unprojected history variance, that remains to be bounded in physical soft norm. The retained score can contain the entire coherent infrared component. B_W includes prediction from temporal ends; one cannot drop those ends or equate B_W with conditional expectation onto central spatial walls alone. If Q_sp retains only central spatial walls, Q_sp<=Q_W, the missing joint-seam innovation Q_W-Q_sp must be retained and estimated on actual law. ZW1 does not bound it, as Q_sp lacks the temporal slice at b. This is consistent with P.299 and TG108 row-cost frontier. The common-slow-plus-fast TG109/TG110 covariance fixture illustrates the obstruction: removing independent fast fluctuations with bounded contact leaves the common mode in the retained carrier. Exact zeta lifting retains it as charged replica component with spatial phase unity; no inference it is zero energy or that it attenuates. Abstract inference countercontrol, not a Wilson counterexample.

## Verification and remaining P0

Local OPENBLAS_NUM_THREADS=1 timeout 90s Python scripts/check_ym_zero_wall_score.py: 14,435 exact rational/integer assertions PASS, Git blob 8391a4bf06474d3ea4b564c3955e3e7921676682 (script labels provisional TG110 before concurrent renumbering). Reversible product Markov fixtures (including eigenvalues 0 and 1), exact conditional projection/tower and soft form, rational Eisenstein replica norm/conditional commuting square, periodic wall translations and common-mode control. Local visualization 1-exp(-2aE) versus min(2aE,1) rendered and inspected. No full continuous Wilson integration, formal kernel replay, independent acceptance of inherited analytical estimates, CI invocation or merge. Lean scalar receiver source appended; compiler absent. Actual induced wall-score soft upper including temporal joint seam, fixed physical and zero-momentum collective response, full calibrated fixed-smear words and B2/L5 remain OPEN. Existing growing-cell/exceptional row, same-source and independent acceptance unchanged. TG109/TG110 paid regions preserved. No stationary/periodic order identification or new compulsory criterion; both Clay flags false.

### TG112 — all-time private-column correlation without temporal ends

[Analytical owner](YMClayP408AllTimeColumnSoft20261213.md). AC1–4 tensorize conditional L2 correlation of independent original Wilson columns, with both arcs on the original periodic source and no support/volume multiplier. On stationary source (1-eta_d) A_col<=I-T^d, full-space soft contact O(adE) for normalized bare marks including zero, without retained temporal ends on the stated subphysical coupling calendar. Actual interacting exterior mean, calibrated physical scale and common B2/L5 remain open; no generated colour iteration, new compulsory gate or stationary/periodic order identification. 81,372 exact + 6 numerical controls PASS; Lean scalar source only; both flags false.
