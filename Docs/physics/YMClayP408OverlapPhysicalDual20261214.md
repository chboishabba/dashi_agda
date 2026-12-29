# TG140 — actual staggered overlap dual and its two-pin residual

14 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry #1589 9eed348d9c5bc61c70234a01fc13cfd13749aa1e, 728 commits, mergeable on inspection. Continue [TG139 GB1–5](YMClayP408GeometricBidiCut20261214.md), [TG116 WT7–11](YMClayP408WeightedBC5Transport20261214.md), [TG68/BC5](YMClayP408RetainedBridgeAmplification20261210.md), [TG138 PS1–12](YMClayP408PinnedSlab20261214.md) and the original P.408/SY2 reverse-solve. Reuse original JMD antipodal directional and shared-neutral geometry at their stated scope. Wilson DOI 10.1103/PhysRevD.10.2445; Lüscher DOI 10.1007/BF01614090; classical Markov bridge disintegration, conditional adjoints and Hilbert spectral calculus are prior mathematics. New DASHI deduction is the literal overlapping-window realization of the physical dual with a common-period two-pin cost and an explicit projected residual certificate. Preserve JMD, donor, meta-introspector and reviewer provenance. No new compulsory criterion.

## OD1. Exact forward extension and backward acquisition on one period

Work on the original strictly positive symmetric transfer kernel K of BC5/TG68, at finite cutoff, with b even, L=u+2b+v for slice marks, L including the literal insertion width for general admitted path marks, L>b. Let the original period be 2L and Z=Tr K^(2L). All K^k here denote kernels with the original reference measure dm. The two window pairs S_-=(X_0,X_L), S_+=(X_b,X_(L+b)) have common law pi_L(dxdy)=K^L(x,y)^2 dm²/Z. Their overlap S_*=(X_b,X_L) has the DIFFERENT law

    pi_*(dzdy)=K^(L-b)(z,y) K^(L+b)(z,y) dm²/Z.           (OD1)

Both factors arise from the literal periodic arcs. No shorter-period partition or independent normalization. For any real or complex g in L²(pi_*), define left and right extensions A,B by

    Ag(x,y) = int K^b(x,z) K^(L-b)(z,y) g(z,y) dm(z)/K^L(x,y),
    Bg(x,y) = int K^(L-b)(x,z) K^b(z,y) g(x,z) dm(z)/K^L(x,y).

These are conditional expectations of the inner endpoints of the original bridge. By stationarity and conditional Jensen each is a contraction L²(pi_*) -> L²(pi_L). Direct multiplication of the densities gives their actual adjoints

    A*f(z,y) = int K^b(x,z) K^L(x,y) f(x,y) dm(x)/K^(L+b)(z,y),
    B*f(z,y) = int K^L(z,w) K^b(y,w) f(z,w) dm(w)/K^(L+b)(z,y).

Thus A*f and B*f are precisely E[f(S_-)|S_*], E[f(S_+)|S_*]. The complementary long arc, not an independent redraw, supplies the denominator. No independence of the two outer variables conditional on S_* is assumed. No small-time or derivative approximation enters. Both adjoints preserve constants.

## OD2. Weld to the existing physical dual

Use W_L: X -> sqrt(Z) X/K^L, the actual BC5 endpoint isometry, with f=W_L X=f_V and D=||f||²=D_j. For g in L²(pi_*) set z_g=K^(L-b) g/sqrt(Z), a Hilbert–Schmidt kernel at finite cutoff whenever the ratio K^(L-b)/K^(L+b) is bounded (true for strictly positive continuous finite-cutoff kernels on the compact admitted endpoint space). Equivalently use bounded g and finite approximation if needed. Write physical L_op z=K^b z, R_op z=z K^b, C=(L_op-R_op)/(L_op+R_op) as in WT7. Direct multiplication yields

    W_L (L_op-R_op) z_g=(A-B)g,
    W_L (L_op+R_op) z_g=(A+B)g.                         (OD2)

In particular ||(L_op+R_op) z_g|| <= 2 ||g||_pi*. This is the correct physical dual cost, with no inversion of C, no volume-dependent derivative factor and no separate shorter normalization.

Define the actual two-pin residual r=(A*-B*)f=E[f(S_-)-f(S_+)|S_*]. For any geometric subinformation G of S_*, let g_G=E[r|G] under pi_* (including the trivial choice G=full overlap). The original dual pairing is exactly

    <X,(L_op-R_op) z_(g_G)> = <r,g_G>_pi* = ||g_G||².    (OD3)

It is nonnegative without estimating individual relative-angle or endpoint-score signs. WT9 and ||A+B||<=2 give, on D>0,

    Q_phys >= ||g_G||²/(4D),    E_j >= ||g_G||².          (OD4)

The zero test costs nothing and yields no information. Thus a uniform lower bound ||g_G||²>=delta_G D along the actual hypothetical slow witness would immediately complete its exclusion. The full overlap version is an alternative sufficient lower estimate, not asserted necessary for every physical gap because the contraction cost bound need not be sharp. The exact dual with cost ||(A+B)g|| and full g recovers WT9 at finite cutoff by density of bounded g in the HS chart (strictly positive continuous finite-cutoff kernels); uniform geometric acquisition is not proved by this density. Slow witnesses force every such projected residual to be small, by OD4. Conversely one cannot infer a positive lower from mere availability of G, loop parity, or local inverse bounds.

## OD3. Concrete geometric test and parity

For equal u,v and literal self-adjoint real slice H, the full first-contrast f is antisymmetric under endpoint swap (X kernel is skew). By symmetry of K, A*f(y,z)=-B*f(z,y) and B*f(y,z)=-A*f(z,y); the overlap residual r is symmetric. It descends to unordered endpoint pairs, with no loss in this restricted case. For unequal pads, the swap exchanges u,v and signs; keep the pair of padded orientations rather than imposing the symmetry on one. Complex/general H use the original reflected adjoint and direct sum when required.

A concrete geometric choice G is generated by the actual invariant four/six-loop inventory at both overlap pins and their admitted gauge-invariant relative transport readouts when available as functions of the endpoints. Use both pins; any extra hidden path data require an actual lifted conditional test followed by projection back onto S_* before OD2. With equal pads one may use swap-invariant joint functions; do not replace joint readout by independent marginal unordered lists. The adjacent-square six-loop trace splits as h_6=h_P h_Q/2-2 pvec dot qvec, with common-root transport as in TG139. Opposed probes recover the latter quadratic scalar, but its conditional projection is taken under pi_*, not the metric-frame counting measure. The exact projected test g_G is now specified on the original two-ended carrier; its physical cost and sign are supplied by OD2–4. The missing estimate is its visibility relative to D, not its sign or an independent score Gram. No proof that this inventory captures the entire late residual. The original low-heat B0 or direct BC5 alternatives can still bypass it.

## OD4. A direct exact preimage is not a bounded-cost certificate

The literal central mark gives another useful forward/backward check. Define z_0=-K^(u+b/2) H K^(v+b/2)/sqrt(Z), with the same width/mark admission as X. Then (L_op-R_op) z_0=X exactly. For slice H it corresponds to minus the actual conditional central mark in the shorter bridge. The sum transport has squared norm M0²=||(L_op+R_op) z_0||². On D>0, WT9 and WT8 imply

    D <= M0²,     E_j M0² >= 4 D².                        (OD5)

The first inequality also follows from |L_op-R_op|<=L_op+R_op by joint spectral calculus. In particular along any slow witness E_j/D tending to zero, M0²/D must diverge. Even though the literal preimage is perfectly geometrical, it is not a bounded-cost dual. The same warning applies to any exact preimage. This directly identifies why simply transporting one local mark or taking a physical inverse cannot finish the bidi solve. Need to prove witness-relative visibility with controlled sum transport, such as OD3/4, or a different original physical exclusion. No claim that actual Wilson transfer admits the arbitrarily slow finite-matrix controls.

## OD5. Remaining edge and checks

Forward edge: original transfer, common overlap law, left/right conditional extensions and geometric projected test are supplied on BC5's admitted carrier. Requirements: a common positive lower bound on its squared two-pin response relative to D on the chosen slow-witness subsequence, or another bounded-cost physical test/direct original P.408 route. Backward: SY2 yields E/D <= (1-v)^2/v+o(1) for positive slow spectral witness and OD4 forces the same upper bound on ||g_G||²/D. To attack the remaining lower estimate, compute the coupled actual complementary-arc conditional difference in OD1 for the four/six-loop and retained relative transport tests, preserving both outer pads and common normalization. PS1 pin derivatives alone are insufficient because they are not the finite extension. Neither replacing f(S_-) by the unprojected interior mark inside a conditional tower nor identifying the complementary arc with independent pin redraw is justified. No new compulsory observer, no physical gap proof. B2/L5 OPEN; source/all-group, TG94 same-H scope, A0/C/G1 and independent acceptance unchanged.

Local OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 timeout 90s python scripts/check_ym_overlap_dual.py: 3,082 exact rational assertions PASS, executed Git blob 7dd608d77bc8e75333f7455e0fedfd8f64a56706. Strictly positive finite rational transfer controls with unequal/equal padding, original two arc normalizations, adjoints, geometric projection, central preimage, and slow-ratio cost checks. These do not integrate continuous Wilson equilibrium or establish a physical estimate. No Lean/Agda kernel replay, manual CI or master mutation. Both Clay flags false.
