# W69 — actual two-mode centered radial residual certificate (4 Dec 2026)

Scope: inherited W59/W62/W64/W65/W66 time-symmetric, charge-even radial energy-Casimir form on the two matched neutral mathematical backgrounds. No nonspherical/dynamical, prepared current, actual augmented KK spectrum/rates, detector, or physical admission claim. No formal kernel or GitHub CI.

## Source and matching replay
At entry PR #1547 head f142eae9c3e733230760a6e42231a329479b45f3. Reconstructed exact W63 integer interval donor Git blob 08b233a5321ce2832710059a7a927ade21081a14 and W65 variational donor 4aab6207754c760ae8b36055698c459544adb47e locally; both hashes matched the connector. Local extracted observer/checkpoint wrapper calls W65.run(mode,2400,Q('.001115'),observe=...,require_match=True). Both 90-second processes completed all 2400 cells with observed exit 0. New outward summaries mode 3/4: contraction <=.426572/.426613, centered self-map budget <=.000798292/.000797083 <.001115, F>=.9997728/.9997736, A>=.9997936/.9997937, t<=.049218/.049393, a0>=.9514603/.9517906. These are new replay results, conditional on W59/W62/W64. The same fixed-point estimate b/(1-kappa), using outward center .000322665/.000321410, gives radii <.000563/.000561; no new trajectory inferred from that further shrink.

## Actual residual integration and cancellation
Local extracted W67 cell/tail, W68 cutoff moments, fit and covariance proof (not a byte-identical full checkout) completed both 2400-cell direct passes. Both returned UNKNOWN, with Frobenius uncertainty amplitude upper .65246571/.65245020, despite finite midpoint evidence. Freeze the same exact integer fit coefficients at denominator 10^12; do not refit for the centered run.

For d=delta/D, l=L0/L*, let P=L^T diag(d^i l^j) C for the frozen numerator C and exact rational LDL factor of the common momentum Gram. At interval midpoints d0,l0, form P0, Pd, Pl by signed contraction before multiplying by the two shared scale errors. On the nonnegative rectangle, the absolute second-order Taylor remainder for monomial d^i l^j is bounded by
i(i-1)/2 dmax^(i-2) lmax^j rd^2 + ij dmax^(i-1) lmax^(j-1) rd rl + j(j-1)/2 dmax^i lmax^(j-2) rl^2,
omitting terms with zero prefactors. Contract these nonnegative bounds against |L^T| and |C|. The signed center term L^T(B-diag(d0^i l0^j)C) retains the W68 numerator cancellation. Then apply the same nonnegative sqrt(weight D_LDL) row factors and exact outward quantization. No orbit/model change and no sampled spectrum acceptance.

Fast interval product outward-compresses each input endpoint to a separate integer divisor, with midpoint/radius magnitudes <=2^27 and inner dimension <=25. Four integer products bound p +/- e by 100*2^54 <2^63, so int64 arithmetic is exact on that path; rescale with Python integers and outward division. Independent local exact controls: 256 signed 2x2 endpoint products and 9 centered (d-l)^2 samples contained, cancellation width <.01; source-level selftest integrated into W68. Floating normal equations and Cholesky only propose a frozen rational fit and congruence. Updated existing W68 script (no new production solver) at 78cec9ed27dc72c89a0905d0e6232e106da8870c; exact retained-congruence threshold at 76f255162fb415974168315250d2f12f90a19141. The integrated committed script has not itself been byte-identically replayed; extracted arithmetic and byte-identical W63/W65 donors were executed.

## Both actual positive certificates
Each centered run initially timed out at 90 seconds (exit 124), with exact checkpoints at 2200/2100 cells respectively; identical extracted commands resumed and completed 2400/2400, both exit 0. Separate exact receipt verifier checked positive z, symmetric nonnegative H, d_i z_i >= (Hz)_i, and all entries of integer C^T B C, with strictly positive diagonal-dominance margins. Both z vectors are all ones. Here Qscale=10^8, M5=640 I+11^T, B=(4Qscale/5)^2 M5-5(G+diag(d)). The complete actual mode 3/4 margins are respectively 40999699532049074727423478600603685 and 40999697201952961981724009004268225. Thus both actual projected residual Gram matrices satisfy R<=.64 M_delta, conditional on the inherited physical/mathematical premises and local enclosure provenance. Centered uncertainty amplitude upper .01712989/.01713079, about 38.09x smaller than direct interval route.

Reuse the same congruences, checking positive integer margin for smaller rational amplitude t/Qscale. Mode 3: t=78780420, margin 13279164338833366124145466385; mode 4: t=78783597, margin 1895501311948638562412918428. These checked thresholds imply common R<= (78783597/10^8)^2 M_delta; no optimality claim. The pre-existing .117 W66 joint floor now follows. Moreover use the full block norm directly: b^2=(78783597/10^8)^2+.027^2, a=.95, g=.89. With lambda=.131,
(a-lambda)(g-lambda)-b^2 = 2064843741591/10^16 >0,
a-lambda,g-lambda>0. Hence Q_rad >= .131 (||v_kin||^2+||y||_mu^2) by the scalar 2x2 block comparison, and Schur floor g-b^2/a > .2358794. Exact Fraction arithmetic checked. .132 is not paid by these bounds. W58 stronger .37/.15 remains separate.

## Artifact identity (local extracted replay)
SHA-256, mode 3/4:
- tubes.json: 7d7133addd9d98a199172db81d60486cb2abbc266f1bf50e51bdef50707c9dc5 / e84bf6a7fe5231e9dda33863eb8696e53e7142420e20e59963395c2eefd0cb44
- fit.json: 676cbf6f852453a1274a651d3e62578d6b0842ba03438d92013f0be67abd4e81 / d5c04c07759919e01ad51290df1ac17ee28503393f81a0a214fd8facc6c37cc6
- direct UNKNOWN certificate.json: 33d987d368ec45bfece806c923177b8f3d1593fd1479a6de01f1571f0d91f914 / e425a92b4ebbd1ae9a99feaef143f62a5f721a7fa1242cf0edfc4a6eaae47504
- centered.json: 662b656a94e0dccef4ea2340f7091dd1b7d6c6157d69d8ab93146f9f313c80f4 / 2e2ab6ac4d3b7a443dfce142952c52865ec216cd43bc8def681639dbbb99d47c

Raw arrays are local replay artifacts, not asserted to be committed or independently authenticated by these hashes. This note records executed results and the proof boundary; the integrated W68/W69 producer still needs a byte-identical end-to-end replay if that stricter acceptance is required.

## Next controlling weld
Recover W54/W55/W56/W59 nonspherical Hamiltonian, full charge-even l=2 Einstein-scalar-kinetic constrained inverse and Casimir-preserving current, with actual same-source geometry. Do not promote radial time-symmetric coercivity to nonlinear stability. Retain all twelve programmes and 36 obligations, including actual augmentation spectrum/rates, prepared family and receiver/work.
