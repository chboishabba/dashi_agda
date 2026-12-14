# Smooth transverse / horizontal score weld: gauge cancellation and nonnested readouts

15 December 2026. Johl Brown / DASHI, ChatGPT-assisted.
Entry #1589 cd5dc3d0b0b95bfb46a08265d658c0d32d0b6b72.
Actual source owners: TG185 FT1–7 (blob 89aa2a6174ed5a619b69e2471b0e5103105c42bf),
P.82 (1437b1ee71a0558c8f86c4f9501738a05d8f722d),
P.83 (62c4c492b9ce65ef7de7fd40b05ad26933d3f998),
P.84 P.372–375, WholeCut §§26.1,56.1–3, mean-scheme transport
(YMClayWholeCutMeanSchemeTransport20261203.md §2), FP1–5,
RP1–6, SPG1–5, TG177/TG143/P.408. Wilson DOI 10.1103/PhysRevD.10.2445,
Bałaban and FT1–7 background-field provenance retained. Standard
orthogonal projection parallel transport (Kato), differential of
matrix exponential, Haar divergence, conditional expectation and
variance decomposition. New DASHI synthesis: explicit moving transverse
frame cancellation on the actual fine Wilson action and nonnested
coarse-readout payment for the sign score. No new compulsory criterion.
Retain donor/JMD/reviewer and SourceAttributionPolicy scopes.

## SH1. Actual geometric tangent, including the moving frame

At a homogeneous periodic SU2 background B in FT1 write D=D_B on
the nonzero spatial Fourier sector, J=D*D and P=I-D J^-1 D*.
D is injective on this sector near identity. Let B(t) be a smooth
homogeneous path. A dot denotes its actual derivative, not a
normalized P.84 translation parameter. Choose a parallel frame along
this ONE path by Y'= [P',P]Y with PY=Y. This skew-adjoint transport
preserves the transverse norm and keeps PY=Y; in fact
P P' P=0 from differentiating P²=P. Differentiating D*Y=0, with
Y' in im D, gives exactly

   Y'= -D J^-1 D'^*Y = D eta, eta=-J^-1 D'^*Y.       (SH1)

This is an admissible frame choice on FT1's local chart, not a
global path-independent frame or a claim of vanishing curvature
of the transverse bundle. It is odd and linear in Y. The field
Y contains every admitted nonconstant spatial mode.

At gauge coordinate zero the literal link is U_e=exp(Y_e) B_e.
Fixed nonzero gauge coordinates merely transform its tangent
covariantly; the action is invariant. Write b_e=B'_e B_e^-1
and E_Y Z=int_0^1 Ad_exp(sY) Z ds (left trivialization U' U^-1).
The actual fine tangent is

   v_e=Ad_exp(Y_e) b_e+ E_(Y_e)(D_B eta)_e.

Use D_B eta=eta_tail-Ad_B eta_head. The original gauge tangent at
the actual field is D_U eta=eta_tail-Ad_exp(Y_e) Ad_B eta_head.
Subtract it, since the original Wilson action is exactly invariant:

   v_e-(D_U eta)_e = b_e + c_e,
   c_e=(Ad_exp(Y_e)-I)b_e
       +(E_(Y_e)-I)eta_tail
       +(Ad_exp(Y_e)-E_(Y_e))Ad_B eta_head.          (SH2)

In particular no bare D_B eta contribution remains in the action
derivative. For quaternion Lie norm, ||ad_Y||<=2|Y|.
By integrating orthogonal adjoint rotations,
||Ad_exp Y-I||<=2|Y|, ||E_Y-I||<=|Y|,
||Ad_exp Y-E_Y||<=|Y|. Thus pointwise

   |c_e|<= |Y_e|(2|b_e|+|eta_tail|+|eta_head|).

The frame-motion action error vanishes to first order in the
tangent at Y=0 and its eta part is quadratic in Y. The b term is
linear in Y; do not classify the entire score discrepancy as
quadratic. For the complete Wilson action S_W including beta,
X_FT S_W=d S_W[b+c]. This is exact off flat in the admitted chart.
The gauge cancellation concerns the action, not automatically
the divergence/Jacobian or a non-gauge-invariant mark.

## SH2. Actual Jacobian and flow score difference

Use the same original fine Haar volume omega on an overlap of
the two coordinate systems. FT1 has coordinates (C,Y,gauge eta0)
and chart volume density j_FT relative to product coordinate
volumes (choose Lebesgue base coordinates locally). Let X_FT be
the pushforward of the C-direction at fixed parallel Y coefficients
and fixed gauge coordinates. The ordinary change-of-variables
identity gives d_C log j_FT=div_omega X_FT. It follows by
differentiating the determinant or Lie derivative of omega.
If using base Haar rather than local Lebesgue subtract the base
reference divergence; it is constant on that fibre. Fixed
coordinate cutoff independent of the C direction has zero direct
derivative; a moving cutoff must be included. A symmetric fixed
cutoff or a chart event on the actual law can be used for the
orbit pairing below; it is not dropped from the integrated law.

P.82–84 use the complete compact chart Q_J,V with density
exp(-S_W(U)) j_J relative to product Haar, and admitted compensated
tree-fixed flow X_H. This flow preserves the chart reference,
so its actual score A=X_H(S_W-log j_J) equals
X_H S_W-div_omega X_H after pushforward to the common fine
coordinates. Include independent tree Haar factors if comparing
before gauge quotient; all statements use the same full carrier.
For the FT score B=X_FT S_W-div_omega X_FT, on the overlap exactly

 B-A = (X_FT-X_H) S_W-div_omega(X_FT-X_H).            (SH3)

An extra reference base term or moving cutoff term, if used,
must be restored. Choose the same direction/parameter by an
actual source derivative; (SH3) is not a proof that X_FT induces
the compatible P.82 retained flow. In the action part SH2 may
replace X_FT by b+c; the divergence of the omitted gauge
direction cannot be dropped unless its field-dependent
coefficients and gauge-volume contribution are justified.
The Gaussian reference in FP1 is even, so its log derivative
has no odd part in the parallel coordinates with symmetric cutoff.
Thus the odd part of B is exactly D_C R_o on this local chart
(up to the explicit cutoff convention), including full j_FT.

## SH3. Non-nested fields: exact statistical correction

Let Q denote the actual P.84 compact retained field on the
original law and O the TG185 chart sign-orbit information.
They are distinct. Work on one original probability space
(or add an independent uniform variable for a soft chart weight).
Choose O to contain the chart indicator, identify pairs only
in the admitted symmetric component, and retain the complete
configuration off it. No chart-only renormalization. Extend
B=A off the chart; then the outside contribution to its
conditional sign variance is zero. Assume square integrability
of the extended scores at the stated finite-cutoff scope.

With A actual P.84 score, a=A-E[A|Q], m=E[A|Q], e=B-A,
and P_O conditional expectation, the exact identity is

 (I-P_O)B=(I-P_O)a+(I-P_O)m+(I-P_O)e.                (SH4)

For any p>=1, conditional Minkowski followed by L^(2p)
Minkowski and conditional Jensen yields

 ||Var(B|O)||_p^(1/2)
 <= ||a||_(2p) + ||Var(m|O)||_p^(1/2)
                 + ||Var(e|O)||_p^(1/2).             (SH5)

The first inequality uses Var(a|O)<=E[a²|O], no factor 2.
P.372 bounds the first term at fixed admitted J by
C_(J,p) g (1+log(1/g))^4 ||k|| for its actual normalized k.
The two remaining terms are respectively the retained-readout
mismatch and the tangent/divergence mismatch. In a two-sheet
orbit each is exactly the harmonic-weighted squared odd
difference; the covariance bound is on the entire coherent score.
All linear combinations admit the same Gram construction; for
cross directions use conditional Cauchy. A signed O-measurable
weight costs its L^(p') norm times the conditional covariance
bound. For weights not O-measurable use actual conditional
expectation of the weight or the full signed moving-mark formula
as appropriate, not a replacement independent weight.

A second exact statement uses Q join O:
 E Var(A|O)=E Var(A|Q join O)
             +E Var(E[A|Q join O]|O).
The first term <=E Var(A|Q) by nesting, with no relation assumed
between Q and O. If Q is already sign-sensitive so Q join O
distinguishes both sheets, the first term is zero, not a proof
that the whole variance is zero. SPG1's nested-field argument
applies only when Q subset O. P.84 has a globally smooth
block-averaged retained carrier with all relative degrees and
rough fallback (WholeCut §26.1). TG185's homogeneous Fourier
base is not that readout. Equality of its orbit pairs in Q or
a bound on the retained predictor difference must be acquired.

## SH4. Physical normalization and low momentum obstruction

At identity, on the spatially nonconstant sector, the smallest
singular value of the fine gauge difference is 2 sin(pi/L).
At a static background B_i=exp(C_i/(2L)) with |C| small,
||D_B-D_0||<= const |C|/L by adjoint Lipschitz and unitarity,
so sigma_min(D_B)>=c/L. For a static homogeneous direction
dot C, ||D'||<=const |dot C|/L. Thus (SH1) yields
||Y'||_2<=C|dot C| ||Y||_2 and
||eta||_2<=C L |dot C| ||Y||_2. These are finite Fourier
operator bounds on the stated small-background chart (bounded
aspect); the latter grows with the spatial size. No exponential
localized inverse of the full fine gauge difference is imported
from P.84's fixed-J RELATIVE H with its positive floor.
P.84 does not invert this full long-wave gauge operator.

The physical homogeneous tangent at identity has b_i=dot C_i/(2L)
on L^3 N spatial links per direction, hence exactly

 ||b||_2²=(N L/4)|dot C|²=(r L²/4)|dot C|².

In units of a raw fine normalized generator g k, g=beta^-1/2,
||k||²=beta r L² |dot C|²/4. A g² coefficient-norm bound
on this raw fine direction would therefore cost order L²,
even before the logarithms. This is an audit of the fine
normalization, NOT an identification of P.84's actual compact
coarse k with b/g. At fixed J a coarse direction correspondence
must supply its own norm and at physical growing J its own
constants. The fine Fourier direction does not satisfy a
bounded-normalized-k premise simply because the continuum
background C is bounded. The normalized physical reflected
denominator D_j also remains distinct from raw variance.

At flat identity a nonzero fine spatial transverse mode can
change a local coarse path average: use a direction-i fine
link perturbation depending sinusoidally only on a different
axis j. It is divergence-free and has zero global spatial
mean. In the linear dyadic average of the 16 transported
length-two paths (mean-scheme transport §2), the connector
variations in axis j vanish for this direction, and the
coarse direction-i derivative samples the mean of two
neighboring transverse phases, with nonzero multiplier
(1+exp(2 pi i/L))/2 for first spatial frequency. The path
length supplies factor 2; it does not kill that mode.
Choose L even >=4. On the regular mean chart at identity
the derivative of either mean is the arithmetic mean of the
linear holonomy variations. Therefore the literal first-step
coarse readout is not even in the sign of that fast mode in
a neighborhood of identity. This shows why one cannot insert
Q_1 subset O by merely invoking translation invariance.
It does not assert all higher-depth readouts distinguish
every sign or a quantitative lower bound on the retained
predictor mismatch.

## SH5. BIDI disposition

Forward: actual fine TG185 moving-frame tangent -> exact gauge
cancellation SH2 -> common fine action/divergence score SH3.
Shared: P.84 conditional centered score term, plus the explicitly
identified nonnested readout and geometric residual SH5 on the
original sign orbit. Backward: same signed physical Gram and
TG143/P.408. A physical-scale uniform bound must pay both
residuals, global chart complement and direct/moving-mark
terms on the actual physical calendar. The smooth-shell affinity
inventory of SPG3 remains an alternative for sign reaction,
not automatically implied by SH1–5. Strict reserve, global
collective radial and nonconstant dynamics and B2/L5 remain
OPEN. Both Clay flags false. No group promotion, no new terminal.

## SH6. Evidence

Available JS runtime: scripts/check_ym_smooth_horizontal_score_weld.js,
8892 checks passed (includes 8 floating cosine diagnostics and
8 elementary size identities; remaining finite rational/integer
checks). Committed blob 9667b144b44de76f20d569cb723144da365dc7c9
fetched byte-identical. Non-nested finite conditional fields and
score residual decomposition, exact rank-one parallel projector
algebra, elementary Fourier averaging controls. These are not
a full lattice transverse Jacobian calculation or continuous
Wilson integration. Lean source only; no kernel, CI, master
mutation or independent acceptance.
