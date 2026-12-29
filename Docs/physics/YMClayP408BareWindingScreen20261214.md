# TG186 — uniform compact screening of bare winding histories

14 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry #1589
fe47d0a4f1dc24b1bce6ba0ff89fe18b40b49269. Reuse TG184 WC1–6,
TG185 FT1–7, TG177 OS1–5, BA91–94, TG143 and P.408.
Wilson DOI 10.1103/PhysRevD.10.2445. Conditional independent-edge
perimeter arguments are classical: see Rigorous perimeter law upper
bound on Wilson loops, Phys. Lett. B115 (1982) 145–147,
https://www.sciencedirect.com/science/article/pii/0370269382908152;
Sourav Chatterjee, A Probabilistic Mechanism for Quark Confinement,
DOI 10.1007/s00220-021-04086-y, perimeter-law proof. No confinement
criterion from those sources is assumed. Peter–Weyl and NIST DLMF
10.29,10.32 (https://dlmf.nist.gov/10.32.E2) for the Bessel integral
and recurrence. New DASHI application: full raw winding HISTORY
density and derivative screening and marked conditional response
on the actual periodic restoration law, not a new perimeter law,
not TG185's smooth homogeneous coordinate. Keep donor, reviewer,
JMD and SourceAttributionPolicy scopes.

## WS1. Actual independent inventory across the entire history

Use a periodic four-dimensional SU2 Wilson rectangle with all
extents >=2, spatial winding length L>=3 and N>=3 time slices.
Choose one straight winding loop at the same transverse coordinates
on every slice and its basepoint at the anchor endpoint (TG184).
Raw based holonomies are g_t. Based tree fixing preserves their
product because the gauge transformation equals I at the root.
No gauge fixing of the exterior is needed in the calculation.

Colour the time cycle properly by 0,1,2 (alternate 0,1 except
use 2 on the last slice when N is odd). At slice t select the
positively oriented links of its winding loop whose longitudinal
position is congruent to colour(t) modulo 3. Each slice has at
least floor(L/3) selected links. No plaquette contains two selected
links: spatial parallel edges are transversely displaced, and
temporal parallel edges at equal longitudinal positions have
different time colours. All remaining raw links form a complement
H. For bounded literal marks that use some selected links, delete
those links from the inventory; the conclusions below require at
least m selected links on EACH slice under consideration. One may
also use any subset of slices with the same construction.
No independence of H is claimed.

On the exact original Wilson law mu_s (temporal beta, spatial
0<=s<=beta) the selected links are conditionally independent given H.
For a selected link U its conditional density is the translated
central density p_k(U) proportional to exp(k Re U), 0<=k<=6 beta:
the sum of the six quaternion staples is a real quaternion,
whose norm is <=6 beta. Inversion and multiplication by fixed
unit quaternions preserve Haar; k=0 is uniform. Products of
selected variables and the fixed interspersed link factors give
the actual winding holonomies, conditionally independent across t.
This argument is uniform over H, with all original exterior
plaquettes retained in its true marginal.

## WS2. Uniform convolution smoothing, not fixed-box Laplace

The central SU2 convolution p_k has scalar on the dimension n+1
irrep c_n(k)=I_(n+1)(k)/I_1(k), n>=0, from the character formula
sin((n+1)theta)/sin(theta), Haar sin^2(theta) and Bessel recurrence.
For k>0, I_(nu+1)/I_nu is the average of z under
exp(k z)(1-z^2)^(nu-1/2) dz (integrate DLMF 10.32.2 by parts).
Thus 0<c_n<=c_1<1 for n>=1. For c_1=E_k z,
integration by parts gives k E_k(1-z^2)=3 E_k z.
If c_1>=1/2 then 1-c_1>=3/(4k); otherwise >=1/2.
Consequently the L2_0 convolution norm is at most

    r=1-1/[2(1+6 beta)].

Fixed left/right translates and inversions do not alter this
norm. The Haar ball theta<=min(1,k^(-1/2)) gives
sup p_k<=C(1+k)^(3/2), hence ||p_k||_2<=C(1+k)^(3/4).
For each fixed order d of invariant derivatives,
||D^d p_k||_2<=C_d(1+k)^(d+3/4), by differentiating the exponential.
The same bounds hold for translated kernels, uniformly in staples.

For m>=3 independent selected factors in a winding product, put
one endpoint in L2, the other endpoint in differentiated L2,
and the m-2 interior mean-zero convolution factors in operator
norm. Fixed interspersed factors act by unitary translations.
Subtract the constant 1; for d>0 its derivative vanishes.
Cauchy–Schwarz in convolution proves

    ||D^d (p_t(.|H)-1)||_infty
       <= C_d (1+6 beta)^(d+3/2) r^(m-2), d=0,1,2.     (WS1)

No constant grows with the shape of the exterior. This is a
derivative estimate on the normalized product density; not a
bound on each original plaquette force.

For an s derivative, each normalized selected density has
partial_s p=(B-E B)p, B the local spatial score with |B|<=6
in the trace convention, so its L1 norm is <=12, mean zero,
and its fixed-order invariant derivative L2 bound is of the
same polynomial order as above up to a constant. This avoids
differentiating a normalized staple direction at a zero staple.
Expand the derivative of the product into at most m terms;
each replaces at most one interior contraction by an L1 norm
or one endpoint by its differentiated L2 norm. Thus the bound
for partial_s D^d has the same form with an additional factor
C m and r^(m-3) instead of r^(m-2). If numbers of selected links
vary, use L in the prefactor and the minimum m in the exponent.
No uniform high derivative order or all-group extension asserted.

## WS3. Actual joint density and matched renormalized Hessian

Given H the g-history density is the product of p_t. Let epsilon
be a common WS1 bound for d<=2 and let epsilon_s denote the
corresponding restoration derivative bound. Product differentiation
gives uniform |p(g|H)-1| <= (1+epsilon)^N-1,
single-slice first and second derivatives <=epsilon(1+epsilon)^(N-1),
and distinct-slice mixed derivatives <=epsilon²(1+epsilon)^(N-2).
All bounds are pointwise in g,H. Integrating the ACTUAL H marginal
preserves them, as does differentiating the original normalized
marginal with respect to s after allowing polynomial factors:
its score is E[A|H]-E[A], with |A|<= number of spatial plaquettes.
The conditional product derivative costs at most N epsilon_s
times the product bounds (and similar polynomial factors for the
fixed spatial derivative orders). Differentiate under the finite
compact integral. No generated-law moment transfer is used.

Let P_s(g) denote the resulting normalized density with respect
to product Haar. TG184's effective U_s(g) differs from -log P_s(g)
only by a g-independent normalization. For N epsilon<=1/4
P_s is bounded away from zero. Chain rule yields, uniformly
in the whole history g and restoration s,

    ||D_t U_s|| + ||D_t^2 U_s|| <= C epsilon exp(C N epsilon),
    ||D_u D_t U_s|| <= C epsilon² exp(C N epsilon), u!=t. (WS2)

Here use any fixed unit invariant directions at the indicated
slices; constants absorb the finite group dimension. This bounds
the MATCHED direct action curvature minus connected torque
covariance in WC4, not the two terms separately. In particular
the nonadjacent conditional torque covariance in WC4 is uniformly
small for this bare winding extraction. The Haar radial term
2 csc²(theta) remains; it is not an induced physical mass term.
The bounds on P_s and its s derivative also give uniform small
partial_s log P_s. On fixed physical winding length L~a^-1,
N polynomial, beta=O(log(1/a)) and m>=c L, all displayed errors
and every polynomially capped multiple are O(a^K) for every K.
Same ordered calendar as BA91, conditional on applicability.
No smallness assumption on fast fluctuation amplitudes,
exceptional collars or holonomy angles.

## WS4. Original marked response and precise physical boundary

For a literal bounded mark F measurable in H with B=||F||inf,
its conditional predictor is E_H[F p(g|H)]/P_s(g).
Writing p=1+e, with |e|<=delta=(1+epsilon)^N-1,
subtract its true original mean to obtain

    |E_s[F|g]-E_s F| <= 2 B delta/(1-delta).

The same numerator/denominator rule, WS1 derivative bounds,
and original marginal score bound give superpolynomial first
and second fixed invariant derivatives and restoration derivative
of this centered predictor, for polynomial B and geometry.
The derivative of the original mean is SUBTRACTED. In
particular this is a matched estimate of the moving-mark
reaction, not a claim that the uncentered mark response is small.

For F,G both avoiding an admitted inventory, the covariance
of the predictors is bounded by the product of their centered
caps; its restoration derivative follows by the same bounded
score and product rule. It is superpolynomial at fixed physical
period and fixed j, hence o(D_j) on the ordered TB2 slow witness
where the inner-limit D_j is positive. Both signed placements
and moving terms can be summed with their original coefficients.
Different inventory choices may be used for different literal
summands if the winding coordinate remains identical; no common
retained-field identity is inferred from differing choices.
For general smeared marks, actual support and coefficient
accounting must be verified; a mark that uses the entire
winding loop is NOT covered. The full score itself need not be
H-measurable: differentiation of the actual conditional and
marginal densities above accounts for its selected contacts.

The remaining term E_s Cov(F,G|g) equals the ORIGINAL covariance
minus the negligible predictor covariance. This is NOT a bound
on the original covariance. In particular one must not identify
the above fixed bare winding holonomy with TG185's smooth
spatial average C or infer that the full TG177 outer response
vanishes. BA91–94's admitted retained field is different from g.
The result prunes the bare winding marginal as a necessary
slow producer for eligible marks, while retaining the
complete physical neutral conditional response on that field.
Uniform renormalized smooth-mode/nonconstant-mode control and
B2/L5 remain OPEN. No new mandatory criterion, group promotion,
or changes to OG5 or either false Clay flag.

## WS5. Controls

Exact finite checker scripts/check_ym_tg186_winding_screen.js:
485862 assertions passed, including literal 4D plaquette
incidence for even and odd periods, finite noncommutative Q8
convolution normalization/contraction under varying weights,
and rational predictor/Hessian numerator identities. The Q8
contraction uses its own finite minorization, not a numerical
certification of SU2 Fourier rates. A separate local SciPy
diagnostic checked 9600 Bessel-ratio entries over k in
[0.001,100000] (floating, not interval certification).
Analytical WS1–4 use compact group convolution and exact
finite-cutoff differentiation; no full Wilson equilibrium
simulation or kernel verification. No CI, master mutation,
independent acceptance or physical gap claim.
