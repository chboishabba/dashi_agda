# TG180 — two-sided electric cluster cut and local-consumer leakage repair

14 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry #1589
f4cb65a2078f3daac6dac80afefd5c3c3de784a8. Reuse
[TG179 EV1–8](YMClayP408ElectricVisits20261214.md),
[TG173 EC1–4](YMClayP408ElectricClusterCut20261214.md),
[TG178 EB1–4](YMClayP408OptimalEndpointBudget20261214.md),
[TG160 CW3–5](YMClayP408CollectiveColumnWeld20261214.md),
BA94, FG4–5, TG143 TB2–3 and P.408. Wilson, Confinement of quarks,
Phys. Rev. D 10 (1974) 2445, DOI 10.1103/PhysRevD.10.2445;
Lüscher DOI 10.1007/BF01614090; Peter–Weyl, DOI
10.1007/BF01475409; standard Weyl dimension formula and highest-weight
Casimir formula, compact Haar integration, Schatten norm triangle and
Hölder inequalities, conditional expectation. See the attribution policy
and upstream owners for JMD, donor and reviewer provenance.
New DASHI deductions conditional on the stated existing analytical
owners, not independent proofs of EV1–2 or the continuum mass gap.

## LC1. Lower electric tail on the actual interacting row

Let K=S* S, original Z=Tr K^N, N even, compact connected simple G with
actual faithful unitary representation rho, d=dim G. Retain EV1–2's
isotropic calendar, original gauge projections and one of its 12
orientation/transverse-parity classes. Let U_e(g) be raw left
translation on link e. For any subset A of this class and any g_e,
EV2 gives

    ||S* (prod U_e(g_e)) S||_N/Z^(1/N)
        <= prod exp(4J-beta s(g_e)/24).

For irrep pi with dimension d_pi and character chi_pi its isotypic
projector in the left regular representation is
P_pi=d_pi integral conjugate(chi_pi(g)) U(g) dg, with probability
Haar. It commutes with both endpoint gauge actions. Integrate the
EV2 bound against the product of characters, using the Schatten
triangle inequality (or finite quadrature then norm continuity).
The character bound |chi_pi|<=d_pi gives

    ||S* (prod P_(pi_e,e)) S||_N/Z^(1/N)
      <= prod [e^(4J) d_(pi_e)^2 H_beta],
    H_beta = integral exp(-beta s(g)/24) dg.

There is no independent distribution of link labels assumed. All
magnetic factors, gauge projection and original normalization stay
in S. Only the N-Schatten bound is claimed, NOT an infinity-norm bound.
For faithful rho, s=1-Re tr rho/dim rho has its unique zero at e
and a positive quadratic Hessian there; Haar density is bounded in
a compact coordinate ball. Gaussian integration in that ball plus
exponentially small complement gives H_beta<=C_G beta^(-d/2)
for beta>=2. For defining SU2, x=cos(theta), Haar density
(2/pi)sqrt(1-x^2). Thus, with z=beta/24,

    H_beta=2 exp(-z) I_1(z)/z
       <= sqrt(2/pi) (24/beta)^(3/2).

The bound follows by y=1-x, sqrt(y(2-y))<=sqrt(2y), integrating
y from 0 to infinity. No quadrature enclosure is needed.

Use exactly EC1's dimensionless r_pi=sqrt(Cas_pi/d)/B. By highest
weights, r_pi<=R implies weight norm <=C(1+R), there are at most
C(1+R)^rank G dominant integral weights in the allowed global-form
lattice and the Weyl dimension formula gives d_pi<=C(1+R)^p,
p=number of positive roots. Since d=rank G+2p,

    sum_(r_pi<=R) d_pi^2 <= C'_G (1+R)^d.

This is a finite polynomial estimate, not a Weyl asymptotic
assumption. The same proof with the finite summed projector yields
on every subset A of one class

    ||S* (prod P_(r<=R,e)) S||_N/Z^(1/N)
      <= [C''_G exp(4J) ((1+R)/sqrt(beta))^d]^|A|.   (LC1)

The associated row state Tr(K^(N-1) S* P S)/Z is positive; Holder
also bounds its equal-row joint label probabilities by LC1. No
positive history law at multiple times is asserted.

## LC2. Whole connected lower-tail removal; simultaneous upper cut

For a deterministic connected set of l spatial links consider mean
r<=epsilon sqrt(beta). At least ceil(l/2) links then have
r<=2 epsilon sqrt(beta). One of the 12 classes contains at least
ceil(l/24) such links. Choose epsilon>0 sufficiently small and then
beta>=epsilon^(-2) sufficiently large that

    delta=C''_G exp(4J) (3 epsilon)^d <= (1/10000)^24.

J is uniformly bounded on EV1's admitted calendar (H0 bounded).
These constants are extremely conservative, not usable numerical
weak-coupling thresholds. For each such set use the union of all
subsets of size ceil(l/24) within one class, at most 12*2^l
choices. The raw label projectors commute; the event projector is
bounded in form order by the sum of the subset projectors, and
congruence by S preserves order. Monotonicity of the Schatten norm
on positive operators and LC1 give a relative row bound
12*2^l delta^(l/24). The original spatial link graph degree is at
most ten. EC2 counts at most n*10^(2l-2) connected l-sets for n
spatial links. Therefore removing all mean-low sets of size >=k
costs at most

    epsilon_low <= (12n/100) (1/50)^k/(1-1/50).      (LC2)

Combine with EC3's upper-tail bound (mean r>=6 sqrt(beta)).
The union projector is bounded by the sum; the joint retained
row is positive and lies below K, with

    ||K-Kc||_N/Z^(1/N)
       <= (13n/100) (1/50)^k/(1-1/50).              (LC3)

It is finite rank via the upper cutoff for k<=n, not by the lower
cutoff. Every retained label assignment has mean between
epsilon sqrt(beta) and 6 sqrt(beta) on every connected set of size
>=k. This does not require every individual link to lie in that
band; isolated peaks and lows remain. For k=ceil(log(1/a)^2) on
the fixed growing physical boxes and polynomial EC3 mark caps,
EC4 pays the combined amplitude error (2 and 4 placements after
signed assembly) as o(sqrt(D)) on the TG143 ordered slow witness.
No interchange of mesh and late limits, and no claim for unbounded
mark caps or incompatible path widths.

This pays an actual additional class of original Wilson returns:
large connected anomalously low-spin regions, not just high
Casimir peaks. It does NOT exclude low physical energy differences.
The gauge singlet in pi tensor pi* exists at every pi, including
arbitrarily large Casimir: the identity intertwiner is invariant.
Neither high typical electric Casimir nor the EV7 visits provides
the strict relative physical signed Gram margin. Do not treat this
cut as a new required terminal or a bound on the absolute low-energy
spectrum.

## LC3. Exact consumer revelation can leak the distant mark

TG178 already warns that its first field sigma(f_0,f_beta) is
nonlocal. The following gapped countercontrol shows that even an
exponentially accurate uniform local approximation of f_beta
does not justify treating that exact sigma-field as local.

Let K_r=1/2 [[1+r,1-r],[1-r,1+r]], fixed r=1/2, a strictly
positive symmetric gapped transfer, on a periodic chain of length
N=2t, t>=6. F=spin_0, X=spin_(N-1), Y=spin_(t-2). Let Q contain X
and the five right spins at t-2,...,t+2, so the complete signed
right mark G is Q-measurable, with TG178's coefficients
(-q,(1-q)^2+4q,-2(1-q)^2-6q,(1-q)^2+4q,-q), q=3/4.
The conditional covariance of F,G given Q is exactly zero.

By the positive transfer bridge, with d0=t-2,

    f=E[F|Q]=(r X+r^d0 Y)/(1+r^(d0+1) X Y).

Its uniform difference from rX is <=r^d0. Nonetheless its four
possible values are distinct: at X=+1, the two positive values
are (r +/- r^d0)/(1 +/- r^(d0+1)), strictly ordered; at X=-1
they are their negatives. Thus sigma(f)=sigma(X,Y) exactly.
The true right covariance with Y tends to
sum_(i=0)^4 c_i r^i=-5/128, since the original periodic correlations
are (r^j+r^(N-j))/(1+r^N). In particular
Var(E[G|sigma(f)])>=Cov(G,Y)^2 stays positive while the complete
signed Cov(F,G) decays exponentially. Even a rank-one independent
anchor r=0 has f_0=0 but revealing the fixed first field sigma(f_beta)
there still reveals Y. This is a defect in a proposed localization
inference, not a refutation of TG178's valid algebra or of the actual
Wilson gap. Do not transfer Lp closeness to inclusion of sigma-fields.

## LC4. Repair by a local first field; reuse actual CW5 only at its scope

For a fixed subfield R of Q reveal R first and then Q (or finer
fixed deterministic shells). At each endpoint s let
A_R,s=Var(P_R F), B_R,s=Var(P_R G), and
A_tail,s=||P_Q F-P_R F||_2^2, B_tail,s analogously. Conditional
orthogonality splits the full covariance exactly. Write A_R=sum_s
A_R,s, etc., C_s=Cov(P_Q F,P_Q G). The optimized two-shell TG178
upper envelope for the signed endpoint difference is

    (C_beta-C_0+sqrt(A_R B_R)+sqrt(A_tail B_tail))/2. (LC4)

Finer fixed subdivisions of the tail can only reduce its sum of
square roots, by Cauchy. The exact first-field control never reveals
the nonlocal exact f merely because f is close to a local proxy.
In LC3 choose R=sigma(X); the tail left variance is <=r^(2d0);
both endpoint local right predictions decay, so LC4 decays.
No conditional probability of a rare bin needs estimation.

On the original Wilson isotropic law, when Q and R are precisely
CW3's admitted retained columns and local exterior window, CW5
gives ||P_Q F-P_R F||_1 superpolynomially small for polynomial
||F||_infty. Its squared L2 error is at most 2||F||_infty times
that L1 error. Cauchy with the complete polynomial right-mark
cap thus gives a superpolynomial covariance-tail budget at the
isotropic endpoint for admitted pairs. One may use only the
endpoint covariance identity and BA94's already-paid signed anchor,
rather than presume CW5 at s=0 or on the full restoration path.
If using the two-endpoint LC4 with a common field, require actual
localization at both endpoints, not merely a zero signed anchor.
Do not assert the CW3 field is admissible for every BA93 grid;
check geometry and literal supports, otherwise retain direct FG5.

Hence the private/localization cost is paid at the existing
admitted scope without the false exact-revelation inference. The
remaining local-field signed connected prediction is on the actual
interacting Q marginal. It has no established common physical
decay. B2/L5 remains the direct original-law P.408 signed bound
or existing equivalent sufficient route; no new compulsory
conditional-mixing criterion. All TG141 OG5 obligations and both
false Clay flags unchanged.

## Verification and research boundary

Local single-thread timeout 90s Python checker
[check_ym_tg180.py](../../scripts/check_ym_tg180.py):
3938 exact rational/integer assertions and 233 floating checks PASS.
Executed blob a9e09b185a793a93c3f0e0132cc70428895d0b8d.
Tests include twelve-class covering, dimension count, low-mean
pigeonhole, SU2 Haar Bessel vs 256/512 Gauss-Jacobi nodes, exact
periodic bridge and covariance arithmetic, constant exact-field
budget and decaying local-field budget. Floating checks are not
interval enclosures or an independent verification of EV2.
Visualization generated and inspected locally. Scalar Lean source
added to the existing score owner; kernels unavailable/not replayed.
No CI, independent acceptance, continuous full Wilson integration,
master mutation or standards certification. Use the existing same-H
receivers and original attribution boundaries.
