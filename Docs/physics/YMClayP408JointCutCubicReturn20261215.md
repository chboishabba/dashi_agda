# PM61–63 — combined physical cut form and literal first-Tits cubic threshold

15 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry 8977e4c1
verified mergeable. Reuse PM1–8, PM17–18, PM49–60, TG68 original
reflected bridge, TG143 folded witness, original #1106/#1241 source
and scripts/check_string369_tian_yau_first_tits_yukawa_rank.py.
Preserve Wilson/Luscher/Balaban, JMD, original authors and donor/reviewer
attribution. Standard prior mathematics: Hilbert-Schmidt cyclic trace,
double commutator, polar metric, Coleman–Weinberg MS-bar
(DOI 10.1103/PhysRevD.109.055044), trace spectral Hessian divided
differences (Lewis and Sendov, Quadratic expansions of spectral
functions, Linear Algebra Appl. 2002). New application to actual
marked cut form and source cubic Hessian; no complete physical
matching, mass gap, or new mandatory criterion.

## PM61. Actual padded coherent cut perturbation and pressure

PM1 has p=u+b/2 and L=u+v+2b+w. The minimum left/right
blank pads are u+b/2,v+b/2 for X and u,v for Y.
Thus the PM58 one-complete-row condition holds for both
at the central cut, when the literal mark fits as admitted.
For X=TX0 define a_r=||T^(r/2)X||²/||X||², r=1,-1,-2.
These are literal absolute-energy pad ratios, all at the
same original period; use analogous right ratios.
Writing c_s,+/- and c_tau,+/- for the PM4 and PM58
pressure chords at steps h_s,h_tau respectively, put
P_s=exp(c_s,+)+exp(c_s,-), P_tau analogous.
The original one-cut relative form has the explicit bound

 |C_cut(X)|/D <= (4s/h_s) sqrt(P_s a_-1-2)
   +(2/h_tau) sqrt(a_1 (P_tau a_-2-2 a_-1)).

This is direct Cauchy and the original pressure envelopes.
For E=0 use unnormalized Y form, not division by zero.
No common smallness proved; separate positive envelopes
lose potential signed spatial/electric cancellation.

The actual coherent perturbation of ONE reflection cut
is s_t -> s_t+4s eta, log beta of each adjacent slab
-> log beta+eta, all literal marks held fixed at their
current restoration value. Each half acquires half the
spatial cut increment. Put
 G_eta=exp(2s eta A) M C_(beta exp eta) M.
For X=TX0, set X_eta=exp(-psi_N) G_eta X0 with the old
scalar normalization held fixed. Do the same operation
on the unmarked half kernel, normalized to squared HS
norm 1 at eta=0. Its new squared norm is the exact ratio
of perturbed to unperturbed original periodic partitions.
The marked normalized quotient is the actual perturbed
reflected expectation. Its derivative at zero is
-C_cut(X), with exactly the PM58 two-slab and spatial
coefficients, not a new uniform-coupling derivative.
Right cut analogue. With M_eta=exp((s+4s eta)A/2),
G_eta=M_eta C_(beta exp eta) M. Factor through C^1/2.
Then ||G_eta||² <= ||K(s+4s eta,beta exp eta)||
                    ||K(s,beta exp eta)||.
Consequently the centered old-normalized marked squared
norm divided by D, with centering factor
exp(-eta(4s Abar+2 bbar)), is at most a_-2 times exp of
 psi_N(s+4s eta,tau+eta)+psi_N(s,tau+eta)
 -2 psi_N(s,tau)-eta(4s Abar+2 bbar).
The perturbation is exact with original partition and
mark, and the upper envelope uses joint directional
pressure, not independent electric and spatial worst-case
norms. This is a finite-step upper bound, not a derivative
bound from two real endpoints: the signed marked norm
need not be log convex and a_-2 need not approach 1.
No physical-relative pressure estimate supplied.

## PM62. Signed spectral-width and double-commutator return

On actual PM1 HS carrier define S as the symmetric
left-cut form
 S=4s(A-Abar)+dotK K^-1+K^-1 dotK-2 bbar I.
Then C_cut(X)=-<X,S X>, with original real/Hermitian
pairings. Other cut acts on the right. Inverses denote
literal blank-row replacements only; S need not be a
bounded operator on the full HS carrier.
Let Q be the self-adjoint spectral multiplier
 q_ij=exp(-b omega_ij/2)-exp(b omega_ij/2),
 omega_ij=log(lambda_i/lambda_j); Y=QX exactly.
Q is not the cut configuration or the PM17 local stress.
On the last passage put R=(E+eps)/(D+E/4+eps),
a=1-R/4, m=E/D. The signed one-cut stress form is
 -(a<Y,SY>-R<X,SX>).
At finite spectral truncation (or when all indicated
forms exist) the exact identity is

 a<Y,SY>-R<X,SX>
 = a Re<X,S(Q²-m)X>
   - a/2 <X,[Q,[Q,S]]X>
   - (1-R)eps <X,SX>/D.

Here S denotes the corresponding left/right action on HS.
Proof: expand double commutator and use aE-RD=-(1-R)eps.
The first term measures variation of squared relative
spectral differences in the actual marked weight;
the second retains orientation changes including
opposite signs at equal q². It is not sign definite.
The last term is the actual fixed regularizer, not zero.
If extra pads u,v >= b/2+1, Q²X is a literal combination
of PM1 shifted X with |l|<=b and all required left/right
one-row guards; use pressure forms for these combinations
when applicable. No infinite unbounded-operator
commutator claimed without domain control. With minimal
pads use the direct signed form or finite truncation,
do not presume convergence of its split terms.

Equivalent direct reduced density difference on the left:
 P=a YY* - R XX*, Tr P=-(1-R)eps,
 signed form Tr(S P). Right uses Y*Y,X*X.
These direct finite quadratic form pairings require only
original pad domains and retain all signed interference.
The actual folded normalized measure gives
 ||(Q²-m)X||²/D=E_X[q^4]-m² on the stated domain.
PM8 controls fixed folded moments at the late isotropic
scope; not uniformly on the restoration crossing. The
opposite-orientation double commutator can survive even
when q² is constant on the visible pair set. A scalar
score contributes only the regularizer term; no
unproved common physical cancellation inferred.
These identities remove redundant common response before
estimation and isolate actual off-diagonal signed score.
They do not give its uniform physical rate or sign.
The complete PM59 half-local conditional martingale
replacement plus centered exterior response remains once
only, in both halves. No extra factor of 2 in single-copy
PM18 denominator; retain the factor 1/2 in same-cut
paired covariance. The complete original log2 crossing
still unpaid. L5.b/c OPEN, both Clay flags false.

## PM63. Remaining matching and actual cubic sign obstruction

Recompute PM60 partial four-vector contribution at the
same illustrative g=.62186105 and natural scalar scale.
A_V=.00463125234988, C_V=-.00347921428582.
Using the exact neutral mass matrix derivative at x0
(not a quartic truncation), V'_vector(x0)=.00462704029143.
The coupled PM57 Taylor inverse including these vectors is
 deltaC=-.73197225696779,
 deltaA=-.51034673623692.
These are required remaining coefficients if the original
stationarity and approximate backward UV Taylor quartic
are imposed, not independently selected couplings.
No precision Higgs pole or full quantum vacuum.

For a positive dimensionless heavy fermion squared-mass
jet M²/vH²=m+k x+l x²+..., degrees d_f counted positive
(Weyl 2, Dirac 4 per internal state), the partial fermion
MS-bar determinant has coefficients
 A_f=-d_f/(64pi²) 2mk(log(m/8)-1),
 C_f=-d_f/(64pi²)[k² log(m/8)+2ml(log(m/8)-1)].
Thus an affine squared-mass spectrum with all m<=8
gives nonnegative C_f, irrespective of slope. More
generally let M²/vH²=H0+x H1 exactly affine Hermitian
on a strictly positive heavy block, all eigenvalues
of H0 in (0,8]. For f(y)=y²(log(y/8)-3/2),
 f''(y)=2log(y/8)<=0. In H0 eigenbasis the coefficient
of x² in Tr f is 1/2 sum_ij f'[m_i,m_j]|H1_ij|²,
with continuous divided difference on the diagonal.
All these coefficients are nonpositive by concavity of
f on that interval. The fermion minus sign makes the
quartic NONNEGATIVE even for noncommuting affine matrices.
Only same multiplicity blocks; no light zero eigenvalues
in this heavy threshold argument. This is scheme and
scale specific, no universal fermion sign claim.
For a general Yukawa matrix linear in t rather than
affine squared mass in x=t², the obstruction can fail.
E.g. two eigenvalues (M +/- y t)^2 at mu=M vH have sum
even in t, with [t²] Tr f=-4 M² y² and
[t^4] Tr f=16 y^4/3 (using log(y_mass/M²)).
The negative fermion determinant then has negative quartic
and positive quadratic. No such physical mass assigned.

Use literal separate first-Tits cubic donor
 N=det A+det B+det C-Tr(A C B).
At A=B=0 and C=diag(u,v,0) the 27-dimensional
real symmetric cubic Hessian has AB characteristic
 z^6(z²-u²)^3(z²-v²)^3
and C block characteristic
 z^3(z²-u²)(z²-v²)(z²-u²-v²).
These follow from literal derivatives (tested), not
physical scalar Hessian. For the conditional single
effective 27 cubic contraction, take Ceff=y_a a E32+
y_b(b E33+t E21) in a canonical real comparison.
Its two nonzero singular squared values are
 u²=y_a²(1-x/2)+y_b²(1-2x),
 v²=y_b² x.
Independent determinant-one row/column rotations
bring this rank-two real C to diagonal form without
changing singular masses of the full cubic Hessian.
This yields at nonzero x 8 copies each of u² and v²
and 2 of u²+v², 9 zero. Counts are full unprojected
algebraic Hessian directions, NOT actual 5D chiral
particle multiplicities. If interpreted in a canonical
single-cubic Weyl mass benchmark, the 10 heavy
directions have common m=y_a²+y_b², slopes
 k=-y_a²/2-2y_b² (8 directions),
 k'=k+y_b² (2 directions).
Then C_f=-2 log(m/8)(8k²+2k'²)/(64pi²).
For m<=8 this cannot supply a negative quartic;
A_f is negative for nonzero couplings in this range.
Light directions must be matched separately, not treated
as a heavy analytic threshold. This result is not a
claim that the actual original orbifold Yukawa sector
has this spectrum: family matrices, chiral projections,
independent bilinears, KK, matter metrics and boundary
interactions remain unsupplied. The separate CY
superpotential is NOT the original 5D V6 action.
Actual source normalization and independent UV boundary
matching remain open; no chosen y_a,y_b or fitted data.
The output checks illustrative values only.

## Verification

OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 timeout 90s python
scripts/check_ym_joint_cut_cubic_return.py: 453 checks PASS.
Executed blob 67cbfb5dd86ab2f2276eaaa7b91987dc19d901da.
40 finite noncommuting complex HS spectral/score fixtures,
coherent cut perturbation and joint norm comparisons,
literal first-Tits characteristic polynomials, 40 affine
noncommuting spectral Hessian controls and exact scalar
nonaffine threshold jet, actual neutral-vector derivative
and coupled inverse. Floating tests are diagnostics, not
directed error enclosures. No continuous full Wilson
equilibrium, actual Yukawa/UV matching, Lean/Agda kernel
verification, CI or master mutation.
