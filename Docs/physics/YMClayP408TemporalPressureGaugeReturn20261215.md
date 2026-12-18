# PM58–60 — electric score pressure, exact half-prefix weld, source vector threshold

15 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry a5dcce60
verified mergeable. Reuse PM1–5, PM17–18, PM49–57, original TG68
periodic bridge, #1106/#1241 bifundamental potential and orbifold
parity, check_mg06_e6_su3_trace_photon_normalization.py,
KKE6GlobalHiggsChainZ6U3Original27Pareto20261027,
String369TianYauThreeFamilyE6ZetaSquareMaxCut20261118.
Prior mathematics: Wilson and Luscher transfer, Peter–Weyl, Bessel
positive series, polar decomposition, operator convex-order
sandwich (not operator convexity of exponential), conditional
martingale orthogonality, Coleman–Weinberg effective potential
in Landau gauge MS-bar (e.g. DOI 10.1103/PhysRevD.107.015016).
Preserve Balaban, JMD, reviewed donor and all original attribution.
No physical matching, gap or new mandatory gate.

## PM58. Original temporal insertion with pressure on its true electric metric

The source weight is exp(+s A_sp+beta A_tm); derivatives are
positive covariance, not negative. PM55 normalized cut response
is minus 4s Cov(W,A_sp) minus beta Cov(W,A_tm^-+A_tm^+);
do not multiply the normalized stress by 2B+3 again.
Use raw unnormalized K=M C_beta M, M=exp(s A/2);
C_beta is the product central SU2 convolution (with the gauge
projection restricted to its invariant Hilbert space). At a
finite spatial lattice M is bounded invertible, C injective
positive trace class. For each link spin label n=2j+1 its
convolution eigenvalue is c_n=2 I_n(beta)/beta; a spin network
has the product of these eigenvalues. No normalized single-link
kernel substituted. Gauge projection commutes with C and M.
All formulas use beta derivative of the raw kernel.

Set tau=log beta, dot K=M dot C M. Electric log derivative L
is diagonal in the spin basis, with eigenvalues
sum_links ell_n, ell_n=n-1+beta I_(n+1)(beta)/I_n(beta).
The positive Bessel power series for c_n has powers
beta^(n-1+2k) with positive coefficients. Thus log c_n(exp tau)
is convex in tau (second derivative is a variance of exponents).
For real h,
  C_beta^(1/2) exp(h L) C_beta^(1/2) <= C_(beta exp h).
This is termwise on the common spectrum, not an assertion
of general noncommuting log convexity.

The polar factor U=C_beta^(1/2) M K^(-1/2) extends to a
unitary on the physical Hilbert space since the product
has zero kernel and dense range. Set D_el=U* L U, the actual
self-adjoint relative electric score. In form sense
 dot K=K^(1/2) D_el K^(1/2).
 K^(1/2) exp(h D_el) K^(1/2) <= K_(beta exp h).
Unbounded operators here are used only through their
positive quadratic forms or actually padded domains.

Use the SAME periodic N, psi_N=(log Tr K^N)/N,
T=exp(-psi_N) K, bbar=partial_tau psi_N=E_period beta A_tm
for one slab. Define c_±=psi_N(tau±h)-psi_N(tau)∓h bbar.
The operator inequalities below do not require a separate proof
of c_± nonnegative; use their exact values.
For z=T^(1/2) zsharp an actual padded vector, obtain
 ||exp(±h(D_el-bbar)/2) z||² <= exp(c_±)||zsharp||²
using ||K_(beta exp(±h))|| <= exp(psi_N(tau±h)).
Thus
 ||(D_el-bbar)z||²
 <= [(exp(c_+)+exp(c_-))||zsharp||²-2||z||²]/h².
This is the temporal analogue of PM4, with full original
period and pressure. No common pressure or shortened-pad
moment bound supplied.

For the central reflected cut in a blank with at least one
complete K factor on the chosen left of the literal marked
numerator X, differentiation of the first adjacent slab
replaces that K by dot K; reflected slab contributes its
adjoint. On the other cut use right multiplication.
The original centered sum of adjacent log-beta derivatives is
  2 Re <T^(1/2) X,(D_el-bbar) T^(-1/2) X>_HS.
The dotK K^-1 notation denotes only this actual replacement,
never an arbitrary inverse on a cut function. The preceding
bound can be used with z=T^-1/2 X and zsharp=T^-1 X under
the actual pad guard. Together with PM2 the complete
normalized cut insertion is
 -4s <X,(A-E A)X> -2 Re <T^(1/2) X,(D_el-bbar)T^(-1/2) X>.
Same for the acceleration Y; real parts/adjoints retained.
For displaced cuts apply the original distinct X_l and
X_-l factors; do not identify them. Differentiation here
holds the literal moving mark at the current s fixed,
as required for the covariance in PM18.

The full-space proposed small operator norm is not a valid
general target. At finite mesh the cut marginal k²/Z is
strictly positive. A centered spatial multiplication has
essential norm >= half the range of A: on an even periodic
spatial lattice the identity field gives every plaquette
+1, and center links U_i(x)=(-1)^(sum_(j<i) x_j) give every
spatial plaquette -1. By continuity both have neighborhoods
of positive Haar/bridge measure. Thus norm >= number of
spatial plaquettes, before multiplying by 4s. The relative
electric score itself is unbounded on the full physical
Hilbert space: ell_n>=n-1, and gauge-invariant closed
spin-network loops admit arbitrarily large n. Unitary
polar conjugation and subtracting finite bbar do not
remove that. These facts do not exclude cancellation on
the actual signed marked witness, or its padded forms.
The pressure envelope retains the actual carrier and
exhibits precisely the remaining relative pressure and
signed collective estimate. No uniform exponent p proved.

## PM59. Correct half-local martingale weld, no double counting

For each fixed pair of complete cut configurations c
use two independent samples of the SAME conditional half
law mu(.|c), with identical fixed cuts, not two independent
full replicas with different cut values. This is the exact
conditional covariance identity, not a reweighting of the
original physical endpoint law pi. For half-local V,K+
put dV=V1-V2,dK=K1-K2. Then
 g(c)=Cov(V,K+|c)=1/2 E[dV dK|c].
Condition on unordered interior pairs Q. Complete exchange
preserves the conditional paired law even at fixed c.
Reveal the interior orientations in deterministic order,
ties trivial; PM56 gives
 g(c)=1/2 E[sum_i 4p_i(1-p_i)u_i v_i|c],
where u_i,v_i are half differences of future-integrated
dV,dK conditional means, and p_i uses the complete suffix
partition. No bare single-link odds on an already integrated
law. This is exact at fixed c, for any interacting half law
with finite conditional orientations; conditional independent
sampling and disintegration extend to continuous raw links.
Therefore the WHOLE half-local physical endpoint response is
 R_V(c)=g(c)+f(c)(E[K+|c]-E K+).
Replace g by the displayed martingale sum, do NOT add
that sum again to R_V. Similarly R_U. The factor 1/2
in the conditional replica covariance is necessary.
The two cut linear insertions are separately PM58 and
all remaining half stars are assigned once. The full
last-passage derivative has original single-copy denominator
4s(E+epsilon), or 8s(E+epsilon) for a complete two-copy
difference product. No additional reserve delta_witness is
needed if one proves an upper bound strictly below log 2
on the complete original last-passage integral. No such
estimate or common delta_G proved. Do not assume same
exponential weight of two functions merely because they
live on the same cut space. L5.b/c remain OPEN.

## PM60. Original even heavy vector partial threshold, not fitted matching

The original Phi=a E32, Chi=b E33+t E21 and parity-even
SU2_L x U1_L x SU2_R x U1_R zero-mode generators give
eight real gauge directions, with canonical trace
generators T1,T2,T3 and diag(-1,-1,2)/(2 sqrt(3))
on each side. Compute literal Gram from L Phi-Phi R
and L Chi-Chi R. Charged diagonal is t²/4 twice and
(a²+t²)/4 twice; charged-neutral cross block zero.
Neutral four-dimensional block has one photon and
nonzero spectrum of PM49 D G D. On relaxed branch
x=t², a²=1-x/2,b²=1-2x, Z=.5, equal g comparison,
squared masses in units g² vH²:
  right charged heavy, multiplicity two: 1/4+x/8;
  neutral heavy: 1/2-5x/8-45x²/64+O(x³);
  neutral heavy: 5/6-31x/40+6649x²/8000+O(x³);
  light neutral: 2x/5-16x²/125+O(x³);
  light charged: x/4 twice; photon zero.
No independent GS mass, other odd KK or E6 gauge bosons,
or quantum kinetic mixing inserted. Full original source
requires those where applicable; only selected parity-even
zero modes evaluated. The heavy eigenvalue series follow
from the characteristic polynomial, with simple roots.

At the same natural scalar scale mu_R=sqrt(8)vH, retain
only the four heavy vector real species in the usual
Landau-gauge MS-bar one-loop potential, 3 polarizations
and scheme constant 5/6. For m+k x+l x² the contribution
to dimensionless quadratic and quartic is respectively
  A=3g^4/(64pi²) k m (2 log(g²m/8)-2/3)
  C=3g^4/(64pi²) [l m(2 log(g²m/8)-2/3)
                              +k²(log(g²m/8)+2/3)].
No light-vector nonanalytic x² log x term counted as a
heavy matching coefficient. Using illustrative g=.62186105
from PM50 one-loop SU2 gauge running of .648 at 173 GeV
to 28.284 TeV (not independent E6 coupling prediction):
 heavy vector A=+.00463125235, C=-.00347921429.
This quartic covers only .4731 percent of the PM57
Taylor deficit magnitude, and the quadratic correction
has the wrong sign to restore the old vacuum. The
coefficients depend on g, scale, source spectrum and
gauge prescription; not full one-loop matching or pole.
No chosen coefficient to reproduce the measured Higgs.
Source 27 parity and charge tables do not give the
actual normalized 5D Yukawa/exotic mass matrices.
The separate Tian-Yau first-Tits cubic and family overlap
owner explicitly retains normalized CY Yukawa cup products
and matter metrics open and is NOT the same V6 potential.
Do not invent masses or import that branch as the 5D
fermion determinant. Independent boundary matching,
full scalar/gauge/fermion source and common vacuum open.

## Verification

OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 timeout 90s python
scripts/check_ym_temporal_pressure_gauge.py: 932 checks PASS.
Executed blob 6102e8687ee80cb921992b66580fc544d2791d9b.
Literal even gauge matrices and neutral characteristic jets,
scaled Bessel log-convex inequalities, 24 noncommuting
finite positive-transfer polar and pressure form fixtures,
32 exact correlated same-cut paired prefix tests.
Initial symbolic charpoly variable mismatch corrected by
explicit determinant. Numerical Bessel and matrix tests
are consistency diagnostics, not directed error enclosures.
No full continuous Wilson equilibrium, physical UV match,
Lean/Agda kernel verification, CI or master change.
Both Clay flags false.
