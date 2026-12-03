# NS independent unforced DSS: physical scale transport and constructive maximum cut

Date: 2026-12-03. Base master 57e509d29202b85cbea10964911bd100fa818d81.
This is a separate blow-up discovery direction, not a proof of A/B regularity,
nor an import of the Alpoge–Buckmaster candidate. Their reported backward
discrete self-similarity construction motivates the comparison; Leray scaling,
Plancherel, homogeneous Sobolev/HLS, semigroup resolvents, and the contraction
principle are classical. No priority claim for those tools.

## Existing exact owners (do not duplicate)

- NSTriadKNEuclideanCanonicalProjectedInteractionExact, NSTriadKNEuclideanCanonicalLerayProjectionExact:
  actual pointwise Fourier interaction, not full continuum Fourier population.
- NSClayFacingAPhysicalSameObjectCutExact: real scalar shellwise inverse.
- NSTriadKNPeriodicScalingFrameProductNoGoRound77Exact: fixed-torus scale-degree firewall.
- NSGaussianSelfSimilarBalanceIdentityBoundary: conditional stationary Gaussian balance.
- NSMonodromyIntegralBoundFinite, HelicalWeaveMappingTorusExact:
  finite recurrence donors, not physical linearized evolution.
- scripts/smith_filsinger_floquet_sympy.py: finite monodromy inverse.
- NSContractionMappingReceipt: selected Picard/Stokes coarse/fine architecture,
  not a large-data contraction theorem.
- Sprint 151–155 localized enstrophy/support receipts; NSOpenAI2026ReleasedProofDependencyAtlasExact:
  localization and forced periodization donors, not unforced persistence.
- Lean #11/#51/#53/#109, Agda #1543/#1551/#1567: exact terminal source transport,
  existing B signed budgets and their negative controls. Do not identify the
  forced external result with this independent unforced construction.

## W1 classical theorem: exact free similarity inverse on the physical homogeneous carrier

Let nu>0, S>0, s=-log(T-t), y=x/sqrt(T-t), u=(T-t)^(-1/2) W(s,y).
On divergence-free fields the actual equation is

    T W + P[(W.grad)W] = 0,
    T = d_s + (W -> (W+y.grad W)/2) - nu Delta.

Use S-periodic s (or an orthogonal rotation-twisted period, using the unitary
rotation to extend the field). On the spatial Fourier side the radial drift
is -1 - (xi.grad_xi)/2. Write xi=e^r omega, omega in S².
For homogeneous Sobolev exponent sigma, the unitary radial coordinate is

    f(s,r,omega) = exp((sigma+3/2)r) W_hat(s,e^r omega).

This follows from the radial Jacobian e^(3r) and |xi|^(2 sigma).
Thus the conjugated free differential expression is

    A_sigma = d_s - (1/2)d_r + nu exp(2r) + sigma/2 - 1/4.

In particular sigma=1 gives +1/4, while sigma=1/2 gives zero. The ordinary
unweighted Fourier constant -1 is NOT the H1 coercivity constant.
Do not impose L2 kinetic energy on W; a 1/|y| tail is compatible with dot H1.
Use the usual homogeneous Sobolev realization in L6, excluding constants.

In L2 of (s mod S,r,omega), or the twisted unitary-periodic variant, define

    E_tau f(s,r,omega) =
      exp(-tau/4 - nu exp(2r)(exp(tau)-1))
        f(s-tau,r+tau/2,omega), tau>=0.

The multiplier composes by splitting the integral of nu exp(2r+tau);
translation has unit Jacobian and the twist is unitary. Hence E is a
strongly continuous semigroup with norm at most exp(-tau/4).
On smooth compact-radial test functions its generator is -A_1.
Define the closed free realization by this generator (no separate global
square integrability of d_s and d_r is required). By the semigroup
resolvent theorem,

    R g = integral_0^infty E_tau g d tau,
    A_1 R = I, R A_1 = I on the generator domain,
    ||R|| <= 4.

The same formula preserves the transverse Fourier subspace, since radial
translation leaves omega unchanged. For the core, integration by parts
gives Re <f,A_1 f> = ||f||²/4 + nu ||exp(r) f||². It extends to the
generator domain by closure/weak lower semicontinuity (at least the
corresponding inequality). This is a free inverse, NOT the inverse
linearized at a nonzero profile. No claim of native kernel acceptance.

### W1b: actual nonlinear source space, no fictitious L2 profile

Use X = C_per([0,S]; dot H1(R³)) with sup norm and the transverse condition;
twisted periods work likewise. For h in C_per dot H^{-1/2}, its unitary
radial coordinate is g=exp(r) h_hat. To apply the above inverse to h,
the H1 coordinate of h is exp(3r/2)g. Along the translated characteristic,
write rho=exp(2r+tau). The multiplier norm is bounded by

    exp(-tau/4) sup_{rho>0} rho^(3/4) exp(-nu rho(1-exp(-tau)))
      = exp(-tau/4) [3/(4 e nu (1-exp(-tau)))]^(3/4).

Its integral is finite (tau^(-3/4) near zero and exponential at infinity).
Substitution z=exp(-tau) gives the explicit bound

    ||T^{-1} h||_X <= K_nu sup_s ||h(s)||_{dot H^{-1/2}},
    K_nu = (3/(4 e nu))^(3/4) Beta(1/4,1/4).

The integral defines a continuous periodic H1 field by dominated
convergence, and solves the free equation in distributions by approximation
of smooth source data and the semigroup identity. Uniqueness in bounded
entire X follows by solving the homogeneous radial transport along
characteristics over an interval of length L, then sending L to infinity
using exp(-L/4). Equivalently use the closed L2-periodic generator and
the distributional transport characterization. The proof does not use
the external numerical certificate.

Homogeneous Sobolev H1 -> L6 and HLS L^(3/2) -> dot H^(-1/2) imply

    ||P[(a.grad)b]||_{dot H^{-1/2}}
       <= C_Sob C_HLS ||a||_{dot H1} ||b||_{dot H1}.

P is an orthogonal multiplier on the homogeneous Hilbert norm.
Thus the actual quadratic Picard map Q(a,b)=-T^{-1}P[(a.grad)b] satisfies

    ||Q(a,b)||_X <= K ||a||_X ||b||_X,
    K = K_nu C_Sob C_HLS.

Every nonzero periodic solution in X has ||W||_X >= 1/K.
This is a scoped classical theorem: the free operator is paid, small-norm
nonzero recurrence is excluded, and the nonlinear mapping is defined.
The large-amplitude zero-forcing problem remains. Do NOT use small-data
contraction to manufacture a nonzero fixed point.

## W2 actual nonlinear discovery

Use normalized shape V and positive amplitude a: W=a V, ||V||=1,
solve T V + a P[(V.grad)V]=0 (equivalently Q(V,V)=V/a). This excludes the
zero solution by construction; record temporal oscillation separately to
avoid falsely calling stationary roots DSS. Nonzero fixed point theorem:
if ||V||=1 and Q(V,V)=lambda V, lambda>0, W=V/lambda is a solution.
No eigenpair existence is implied.

scripts/ns_similarity_galerkin.py constructs 12 polynomial-Gaussian curl
generators (constant and linear vector potentials), removes the linear
dependency, and tests the actual unforced weak similarity equation in
the homogeneous H1 inner product. Pressure vanishes against -Delta of
the transverse test functions. Time derivative uses exact trigonometric
basis; 4K+1 samples avoid quadratic alias into retained harmonics.
Floating Gauss-Hermite integration is exact in polynomial degree, not in
arithmetic. Low-order rapidly decaying Gaussian basis is a baseline only:
it cannot certify the slow far-field tail. Search is not constrained to
the external C19 sector or seeded from external coefficients.

Local diagnostic, nu=1, period=1, K=1, seed=369, two starts, max_nfev=30:
rank 11; orthogonality error 2.8401871965540562e-15; independent 6/8 point
quadrature max difference 4.405364961712621e-13; smallest symmetric
linear eigenvalue 3.749999999999999; normalized residual
3.7500000007988876; amplitude 0.00677831678690701; oscillatory fraction
1.681220856070741e-08; norm error 8.039823762295839e-08.
No finite nonzero recurrent candidate. An earlier unnormalized search
collapsed toward zero; discarded, corrected by explicit normalization.
No inference about absence of physical DSS profiles.

Next: weighted radial tail plus near-core vector spherical/cylindrical
harmonics; retain actual angular representation (C19 if testing that
sector, not a C3 physical replacement). Solve amplitude, period, and
phase on the same nonlinear operator; track residual in a genuine
function-space norm including unresolved temporal/spatial complement.
Retain independent discovery and separately label external-profile replay.

## W3 exact certification target, not just a matrix inverse

On the same nonzero candidate, F(W)=W-Q(W,W). For fixed S,
DF(W)h=h-Q(W,h)-Q(h,W). Use an augmented phase-constrained problem
if time phase or rotational symmetries cause neutral directions; if S
is varied, include its derivative and a genuine parameter/phase equation.
On the appropriate equal-index spaces let J be a bounded injective
approximate inverse for the augmented residual and use x -> x-JF(x).
For a ball radius R, bound
    Y=||JF(x0)||, Z=||I-JDF(x0)||,
    sup ||J(D F(x0+h)-D F(x0))|| <= L ||h||.
Then Y+ZR+L R²/2 <= R and Z+L R < 1 imply unique fixed point in the
ball, hence F=0 by injectivity of J. Nonzero and nonstationary require
separate lower witnesses robust under R. At fixed period the quadratic
estimate supplies L <= 2||J||K; with extra parameters certify the actual
augmented derivative, not this shortcut.
Use existing finite Floquet coarse inverse and Schur complement, but
supply rigorous bounds of physical complement and off-diagonal coupling.
No actual phase-constrained inverse or nonzero certificate yet.

## W4 localization and endpoint

For a smooth DSS profile, cutoff chi_R times W(0) is not solenoidal.
Subtract a divergence correction supported on the transition annulus,
using a genuine annular divergence solver (zero mean source follows
from flux/compact support). This supplies smooth finite-energy initial
data if all hypotheses are proved; it does not solve the evolution.
Prove a same-physical-unforced solution via correction on both R³ and
T³; explicitly pay pressure nonlocality, exterior commutators and
unstable-direction selection. No arbitrary force or numerical forcing
may remain. Existing forced C/D periodization cannot supply this step.

If along a recurrent sequence s_n the profile gradient has a fixed
positive L2 norm on B_R, the physical gradient there has norm
(T-t_n)^(-1/4) times that value. A correction whose local gradient is
o((T-t_n)^(-1/4)) preserves divergence; uniqueness of smooth finite-energy
solutions yields literal breakdown, then existing Clay terminals consume
it. Full two-domain persistence and endpoint hypotheses remain unpaid.

## Controlling schedule

W1/W1b classical free inverse and bilinear estimate: written here; formal
Bishop/Lean realization and exact-head kernel receipts pending.
W2 nonzero recurrent candidate: actual first low-order diagnostic negative;
tail-complete construction open.
W3 certified physical nonlinear inverse: conditional contraction consumer;
actual same-profile phase, inverse and uniform complement open.
W4 unforced localization/persistence: source-specific construction open;
reuse existing C/D terminal semantics, not the forced theorem.
Reverse-test the actual B signed R568/R653 and A continuation hypotheses
on any independently validated profile/localized trajectory, rather than
assuming unrestricted regularity bounds must hold.

## W2b (2026-12-03): stationary leading tail and physical core/exterior Galerkin

Independent search, not external profile replay. Reuse W1/W1b, the
physical Fourier owner and finite scale/recurrence geometry. The legacy
NSFlowMDLTailDominanceLemmaCandidate is only an abstract tail donor.

### Necessary leading-tail constraint (classical, conditional)

Suppose smooth periodic W=U_{-1}+O(r^-3), with U_{-1} homogeneous
of degree -1, smooth angular coefficients, and corresponding
differentiated bounds through the curl, time and diffusion terms.
The rescaled vorticity equation is
    d_s Omega + Omega + (y.grad Omega)/2
      + W.grad Omega - Omega.grad W = nu Delta Omega.
The degree -2 leading vorticity cancels the two algebraic drift terms.
Convection/stretching/diffusion are O(r^-4). Therefore
d_s curl U_{-1}=0. Also div d_s U_{-1}=0 by solenoidality.
Every Cartesian component of d_s U_{-1} is consequently harmonic,
homogeneous of degree -1, smooth on S². Its angular coefficient
satisfies Delta_S² A=0 and is constant. Hence the vector field is
c(s)/r, whose divergence is -c(s).y/r³. Thus c=0. The leading
velocity tail is stationary. This is necessary in the differentiable
expansion class, not a theorem that every DSS field has such an expansion.

### Exact trial fields

For real homogeneous harmonic P of degree d, q=1+|y|², f=q^-a,
define W=curl(P f e_k)=grad(P f) cross e_k.
Take a=d/2 for d>=1 (leading O(r^-1)); a=d/2+1 for d>=0 (core O(r^-3)).
    grad(P f)=f grad P+2P f' y
    Hess(P f)=f Hess P+2f'[(grad P)y^T+y(grad P)^T+P I]
               +4P f'' yy^T
    Delta(P f)=P[(4d+6)f'+4r² f''].
Stable drift:
    (1+y.grad) W = curl((y.grad(P f))e_k)
    y.grad(P f)=P[(d-2a)f+2a f/q].
This evaluates leading cancellation analytically. 42 exact SymPy
checks passed (six identities on seven polynomial/exponent cases);
source scripts/check_ns_similarity_tail.py, blob
debd685903abd83cff14994e9137222a3dcd0973.

Test actual PDE against -Delta W_i to eliminate pressure. H1 Gram
whitening uses core first, then orthogonalizes tail against core, so
oscillatory core coefficients do not introduce leading tail.
Compactify radial integration via t=r/(1+r), use Gauss-Legendre
polar cosine and uniform azimuth; radial orders 36 and 48 independently
compare linear and quadratic entries. Floating quadrature is diagnostic.
Test all retained spatial modes at each retained temporal harmonic,
including oscillatory tail test directions absent from the trial space.

### Hard shape, phase, period and temporal complement

For raw coefficient vector z, steady/oscillatory split, N=||z||,
o=||z_osc||, m in (0,1), b=sqrt(1-m²), set
    V_steady=b z_steady/N
    V_osc=sqrt(m²+b² o²/N²) z_osc/o.
On N,o>0 this has unit norm and oscillatory fraction >=m identically.
It excludes the degenerate chart boundary and arbitrarily small
oscillations. Solve for positive amplitude and period through log
parameters, reference phase slice, analytic quadratic/period/chart
Jacobian. Independently probe generated temporal harmonics K+1..2K.
This does NOT control unresolved spatial modes or a continuum norm.

### Executed local diagnostic

Source scripts/ns_similarity_tail.py, blob
8264b2397a35c7470c373f95caeabc4f45cdc2af. Reproduce:
    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python scripts/ns_similarity_tail.py --radial 36 --degree 1 --harmonics 1 --starts 4 --max-nfev 90 --output receipt1.json
    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python scripts/ns_similarity_tail.py --radial 36 --degree 2 --harmonics 2 --starts 3 --max-nfev 80 --output receipt2.json
Both nu=1, seed369, initial period 1, period box [1/4,4], amplitude
box [exp(-5),exp(8)], minimum oscillatory fraction .1.

| metric | degree1 K1 | degree2 K2 |
|---|---:|---:|
| spatial rank | 19 | 49 |
| core rank | 11 | 26 |
| tail rank | 8 | 23 |
| radial quadrature crosscheck max | 3.268496584496461e-13 | 6.252776074688882e-13 |
| H1 orthogonality error | 2.932857396168621e-15 | 6.737278929804752e-14 |
| symmetric free operator min eigenvalue | 1.115889531975929 | 0.615935209151616 |
| Jacobian directional error | 1.3021710563362411e-9 | 2.1664127930977682e-9 |
| best normalized projected residual | 1.396435890946365 | 0.813297601024881 |
| discarded temporal residual (same spatial tests) | 0.0012215968437722488 | 5.864153876675649e-7 |
| unit shape norm error | 0 | 0 |
| oscillatory fraction | 0.10000000000007282 | 0.1000782626944104 |
| phase error | 0.001221354116935115 | 0.0002359630447167632 |
| positive amplitude | 8.84909030061123 | 1.0296463997937475 |
| selected period | 2.0251492223995133 | 2.6711847684786973 |
| finite root | false | false |

Preliminary soft normalization allowed shrinkage; corrected by hard
chart. Both final runs seek the imposed oscillation floor. The second
improves the finite objective but changes both test spaces: no
convergence or existence claim. Gaussian run is a different negative
control. Compact results and exact source committed; full floating
coefficient/Gram-change JSON reproducible, not committed as a certificate.

### Next controlling construction

- Nested radial families q^(-d/2-j), j>=1, high angular harmonics;
  preserve static leading tail; separate actual C19 sector from
  unrestricted search. Add spatial holdout and continuum defect norm.
- Generate branches by controlled homotopy/temporary explicit forcing,
  find actual complex linearization eigenpairs, continue periodic
  branch with phase and drive homotopy/force to literal zero. No
  promotion of forced or stationary intermediates. Viscosity alone
  can be scaled out, so do not treat it as an independent bifurcation
  parameter without a fixed-scale constraint.
- Reuse W1 inverse and W3 nonlinear certification only on a real
  nonzero candidate. W4 unforced localization remains unpaid.

No native kernel checks, no CI, no Clay promotion.
