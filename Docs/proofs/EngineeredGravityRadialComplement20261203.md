# W57 — Local scalar mass response and radial coarse/complement enclosure interface (3 Dec 2026)

Scope: W56 time-symmetric spherical energy-Casimir lower form; exact analytic simplification and conditional all-directions complement inequality on a finite Dirichlet interval, evaluated numerically. Not certified radial coercivity on the physical half-line, nonspherical/dynamical stability, or prepared current continuation. Audited W56 head 468bd77ca33458be412e7987ae7291cb50995365, proof ffc772d9c49dbe8d9b9558ef7376fa7fbc267c98 and source. Local W51 and W56 scripts matched blobs a54aab98eed1f9846d35e37d8d9f5d557468dc58 and 05bea7c5a8e5c88abb48e2439c10f5c617b09f81. Targeted default-branch search for coarse/complement Schur methods returned NS proof-control and provenance donors, not an identified radial owner; not exhaustive. Standard integration by parts, nodal interpolation, Dirichlet Poincare and Hilbert-space Schur bounds are prior mathematics; retain W50–56 attribution.

## 1. Exact local elimination

Use W56 notation W=N/sqrt(F), a=m_KK m_KK'/e, J=int f0 a(1-p_r²/e²), A2=int f0(e²-p_r²)²/(4e³). Background scalar equation (r²WF q')'=r²W(S+V'). Thus the integrand in the scalar-sourced linear mass response is (r²WF q' eta)'. With vanishing lower boundary term,
U_eta=-r q' eta.
This holds for regular exact center or a lower Dirichlet scalar endpoint and corresponding zero scalar mass perturbation there. No general Volterra solve needed for this part. In the exact mixed field of W56, integration by parts in the adjoint tail gives
B_eta=N[(a+r q'(e-p_r²/e)/2) eta - (e/2) int_r^infty (s(J+2 A2 s q')/F-2(s q')') eta ds].
Boundary term at infinity vanishes for compact support and suitable decay. In the pure scalar block, integrate -2 r³ W F q'^2 eta eta' by parts. Write
G=int r²W [F eta'^2+Veff eta²] dr,
Veff=V''+int f0 e_qq -r q' J-A2 r² q'^2-F q'^2-r(F nu'+F'/2)q'^2+2r q'(V'+S).
These are exact background identities. With y=r eta, A=WF=N sqrt(F), D=W Veff+A'/r, d=(J+2A2 r q')/F-2(q'/r+q''), define ell=a+r q'(e-p_r²/e)/2. Integration by parts in the gradient gives
G=int (A y'^2+D y²) dr,
B_y=N[ell y/r-e/2 int_r^infty d(s)y(s) ds].
The boundary term -A y²/r vanishes for regular center and decay (or Dirichlet endpoints). No derivative of y appears in the mixed field. The kinetic norm and a0 bound remain as W55–56, not reinterpreted as certified on the exact background.

## 2. Finite interval complement theorem

On I=[r_left,r_right], choose H0^1(I) with norm ||y'||_2. For the finite-domain test scalar y vanishes at both endpoints, and the kinetic sector and its constraint are evaluated on the truncated occupied interval. Use the W56 lower form L[y]=G[y]-||(I-Pi0)B_y||²/a0, for the conditional invariant projection and a0>0. Pick c<=inf A, then L dominates Ltilde=c||y'||²+int D y²-||(I-Pi0)B_y||²/a0. Partition I into cells I_j of widths h_j, coarse space V of continuous piecewise-linear nodal functions with zero endpoints. Interpolate y=yc+z, z zero at every node. Exact derivative orthogonality follows since yc' constant per cell and int_Ij z'=0. Thus ||y'||²=||yc'||²+||z'||², and ||z||_L2(Ij)<=h_j/pi ||z'||_L2(Ij).

For mixed norm define nonnegative b0=int C N² ell² d³p/sqrt(F), b2=r² int C N² e² d³p/(4 sqrt(F)), and b1=-r int C N² ell e d³p/(2 sqrt(F)); all zero outside occupied matter. Then ||B_y||²=int[b0 y²+2 b1 y t+b2 t²] dr, t(r)=int_r^r_right d y. Let
dcomp²=max_j (h_j/pi)² sup_Ij |D|,
bloc=max_j (h_j/pi) sqrt(sup_Ij b0),
btail=sqrt(int b2)*sqrt(sum_j (h_j/pi)² int_Ij d²),
bcomp=bloc+btail.
Local Poincare and Cauchy-Schwarz imply int |D|z²<=dcomp²||z'||² and ||(I-Pi0)B_z||<=||B_z||<=bcomp||z'||. No discretization of the complement required. For coarse basis with derivative stiffness M and local D matrix Gd, absolute D matrix Gabs, mixed Gram K and invariant-projection Gram P, take
gamma_c<=lambda_min(c M+Gd-(K-P)/a0,M),
gc>=lambda_max(Gabs,M), bc>=lambda_max(K-P,M).
Then gamma_z=c-dcomp²-bcomp²/a0 and cross<=sqrt(gc dcomp²)+sqrt(bc)bcomp/a0. For X=||yc'||, Zc=||z'||, L>=gamma_c X²+gamma_z Zc²-2 cross X Zc. Positive gamma_c,gamma_z and cross²<gamma_c gamma_z imply coercivity with coefficient lambda_min([[gamma_c,-cross],[-cross,gamma_z]]) in derivative norm. All bounds must be certified for this conclusion; sampling alone gives a diagnostic. This is a sufficient all-directions finite-interval test conditional on the kinetic bound and exact background/measure assumptions, not a finite-dimensional eigenvalue claim alone.

## 3. Executed numerical evaluation

scripts/check_engineered_gravity_w57_complement.py ran locally OPENBLAS_NUM_THREADS=1 timeout 90 python, exit 0. Exact remote/local Git blob 313e7e061c1d872729af01c30a80a325be1ff82a; exact W51 dependency matched a54aab98eed1f9846d35e37d8d9f5d557468dc58. Four background BVPs n=3,4, f=.1,mu=.2,qe=.001,L=50,eps=5e-6,tol=1e-8,64 momentum nodes. Selected finite interval [eps,6] with y=0 both ends; 48 cells in matter and 32 outside, 79 coarse degrees. Local 24x12 momentum quadrature fixed; 16/24 samples per cell, composite trapezoid Gram and Simpson/Volterra coefficients. Independent E,L² quadratures 32²/48²; orbit radial turning-point map subdivided at nodal breakpoints with 6 Gauss nodes per segment. The orbit mean and square use W55–56 measure. Initial development runs exposed a profile-unpacking error and too-coarse orbit quadrature; corrected, refined and reran. Fine sampled diagnostics:
n=3: a0=.951711281567763, c=.9997943748975274, local/orbit mixed Gram discrepancy .0014863109729465784, gamma_c=.4195820990871474, gamma_z=.9967244222942455, cross=.04613179526295252, lower=.4159179824585764, dcomp²=.00009850527952314826, bcomp=.05317856655275316.
n=4: a0=.9520399055917719, c=.9997950788207257, discrepancy .0014866361804394554, gamma_c=.4197434530647154, gamma_z=.9967259638237823, cross=.046118870187679545, lower=.4160803748843182, dcomp²=.00009850524848652584, bcomp=.053180250323507205.
Coarse quadrature lower values .4159102512897684/.4160726450543759; maximum change 7.732e-6. This is numerical evidence for a sufficient complement criterion, not a certified bound. Sample extrema are not rigorous sup/inf, coarse matrices and orbit integrals not enclosed, momentum quadrature held fixed, single turning interval assumed for sampled orbits, omitted central kinetic phase volume and tail not enclosed. Finite scalar interval has Dirichlet traces at eps,6, so it does NOT cover arbitrary regular-center or half-line perturbations. W56's Gaussian profiles and norm are different, no direct monotonic comparison of eigenvalues.

## 4. Route to half-line certificate and remaining gates

On regular half-line use y(0)=0 and massive norm int(y'^2+mu² y²). For a finite nodal partition ending Rcut, use the minimum-norm interpolant solving y''=mu² y within each cell, joined to y(Rcut) exp[-mu(r-Rcut)] outside. This makes the complement orthogonal in the massive norm, including an arbitrary H1 exterior function vanishing at Rcut, without imposing zero outer trace on total y. Subtract baseline c massive norm with c<=inf A and replace D by D-c mu². The inner cell Poincare estimates remain valid; exterior L² complement <=mu^-1 times massive norm, with tail contribution bounded by mu^-2 sup_{r>=Rcut}|D-c mu²| and mu^-2 int_{Rcut}^infty d² in the corresponding squared coefficient estimates. Local b0,b2 vanish beyond matter. Need enclosures of actual regular background, a0, tail and orbit Gram, then evaluate coarse/complement criterion in this new norm. This half-line extension is a mathematical interface, not an executed certificate.

No advancement claimed for dynamical momentum/nonspherical constraints, W54 prepared family, actual augmented spectrum/rates, W42 kinetic pressure-supported equilibrium, invariant receiver/preparation/work. No CI, formal kernel or physical promotion. All twelve programmes and 36 terminal obligations retained.
