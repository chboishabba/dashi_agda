# TG182 — actual coupled neutral propagation on fixed open SU(2) Wilson patches

14 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry PR #1589
b1b4a36c6a9ba2b8d23c2e21159623419fc456ef. Reuse [TG181](YMClayP408MagneticBlockSaturation20261214.md),
[TG173](YMClayP408ElectricClusterCut20261214.md),
[TG179](YMClayP408ElectricVisits20261214.md), [TG177](YMClayP408OuterShellResummation20261214.md)
and [TG143](YMClayP408TerminalBandCut20261214.md). Original Wilson,
Confinement of quarks, Phys. Rev. D 10 (1974) 2445, DOI
10.1103/PhysRevD.10.2445; Lüscher DOI 10.1007/BF01614090.
Classical compact-group tree gauge, Laplace asymptotics, Gaussian
integration, Mehler/Hermite spectral theory, min-max and Wick's formula.
Related Hamiltonian single-plaquette weak-coupling work: A new basis
for Hamiltonian SU(2) simulations, arXiv:2307.11829; Carsten Urbach,
Dynamics in hamiltonian lattice gauge theory: approaching the continuum
limit with partitionings of SU(2), DOI 10.1140/epjc/s10052-025-15120-x.
These concern Hamiltonian formulations; no Hamiltonian limit or gap
is imported here. Preserve donor, JMD and reviewer attribution under
Docs/SourceAttributionPolicy.md. New DASHI application: the explicit
isotropic Euclidean row limit and gauge-invariant neutral covariance
for a coupled finite open rectangle. This is a reduced original
Wilson geometry, not the four-dimensional periodic Clay carrier.

## NP1. Exact tree quotient of the full reduced Wilson row

Fix L by W elementary squares of a planar open rectangular spatial
lattice, with one time direction, defining SU(2) and action
s(U)=1-Re tr(U)/2. Keep all of its spatial links and plaquettes and
all temporal plaquettes of its row, with open spatial boundaries
and no exterior interactions. This is a finite (2+1)-dimensional
Wilson subsystem, not a conditional law on a patch of a 4D torus.

Let E be the oriented edges, m=L W the cycle rank. Choose the tree
consisting of all horizontal edges and the left vertical column.
The rooted based gauge group fixes the tree links to identity,
with probability product Haar on the m remaining chord coordinates.
This follows by sequential Haar changes along the tree. The only
remaining gauge action is simultaneous conjugation at the root.
Write B for the m by |E| signed fundamental cycle matrix (identity
on chords), F for the signed elementary face-edge incidence matrix,
A=F restricted to chords, so F=A B. A is unimodular (each row of
faces is the difference of successive chord cycles). In particular
A is invertible. Set Sigma=B B^T and H=A^T A.

Normalize the original electric link convolution by its scalar
Haar integral: k_beta(g)=exp[-beta s(g)]/z_beta. This changes only
the common transfer scalar, not eigenvalue ratios or normalized
expectations. On the full edge Hilbert space the electric row is
independent central convolution on every edge; it commutes with
site gauge transformations. The based quotient inherits exactly
that operator, not independent convolution on the chords.
The magnetic half is M_beta(U)=exp[-beta sum_p s(U_p)/2].
Keep the full K_beta=M_beta C_beta M_beta and restrict to the
root-conjugation invariants. No raw character cut, weak coupling
between blocks or dropping of TG181's magnetic return.

To see the chord transition explicitly, start in the tree-fixed
representative. Draw independent g_e of density k_beta and left
multiply every link. Regauge using only the updated tree links
with root frame identity. Conditional on all tree multipliers,
the updated chord variables have a product density consisting
of translated k_beta's (left and right translates by the tree
frames and original chord values). Hence the unconditional
electric quotient kernel is this product averaged against the
actual independent tree multipliers. This representation has
exact Haar normalization and preserves the full shared-tree
dependence. It is self-adjoint and positive because the original
central convolution is so, and the quotient is its invariant
restriction. Positivity of the defining Wilson convolution also
follows from its character series.

## NP2. Operator-norm controlled weak-coupling limit

Keep L,W fixed. Use unit imaginary quaternions for Lie coordinates:
U_e=exp(x_e/sqrt(beta)) on each chord, |x_e|<pi sqrt(beta), with
the central exceptional point a Haar-null set. Scale the Haar
density into Lebesgue measure using its square-root Jacobian
(unitary onto the expanding chart, extend by zero outside).
The same transform is conjugation-equivariant.

The rescaled single-link probability density converges to the
standard 3D Gaussian. Indeed s(exp(x/sqrt(beta))) =
1-cos(|x|/sqrt(beta)), beta*s -> |x|^2/2, and
1-cos(theta)>=2 theta^2/pi^2 on [0,pi]. The Haar chart density
is bounded and tends to its positive value at zero. Dominated
convergence proves beta^(3/2) z_beta tends to the corresponding
positive Gaussian integral times the Haar chart constant. It
also proves total variation convergence of the rescaled noise
density. In particular sup k_beta <= C beta^(3/2).

Given the rescaled tree noise, the chord transition from x to y
has, to leading order, increment B times the independent edge
noises (one independent copy per Lie coordinate). This follows
by differentiating the literal tree-path products at the identity;
inverse edges contribute the negative incidence. More explicitly,
the conditional translated chord densities, after rescaling, tend
pointwise for fixed x,y and tree noise to the product of standard
Gaussian densities of the chord innovations with the tree-path
linear shifts. Each is uniformly bounded by the preceding
normalization estimate. The tree noise law converges in TV, and
dominated convergence for its limiting Gaussian law integrates
the translated densities. The result is the normalized Gaussian
transition of covariance Sigma tensor I_3 and mean x. The two
square-root Haar Jacobians in the kernel transform give the same
limiting Lebesgue normalization; each is uniformly bounded after
extracting the factor beta^(-3m/4). The scaled electric kernel
is thus uniformly bounded, with a constant allowed to depend on
the fixed patch.

The plaquette holonomies have differential A on the chord chart,
so the scaled magnetic half tends to exp[-x^T(H tensor I_3)x/4].
For a bound on the whole chart note that the only configuration
of zero magnetic action on the tree quotient of an open rectangle
is all chords identity (fill each loop by faces, or use consecutive
rows of plaquettes). Near that point the magnetic Hessian is
positive definite since A is invertible. By compactness, away
from that point the action is bounded below by a positive constant;
the sum of squared chord angles is bounded above. Combining gives
sum_p s(U_p) >= c_(L,W) sum_e theta_e^2 with c_(L,W)>0.
Consequently the scaled magnetic halves are bounded by
exp(-c_(L,W)|x|^2/2), uniformly in beta on the entire chart.

The full scaled K_beta kernel is therefore dominated in squared
absolute value by an integrable product of Gaussians in x,y,
independent of beta at fixed L,W. Pointwise convergence just
proved and dominated convergence yield Hilbert-Schmidt, hence
operator-norm, convergence to

  K_inf(x,y)=g_(Sigma tensor I_3)(x-y)
      exp[-(x^T(H tensor I_3)x+y^T(H tensor I_3)y)/4].

The equivariant unitary chart transform and extension by zero
permit restriction to the SAME root-conjugation-invariant space;
the extra complement is just zero operator. The min-max theorem
then transfers each fixed ordered eigenvalue to that of K_inf.
The top eigenvalue is positive, simple (strictly positive kernel);
the finite-beta top and its normalized positive vector converge
by the isolated spectral projection argument. This is a genuine
full-row limit for a fixed reduced Wilson patch, not just a
Taylor expansion of its action or a truncated matrix experiment.
No uniformity as L,W grow has been proved.

## NP3. Exact neutral spectral ratio after full magnetic coupling

Whiten x=Sigma^(1/2) z, including the unitary constant Jacobian,
and orthogonally diagonalize D=Sigma^(1/2) H Sigma^(1/2).
Its positive eigenvalues d_i are the squared singular values of
A Sigma^(1/2), hence those of F F^T. Each spatial mode has three
colour components and Gaussian kernel proportional to

  exp[-(z-z')^2/2 - d_i(z^2+z'^2)/4].

Mehler's formula gives its one-quantum ratio
  r_i=1/(1+d_i/2+sqrt(d_i+d_i^2/4))
     = exp[-acosh(1+d_i/2)].
Indeed the kernel's cross-to-diagonal ratio is matched by
2 r_i(1+d_i/2)=1+r_i^2. The Gaussian ground exponent
is kappa_i/2 with kappa_i=sqrt(d_i+d_i^2/4).
Tensor products give all eigenvalue ratios prod_i r_i^(n_i),
where n_i counts the Hermite degree over the three colours.
The vacuum is invariant. The degree-one modes transform as
copies of the adjoint SO(3) vector, and contain no scalar.
The degree-two Hermite trace in ANY mode is a root-conjugation
singlet; subtract its vacuum mean. Therefore the largest
nonvacuum eigenvalue ratio in the physical invariant space is
exactly max_i r_i^2. All higher total degrees have ratio no
larger since every r_i is in (0,1).

For the rectangle F F^T has diagonal 4 and -1 on neighbouring
faces, zero otherwise. Its eigenvectors are the tensor sine
basis with eigenvalues

  d_(k,l)=4-2 cos(pi k/(L+1))-2 cos(pi l/(W+1)).

Hence, writing d_min=d_(1,1),

  lim_(beta->infty) [-log(lambda_1(K_beta)/lambda_0(K_beta))]
      = 2 acosh(1+d_min/2) > 0.                        (NP1)

Here lambda_1 is the largest nonvacuum physical eigenvalue.
For a single square d_min=4, ratio tends to
(3-2 sqrt(2))^2=17-12 sqrt(2), log gap 2 acosh(3).
This proves a strictly positive fixed-patch, dimensionless
row gap for all sufficiently large beta (threshold depends
on patch). It is not a uniform four-dimensional physical gap,
nor a floor for every excited-to-excited thermal pair.

## NP4. Actual neutral marked propagation in the fixed-patch limit

Use the original calibrated plaquette mark h_p=beta s(U_p).
At fixed x it tends to |(A tensor I_3)x|_p^2/2, and throughout
the chart it is bounded by C_(L,W)|x|^2, by the chord product
triangle inequality for angles and 1-cos(theta)<=theta^2/2.
The scaled normalized ground vector obeys a uniform Gaussian
bound by its eigenvalue equation, the uniform electric kernel
bound, the Gaussian magnetic cap and Cauchy-Schwarz; its
eigenvalue is bounded below by convergence. Thus h_p times
that vector converges in L2: first on bounded chart balls by
operator convergence of the ground vector and bounded uniform
local mark convergence, then use the uniform Gaussian bound
to pay tails. Center by the same ground expectation. For
each fixed integer n>=0, the actual vacuum connected
covariance at row separation n converges by operator-norm
convergence of the normalized row and the marked vectors.
This is a stationary ground-state assertion on this patch,
not the selected-periodic TB2 ordered limit.

Let U diagonalize F F^T. The face-linear variables of each
colour in the whitened chart have limiting stationary two-time
covariance

  C_n = U diag(d_i r_i^n/(2 kappa_i)) U^T.

This follows from the singular-value factorization of
A Sigma^(1/2) and the Gaussian ground-state transform of each
Mehler factor. The three colours are independent in the full
Gaussian representation; the quadratic marks are invariant,
so their matrix elements are the same on the physical space.
Wick gives for all faces p,q

  lim_(beta->infty) Cov_vac(h_p(0),h_q(n))
       = (3/2) (C_n[p,q])^2.                          (NP2)

In particular the lowest mode is seen by every face: its sine
eigenvector is strictly positive in the interior face inventory,
and at large n the leading covariance is the positive coefficient
(3/2)(d_min/(2 kappa_min))^2 U[p,1]^2 U[q,1]^2 r_max^(2n).
This supplies a genuine connected neutral magnetic propagation
formula on the fixed open-patch limit. It retains coupling
through the complete incidence matrix, not a product of
single-square scalar responses.

## NP5. Exact limitation and controlling remaining B2/L5

For L=W, d_min=8 sin^2(pi/(2(L+1))) and the limiting row log gap
is asymptotic to 2 sqrt(2) pi/(L+1). Thus the fixed-patch limiting
gaps themselves have no positive lower bound independent of size.
For strips W fixed there IS a positive bound on the limiting
row gap, but the convergence threshold in beta may depend on L.
Taking beta to infinity first at fixed patch is not the joint
physical mesh/volume limit. In physical units divide row gap
by the time spacing a; the displayed size dependence alone
cannot exclude a positive physical gap or prove gaplessness.
The open rectangle is not the full periodic 3D spatial carrier:
external plaquettes, flat holonomy moduli, long-range correlated
neutral fields and nonuniform nonlinear remainder estimates
are not paid by the fixed-patch compactness argument. In particular
the compactness constant c_(L,W), Gaussian domination constant
and weak-coupling convergence threshold are not uniform.

Forward: exact full Wilson magnetic coupling on this reduced
family, with real neutral singlet propagation in NP2.
Requirements: on the original four-dimensional retained law,
control the actual nonperturbative collective neutral response,
including the long-wavelength sector and the original signed
OS4 endpoint. The above physical-mode calculation is a
calibration/negative control against inferring uniform physical
coercivity from finite-patch gaps, not a replacement for P.408.
Backward: TG143/P.408 common physical rate remains OPEN. No
new compulsory gate or assumed lower magnetic Hessian; both
Clay flags false and TG141 OG5 unchanged.

## Verification

Local single-thread timeout 90s Python
[scripts/check_ym_tg182.py](../../scripts/check_ym_tg182.py):
18,712 exact rational/integer assertions and 192 floating checks
PASS. All L=1..8, W=1..6 literal rectangular edge/face incidence
identities, unimodular tree maps, tensor sine spectra, Mehler
matching, neutral Wick coefficient, mode visibility, positive
covariance matrices. The original reduced single-square transfer
was evaluated with 144/192 character basis and 576/768 Gauss-Jacobi
nodes at beta=2..512; convergence to 0.0294372515 is diagnostic,
not interval enclosed. At beta=512 the ratio is 0.0294865856688.
The initial smaller nested basis failed the requested agreement
at beta=512; increased both orders and reran all checks.
Executed Git blob c72fa3ea048ae34c0869b2fe92e36aa8e47cef95.
Local visualization generated and inspected. No independent
verification of the analytical operator limit, full 4D numerical
integration, CI, kernel replay or master mutation. Scalar Lean
arithmetic is source-written only.
