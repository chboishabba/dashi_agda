# GB11 — isotropic clock audit of TG142's coupled strip

15 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry 0bf563a3
(PR #1589 mergeability false at inspection). Reuse TG140–143, GB9–10,
original Wilson transfer and scripts/check_ym_joint_wilson.py.
Standard spectral calculus, Gaussian lattice dispersion and finite
matrix perturbation are prior mathematics. Preserve Wilson/Luscher/
Balaban, original JMD, donor and reviewer attribution. No new
four-dimensional compact-simple-group gap claim.

## 1. Literal spectral weight and clock
On the TG141 slice carrier, K psi_i=lambda_i psi_i, b even, original
pads u,v, Z=Tr K^(2ell):
 X_ik=lambda_i^(u+b/2) lambda_k^(v+b/2)
       (lambda_k^b-lambda_i^b) H_ik/sqrt(Z);
 Y_ik=lambda_i^u lambda_k^v (lambda_i^b-lambda_k^b)^2 H_ik/sqrt(Z).
With omega_ik=|X_ik|²/D on nonzero modes, normalized lambda_i=
exp(-a_t E_i), the exact E/D is
 sum omega_ik 4 sinh²(b a_t (E_i-E_k)/2).
The actual D=||f||²_pi_ell (equal-arc original law), NOT pi_*.
TG142 attains E in the reflected cost Gram, not necessarily
||r||²_pi*=E. Full overlap residual lower floor is sufficient, not
necessary. GB9 fixture Q=.04; factor four not absorbed in Q.

The original isotropic endpoint has beta_space=beta_time=beta,
a_t=a_s=a and physical contrast b a fixed (up to admitted rounding),
with the original ordered mesh, physical smear, pads and volume.
TG142's finite anisotropic control uses t=exp(-beta_time),
exp(beta_space)=1+t/2, b=2, fixed pads. Thus beta_space~t/2
goes to zero and beta_time goes to infinity, and there is no
fixed physical clock. This particular trajectory is not admissible.

## 2. Exact isotropic substitution in the same finite strip
Retain all original seven-edge temporal assignments, both squares,
enclosing six-loop, and flux order (++,+-,-+,--). Set beta_space=
beta_time=-log t. Remove only common scalar factors. With tau=
(1-t²)/(1+t²), the temporal convolution C has Walsh eigenvalues
1,tau^4,tau^4,tau^6. The spatial factor after scalar normalization
is M=diag(1,t,t,t²), so K=M C M. K tends to the rank-one ++
projection, not the identity as in the TG142 anisotropic trajectory.
For the antisymmetric mixed-state vector (0,1,-1,0), exact
eigenvalue lambda_a=t² tau^4=t²-8t^4+O(t^6).
On symmetric middle vector (0,1,1,0)/sqrt(2), diagonal entry
is t²(1+tau^6)/2=t²-6t^4+O(t^6).
Couplings to ++ and -- are O(t³) and O(t^5) respectively,
with leading ++ coefficient 3 sqrt(2)t³. The other two diagonal
entries tend to 1 and have order t^4 respectively. Schur elimination
at the middle root gives only O(t^6) correction, so
lambda_s=t²-6t^4+O(t^6).
Hence log(lambda_s/lambda_a)=2t²+O(t^4): even this isotropic
finite strip has a near-degenerate excited pair. At fixed b its
contrast factor is O(t^4). It need not dominate the marked norm.

Exact polynomial coefficient checks, original b=2, H=P-Q,
equal fixed pads p=0,1,2 (common normalization omitted):
 D=144 t^(4p+10)(1+O(t²)),
 E=144 t^(4p+6)(1+O(t²)).
So E/D~t^-4 on these three isotropic fixtures, unlike the
anisotropic TG142 E/D~(18/5)t² for this mark. All displayed
coefficient orders are exact at these tested pads; no extrapolation
to arbitrary pads or a growing lattice. Common scalar choices
and Z cancel in E/D. The near-degenerate pair is not the leading
weighted response in these fixtures. This strip is Z2, not a
compact simple Lie group, not four-dimensional, and has fixed
lattice steps. Equal coupling here does not make the strip a
full hypercubic model.

## 3. Actual remaining physical input
For fixed physical b a_t=h_b, a uniform marked far share
sum_(h_b |E_i-E_k|>=eta) omega_ik >= m_G>0 for common eta>0
would yield E/D>=4 m_G sinh²(eta/2). This is the existing
TG143 far-band sufficient route, not a new mandatory gate.
Slow E/D forces every such far share to vanish. A mere nonzero
finite-cutoff share or a qualitative spectral crossing is
insufficient. Near-degenerate excited pairs alone also do
not imply a soft late physical witness: the original pads,
vacuum dominance at its admitted scope, and mark overlaps matter.
The 4D Wilson equality of plaquette weights is a symmetry of
the action, not a positive mass parameter. For example the
hypercubic massless Gaussian scalar dispersion
omega_a(p)=2/a asinh(sqrt(sum_i sin²(a p_i/2))) permits physical
energies tending to zero as p->0 at fixed physical time.
This is a different theory (not compact-simple YM); it shows why
isotropy and a common clock alone cannot imply coercivity.
The actual non-Abelian interacting far-share or an alternative
P.408 exclusion must supply the missing positive margin.
No full-space score bound, observer extension, spectral inverse,
or additional compulsory route introduced. Both Clay flags false.

## Verification
Local OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 timeout 90s
python scripts/check_ym_isotropic_strip_clock.py: 49 exact
assertions PASS, executed blob 0ae47248cb9cc817f226d33b29953b9ab9844bfe.
Original electric Walsh factors, exact antisymmetric eigenvalue,
symmetric block coefficients, three fixed-pad polynomial leading
coefficients, and spectral mixture inequalities. No continuous
Wilson equilibrium, all-group physical proof, Lean/Agda kernel or CI.
