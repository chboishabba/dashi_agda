# GB15 — literal signed mark on centre lift and continuous centralizer-column return

15 December 2026. Entry ad4eb5ad mergeable, PR #1589.
Johl Brown / DASHI, ChatGPT-assisted. Reuse SY1/SY3–4, BA91–94,
GB13–14, PM58 (Bessel calculus), TG177 and original P.408.
Standard compact group Fourier projection, maximal temporal-tree
Haar change of variables, conditional expectation and von Mises/Bessel
integrals are prior mathematics. Preserve original Wilson/Luscher/
Balaban, JMD, source donor and reviewer attribution. No new mandatory
observer or continuous-column programme, no physical gap claimed.

## 1. Actual SY1 signed product on maximizing lift

For each literal orientation use A_q=(1+q)F_0-F_(-k)-qF_k and
B_q=G_r-(1+q)G_(r+k)+qG_(r+2k), F_Q=A_q B_q.
Retain other reflected-adjoint orientation and exact original
coefficients when needed. Column centre action commutes with time
translations. The fixed BA91 calibrated finite polynomials admit
character projection F_Q(zU)=sum_chi chi(z) F_(Q,chi)(U).
Product characters multiply; there is no assumption that each
factor is individually centre neutral. On a good orbit choose
maximizing z_*. The exact uniform maximizer lift average is
 Fbar_Q^*(O)=sum_(chi trivial on ker delta) chi(z_*) F_(Q,chi)(U).
On a frustrated/tied orbit average this expression over all
maximizing fluxes using any representatives. Flat signs remain
in that averaging. Contractible closed loop marks are invariant
under flat signs by the projected spatial cycle coboundary
identity; no such assertion for winding or arbitrary marks
without checking their characters.

The exact score is Cov_(mu_beta^*)(F_Q,A_*) =
Cov_(nu_beta^*)(Fbar_Q^*,A_*). Write B_Q=||F_Q||inf.
On good orbits A_*=sum_P |T_P|, on bad orbits
 |A_*-sum |T_P||<=2MNp.
Thus the difference from sum_P Cov(Fbar_Q^*,|T_P|)
is bounded by 4 B_Q M Np nu_beta^*(bad).
By GB14 TV and original B0 this is superpolynomial at fixed p
under BA91/93. On the actual original law the comparison error
for derivative is <=6 B_Q M Np (B0+B1).
No independent column marginal or reflection positivity of
the maximized law assumed. The remaining covariance is signed
and continuous. Time-translation covariance of the centre
maximizer law follows from invariance of the maximizing set
and uniform lifts; does not furnish a small connected cumulant.

## 2. Exact original continuous centralizer rotations (SU2)

Work on the ORIGINAL law at s>0, then use GB14's comparison
at isotropy to return to the requested quotient score.
Do not assert conditional product structure of maximized law.
Fix maximal temporal trees at each spatial site (set temporal
links to identity except last seam P_x). This is the usual
triangular Haar change of variables on the original torus:
Haar measure for remaining spatial links U_e(t) and P_x and
integrated gauge variables; gauge-invariant marks transported
with the change. Temporal action for e:x->y is
 sum_(t<M-1) ReTr(U_e(t) U_e(t+1)^*)/2
 + ReTr(U_e(M-1) P_y U_e(0)^* P_x^*)/2.
For each e choose a measurable unit imaginary quaternion n_x
parallel to Im P_x (arbitrary fixed axis at central P_x).
g_e(phi)=cos(phi)+n_x sin(phi) commutes with P_x.
Simultaneously left multiply every U_e(t) by g_e(phi), leaving
all other columns and P unchanged. Every temporal term is
unchanged, including seam by commutation and trace cyclicity.
The action on a column is free; conditional Haar along circle
orbits follows from original product Haar invariance at fixed
P. This is not a physical gauge transformation; it changes
spatial plaquettes and is an exact continuous integration.

Choose deterministic spatial edge colour class I with no
two sharing a spatial plaquette. On a nonaliased side >=3
each edge belongs to four spatial plaquettes and has 12 distinct
conflicting edges; 13 colours suffice. This is spatial column
conflict, not the 4D one-link 19-colour graph.
On the quotient O_I by the product of these circle actions
(and conditioning on P), choose measurable representatives.
Each affected spatial plaquette has exactly one rotated column;
its trace is linear in cos(phi),sin(phi), including inverse
orientation. Thus
 A_sp=A_other(O_I)+sum_(e in I) r_e cos(phi_e-psi_e),
r_e=sqrt(a_e²+b_e²), a_e,b_e from full 4M incident traces
at angle 0,pi/2. A_other,r_e invariant; psi_e fixed relative
to representative, arbitrary if r_e=0.
Original conditional angle law is product of
 exp(s r_e cos(phi_e-psi_e)) dphi_e/[2pi I0(s r_e)].
Exactly integrating gives original marginal factor
 exp(s A_other) prod_e I0(s r_e) on its fixed temporal-only
quotient base. No independence of different colour marginals;
integrate one class at a time on original law, do not multiply
separate class factors or treat transformed action as original.

## 3. Actual amplitude and conditional signed derivative

r_e>=current sum of its 4M incident normalized spatial traces,
so r_e<2M implies sum deficits>2M. Inherited BA93 gives
 Pr_s(r_e<2M)<=exp[M(4J_*-2theta s)].
No independence needed. A union over I is superpolynomial at
fixed p at s=beta, or uniformly above fixed s0>2J_*/theta.
This is an orbit-measurable bad event under original law.
No stronger optimized amplitude threshold needed.

At fixed quotient expand the literal signed polynomial in
circle angles F_Q(phi)=sum_n c_n(O_I) exp(i n dot phi).
At finite mesh it is finite for the admitted polynomial words.
All products, reflected-adjoint terms and both marks must be
expanded together. A mode of the product is the sum of its
factor modes, not the product of conditional expectations.
For conditional complex-valued mean take
 Fbar=sum_n c_n exp(i n dot psi) prod_e b_(n_e)(s r_e),
 b_n(k)=I_|n|(k)/I0(k).
The complete conditional score is
 Cov(F_Q,A_sp|O_I)=partial_s Fbar
 =sum_n c_n exp(i n dot psi) sum_e r_e b'_(n_e)(s r_e)
                                      prod_(f!=e) b_(n_f)(s r_f).
The original marginal derivative retains
 Ubar=A_other+sum_e r_e b_1(s r_e);
 Cov_s(F_Q,A_sp)=E_s[partial_s Fbar]+Cov_s(Fbar,Ubar).
No assertion of sign; in particular no independent exterior
normalization. This is the exact continuous analogue of
conditional score assembly, with the actual temporal seam.

Uniform angular derivative bound for k>=1:
b_n'=Cov(cos(n theta),cos(theta)) in the von Mises law.
Set d=1-cos(theta). Since 1-cos(n theta)<=n² d,
 |b_n'|<=n²(E[d²]+(E d)²)<=2n² E[d²].
For |theta|<=pi use 2theta²/pi²<=d<=theta²/2.
Denominator int exp(-k d) dtheta>=2 exp(-1/2)/sqrt(k)
by integrating |theta|<=k^-1/2.
Numerator int d² exp(-k d) dtheta<=
 (1/4) int_R theta^4 exp(-2k theta²/pi²) dtheta.
The Gaussian fourth integral yields
 2 E[d²]<=C/k², C=3 sqrt(pi) exp(1/2) /
                         [16 (2/pi²)^(5/2)] <32.
Therefore |b_n'|<=32 n²/k².
On good amplitude orbits (all r_e>=2M and 2sM>=1),
 |partial_s Fbar|<=16/(s² M) sum_n |c_n| sum_e n_e².
The remaining bad contribution is <=2 B_Q M Np times
its probability since the original bounded action gives the
conditional covariance cap. The good contribution is a
polynomial weighted Fourier-degree estimate, NOT automatically
o(D_j): BA91 calibrated marks may have diverging coefficient
caps and no relative signed norm is supplied. Also the exterior
Cov(Fbar,Ubar) is entirely unpaid. Do not infer independence
of overlapping classes or a continuum gap from angular
concentration. General compact simple groups require actual
centralizer/representation comparison; SU2 here only.

## 4. GB14 threshold arithmetic correction and remaining cut

The earlier choice alpha=(1-J_*/(theta s0))/2 is sufficient,
not in general the equal-exponent optimizer. For s0>J_*/theta,
maximizing min(theta s0(1-alpha)-J_*,2alpha s0) gives
 alpha_opt=(theta s0-J_*)/[s0(theta+2)]
and common exponent 2(theta s0-J_*)/(theta+2).
J_*/theta is the infimum of sufficient fixed lower thresholds
from that Markov argument, not a supremum or physical critical
coupling. GB14 proof and TV estimate remain correct.

Continuous angular integration and center Fourier law supply
a literal score formula and an absolute conditional derivative
bound. They do not pay the complete signed endpoint or any
common per-G rate. The original B2/L5 OR cut remains unchanged.
No new mandatory centre/column programme. Both Clay flags false.

Verification: local OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
timeout 90s python scripts/check_ym_continuous_column_return.py:
296 exact rational assertions and 252 floating diagnostics PASS,
executed blob 18dfda95bfe113f2bfcbaa25e670afcce78cd8bc.
16 literal rational quaternion 3^3 x3 temporal gauge fixtures
with nontrivial seam, nonincident columns and exact harmonic
action, seven Bessel arguments times twelve Fourier modes
compared with quadrature; optimized exponent rational controls.
Numerical diagnostics not directed enclosures, not actual
Wilson equilibrium sampling. No Lean/Agda kernel, CI,
independent acceptance or physical gap proof.
