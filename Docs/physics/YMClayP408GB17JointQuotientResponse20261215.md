# GB17 — joint physical score IBP and retained exterior obstruction

15 December 2026. Entry 9e623781, PR #1589. Johl Brown / DASHI,
ChatGPT-assisted. Reuse GB15–16, literal SY1 filters, PM53/59/62,
TG139/TG143 and original P.408. Standard conditional covariance,
orthogonal projection, periodic integration by parts, conditional
ANOVA, Gibbs Poisson equation and two-state reversible transfer
are prior mathematics. Preserve Wilson/Luscher/Balaban, JMD,
pinned source donor and reviewer attribution. No new mandatory gate.

## 1. Physical projection and joint IBP

Use the original GB15 single-colour product conditional law, not
the maximizer law. Write O for the quotient, P_s for conditional
expectation, A for the full spatial action, F=F_Q for the complete
literal signed product (both orientations when required), and
S=A-E_s A. At fixed mesh and s>0,

 S_parallel=P_s A-E_s A,
 S_perp=A-P_s A=sum_e r_e(cos(theta_e)-b_1(s r_e)).
 d_s E_s F = E_s[(F-P_s F) S_perp]+E_s[P_s F S_parallel].

For s-dependent marks add E_s[d_s F]. No division by a signed
conditional mean. The decomposition is orthogonal in original
Gibbs L2; the two signed pairings need not have the same sign.

For a normalized angular density p_e(theta) proportional to
exp(s r_e cos theta) on [-pi,pi], define
 v_e(theta)=-r_e/p_e(theta) int_{-pi}^theta
                 (cos t-b_1(s r_e)) p_e(t) dt.
The full integral is zero, so v_e is periodic, vanishes at the
endpoints, and is zero when r_e=0. Direct differentiation gives
 -partial_theta(p_e v_e)=p_e r_e(cos theta-b_1).
Thus at fixed O the exact conditional signed response is
 E_s[sum_e v_e partial_e F | O].
Apply the product rule to F=A_q B_q before summing. The two
terms v_e[(partial_e A_q)B_q+A_q(partial_e B_q)] are integrated
against the SAME conditional law; smoothing of the product
does not factor. This is an exact physical IBP, not an auxiliary
Haar phase bound.

One can also integrate the exterior score by parts without
constructing a smooth global quotient chart: on the ORIGINAL
finite compact connected product link manifold use the weighted
Haar diffusion L_s=Delta+grad log rho_s dot grad, where rho_s is
the full Wilson density with all couplings fixed except s.
At each fixed finite cutoff it is positive smooth density and
the centered bounded source S_parallel has a unique mean-zero
weak solution -L_s u=S_parallel. Then the joint identity is

 d_s E_s F=E_s[sum_e v_e partial_e F + grad u dot grad F].

The angular derivatives are the literal GB15 column generators
on the temporal-tree representation. The second pairing can be
evaluated after restoring F to the original link variables.
This uses fixed-volume elliptic solvability only; uniform
physical bounds for u or its pairing with the slow witness are
NOT supplied. No inference of a continuum diffusion gap.

At fixed O the conditional score has only singleton ANOVA
components. Put F_e=E[F|O,theta_e]-P_s F and
S_e=r_e(cos theta_e-b_1). Then
 Cov(F,A|O)=sum_e E[F_e S_e|O],
 sum_e ||F_e||²<=Var(F|O).
For s r_e>=1, ||S_e||²=r_e² b_1'(s r_e)<=32/s² by GB15.
This yields a physical (not Haar) conditional bound
 |Cov(F,A|O)| <= sqrt(32)/s sum_e ||F_e||
over good active columns, with the other terms retained. Neither
the number of active columns after smearing nor ||F_e|| relative
to D_j is uniformly controlled here. Do not use this absolute
estimate as the physical signed payment.

## 2. Exact retained slow-mode obstruction with literal filters

On a reversible stationary two-state chain take transfer
 T_lambda=((1+lambda,1-lambda),(1-lambda,1+lambda))/2
with 0<lambda<1. For spin X_t in {-1,1},
 E[X_t X_u]=lambda^|t-u|. Adjoin independent conditional circle
variables of arbitrary amplitudes r_e>=2M and von Mises law.
The retained spin has zero angular degree, all angular
responses vanish, and angular concentration can be arbitrarily
strong. This is an abstract positive-transfer product control,
not the original interacting Wilson law.

Use exactly the SY1 coefficient pattern with
 A_q=(1+q)X_0-X_(-k)-q X_k,
 B_q=X_r-(1+q)X_(r+k)+q X_(r+2k), r>=k.
Setting z=lambda^k, exact multiplication gives
 Q=E[A_q B_q]=lambda^(r-k)(1-z)^2(z-q)(1-q z).
For 0<q<1 and z>q it is strictly positive. With k=1 and q=1/2,
 d_lambda log Q=(r-1)/lambda-2/(1-lambda)
                   +1/(lambda-q)-q/(1-q lambda).
Use lambda=tanh s for the retained Ising coupling. At
lambda=1-1/m, r=m or 3m, the derivative has negative or positive
sign respectively (m>=4); the same signs hold for d_s Q.
The limiting stationary chain may be obtained from finite
periodic Ising chains at fixed s by the thermodynamic limit.
Independent angle factors never change this spin correlation.

For the abstract spectral receiver on this spin,
 D_j=lambda^j(1-lambda),
 E_j=lambda^(j-1)(1-lambda)^3,
 E_j/D_j=(1-lambda)^2/lambda=1/[m(m-1)].
The transfer is strictly positive with nonzero visible spin,
yet the relative floor collapses as m grows. At fixed physical
clock h its nonzero energy -log(lambda)/(2h) approaches zero.
This refutes the implication from angular multiplier positivity,
arbitrary angular concentration, fixed degree, exact temporal
filters and joint IBP alone to a uniform relative floor. It
does not refute Wilson-specific coercivity or Clay YM.

## 3. Controlling cut

No independent angular programme is needed. On the actual
Wilson family either pay the complete signed covariance pairing
on the original ordered witness (including the exterior source
and any moving-mark derivative, at the original normalization),
or use any existing sufficient B2/L5 OR receiver, e.g. direct
E_j >= delta_G D_j-o(D_j), delta_G common positive for the
admitted slow witnesses. The original BIDI dual needs actual
z with Re<X,(L-R)z> >= c_G D_j and
||(L+R)z|| <= M_G sqrt(D_j); the IBP identity does not produce
that physical test. No uniform physical floor or all-group
extension proved. Same-family A/C and verification remain
separate. Both Clay flags false.

## Verification

Local python scripts/check_ym_gb17_quotient_score.py:
480 exact rational assertions PASS. Executed Git blob
147b4aae4371117db8be09ccac3495b074c809e4.
The test covers conditional projection and singleton ANOVA on
finite nontrivial quotient laws, literal filter identity on
positive two-state transfers, exact slow ratio and opposite
response signs. The periodic angular IBP and fixed-cutoff
elliptic step are analytical; no actual continuous Wilson
equilibrium, directed quadrature, kernel replay, CI or physical
mass gap claimed.
