# TG185/TG184 — antipodal fast-chart relative Gram and nonlinear reaction

15 December 2026. Johl Brown / DASHI, ChatGPT-assisted.
Entry PR #1589 9bc1960d736f08e91ec139978e30e8f7acfe7d50.
Reuse TG185 FT1–7 (YMClayP408PeriodicFastToron20261214.md),
TG184 WC1–6 (YMClayP408WindingCoordinate20261214.md), TG177 OS1–5,
TG114 SM1–6, TG170 GD1–5 and P.408. Wilson DOI
10.1103/PhysRevD.10.2445; retain van Baal/Koller and Luscher/Weisz
background-field provenance as listed in FT1–7. Standard conditional
variance, Taylor integral remainder, finite C2 character decomposition,
and covariance Cauchy–Schwarz. New DASHI synthesis is the paired
nonlinear chart relative Gram budget and literal plaquette remainder
attachment. Antipodal fast-coordinate negation is NOT central group
multiplication or physical time reflection (TG137 distinguishes these).
Retain donor/JMD/reviewer attribution and SourceAttributionPolicy.
No new compulsory terminal criterion or physical margin asserted.

## FP1. Original local chart, not the full Wilson marginal

At each admitted fixed smooth background C, use TG185's local fast
transverse chart, in a symmetric injective neighbourhood of zero with
positive transverse Hessian H_T. Choose a symmetric cutoff (or symmetric
measurable subdomain contained in that chart). Reference gamma is the
centered Gaussian with quadratic beta H_T and the same symmetric cutoff,
normalized at C. All nonquadratic action, positive chart Jacobian, and
other actual chart amplitude are included in R, so the actual conditional
chart measure is mu proportional to exp(-R) gamma. The reference
normalization is C-dependent; if differentiating it, retain its score.
The unconditioned Gaussian determinant FT1 is not the truncated
reference normalization; the cutoff mass and the chart complement
must be accounted for separately. No global chart or uniform capture
probability is inferred. A symmetric smooth cutoff can be absorbed in
both measures; exact complement uses its original weight 1-cutoff.
All statements below concern the same chart component, not a new Wilson
law or a replacement for BA91–94.

Write x for fast fluctuations and split R=Re+Ro into even/odd parts under
x->-x. Pair the reference exactly. The induced orbit density relative to
gamma's orbit measure is proportional to exp(-Re) cosh(Ro).
The conditional sign mean t=-tanh(Ro). For any actual mark F=Fe+Fo,
the conditional predictor is Fe+t Fo, and the conditional variance is
(1-t^2) Fo^2. Hence the full paired conditional covariance of F,G is

 Cov_mu(F,G)=Cov_nu(Fe+t Fo,Ge+t Go)+E_nu[(1-t^2)Fo Go].

Here nu is the actual induced orbit marginal. Neither term is discarded.
The same identity holds for a vector of original marked placements.

For a smooth parameter at fixed orbit coordinates, the paired action
K=Re-log cosh(Ro) has exact derivatives
 K_i=Re_i-tanh(Ro) Ro_i,
 K_ij=Re_ij-tanh(Ro) Ro_ij-sech^2(Ro) Ro_i Ro_j.
The connected reaction is the last negative term. The mark derivative is
 m_F,i=Fe_i+t Fo_i-sech^2(Ro) Ro_i Fo.
When differentiating Cov_nu(m_F,m_G), include the centered full orbit
score (reference score minus K_i), and BOTH Cov_nu(m_F,i,m_G) and
Cov_nu(m_F,m_G,i). Differentiate the private term too: its weight
derivative is -2 t t_i and both Fo,Go derivatives remain. Thus no
moving-mark contact or reference normalization is suppressed.
The determinant correction itself is not a bound on these residuals.

## FP2. Relative even/odd Gram estimate

Let q be the symmetric reference orbit probability and r=d nu/d q.
Assume l<=r<=h, l>0 and |t|<=m<1. For fixed scalar F set
V_e=Var_q(Fe), V_o=E_q Fo^2; both are centered reference Gram
quantities (odd mean zero under the original symmetric reference).
Then exactly
 Var_mu(Fe)=Var_nu(Fe),
 Var_mu(Fo)=E_nu Fo^2-(E_nu t Fo)^2,
 Cov_mu(Fe,Fo)=Cov_nu(Fe,t Fo).
The variational representation Var(F)=inf_c E(F-c)^2 gives
 l V_e<=Var_mu(Fe)<=h V_e,
 l(1-m^2)V_o<=Var_mu(Fo)<=h V_o,
 |Cov_mu(Fe,Fo)|<=m h sqrt(V_e V_o).
The last bound is ordinary Cauchy against the actual orbit law.
For arbitrary F, the pair density relative to gamma is r(1 +/- t),
so
 l(1-m) Var_gamma(F)<=Var_mu(F)<=h(1+m) Var_gamma(F).
These are uniform in the marks on a fixed component and give Loewner
bounds by polarization/testing every linear combination. For a fixed
symmetric signed matrix T the resulting Gram difference costs at most
max(1-l(1-m),h(1+m)-1) Tr(|T| Sigma_gamma).
For pure parity blocks the diagonal costs above are stronger; the
cross-parity term may be linear in m and must not be discarded.
If osc Re<=A and |Ro|<=B, then osc K<=A+B^2/2, since
0<=log cosh b<=b^2/2 by tanh b<=b for b>=0.
Normalization gives l=exp(-A-B^2/2), h=1/l, m=tanh B.
Pure parity diagonal changes are thus quadratic in the odd cap B.
This is a relative marked Gram bound, not an uncentered amplitude
estimate. It does not assume the actual physical marks have pure parity.

## FP3. Explicit original plaquette Taylor attachment

In TG185 left-exponential coordinates at fixed background, every
plaquette trace along a line x->t x is the real part of a product of
four exponentials with fixed unit quaternion factors. Inverse-oriented
links contribute exp(-t x_e) after the fixed inverse; conjugating by a
unit quaternion preserves the generator norm. For b_p=sum_{e in p}
||x_e|| (with occurrence multiplicity), the nth derivative of the
plaquette scalar along this line is bounded by b_p^n by the multinomial
product rule and unit quaternion norms. At any real t the same bound
holds. Translation symmetry makes the first fast derivative of the
complete action vanish at the homogeneous base (FT1). The quadratic
term is exactly the constrained H_T. For the full anisotropic Wilson
action use each plaquette's actual nonnegative coefficient beta_p.
After subtracting constant and quadratic terms, ordinary Taylor
remainder applied to the even and odd combinations gives

 |R_action,e(x)| <= sum_p beta_p b_p^4/24,
 |R_action,o(x)| <= sum_p beta_p b_p^3/6.

All plaquettes in the actual chart, including those touching its
exterior, are retained. If the chart is not the translation-invariant
global fast chart, keep any uncancelled first derivative explicitly.
The Jacobian/amplitude log remainder has its own even/odd terms and is
NOT paid by the action bounds. On a compact positive chart one can
bound these terms pointwise, but no uniform bound in L is asserted.
On a fixed box, x=beta^(-1/2)y gives the action bounds O(beta^-1)
and O(beta^-1/2) at fixed y. Pairing pays the odd action diagonally
at second order, but mixed mark sectors can still cost first order.
The number and geometry of fast modes grow along the continuum
calendar: the sums of b_p^k are not uniform physical estimates.
No independent-block product estimate or missing exterior Jacobian
is assumed.

## FP4. Restore original carrier and backward requirement

For a chart weight 0<=chi<=1, let lambda=E chi on the actual
conditional Wilson law; normalize the chi and 1-chi components where
nonzero. Their exact mixture covariance is
 Sigma=lambda Sigma_in+(1-lambda) Sigma_out
       +lambda(1-lambda)(m_in-m_out)(m_in-m_out)^T.
The out and between-component terms must be paid on the same
BC5/P.408 physical mark Gram. Small probability alone does not pay an
unbounded normalized mark. Likewise the free transverse reference
cannot supply the desired physical margin by itself (TG170).
FT4/FT7's matched coefficient beta/8-11 log L/(24 pi^2) loses its
leading term at the hypothesized logarithmic slope, so a bare
quartic or kinetic lower bound cannot be used as independent margin.
The next actual quantitative calculation is the signed rooted-shell
bound on K's connected derivatives and the chart complement in the
BC5 denominator, or direct nonperturbative original interaction.
FP1–3 give a finite-cutoff local relative bound with explicit error;
no uniform control of those errors, collective modes, or radial
margin is established. B2/L5 OPEN, both Clay flags false; preserve
all existing owners and no new compulsory criteria.

## FP5. Validation

Local exact checker check_ym_fast_parity_gram.py: 5366 rational
assertions PASS, including relative even/odd variance/cross bounds,
mixture restoration, four-quaternion exponential Taylor coefficients,
linear cross-parity negative control and slow positive transfer.
Executed Git blob 40f146f04666b8bf3c43614f629283a3a61fbb11.
The rational coefficient test uses a conservative l1 norm cap;
analytic unit-quaternion derivative estimate is separate.
No continuous full Wilson integration, kernel replay, CI,
independent acceptance or master mutation. Lean arithmetic receiver
source-written only. No claim of physical closure.
