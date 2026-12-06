# Native strict quantum coefficient — certified inverse jets, no marginal sign promotion

2026-12-02, PR #1557. Actual 45x45 constrained Bloch H source from NativeQuantumBlochStrictCertificates; independent reconstruction from the identical 16 parity offsets, 64 positive links, 15 tree and 4 selected links. This cut pays an inverse-line numerical error certificate, not the complete one-loop coefficient.

## 1. Exact analytic strip, and why not use it for the final calculation

The local independent reconstruction yields 673 nonzero Laurent coefficients and exactly verifies H_ij(r)=H_ji(-r). On the real torus use the already proved spectral enclosure a=1/48, b=24. On the complex polystrip |Im q_j|<=rho, bound each Laurent coefficient change using exp(t)-1<=t/(1-t), t=rho |r|_1<1. The sum in each row and column is computed exactly. At rho=13/12500 the maximum is 811148/77881419 < 1/96=a/2; the next 1/100000 grid point fails this sufficient bound. The Schur row/column norm bounds the matrix operator norm. Thus the previous strip argument is instantiated on this actual symbol. Its inverse geometric-series contraction 2303/2304 is too conservative for efficient external momentum derivative certification (even order 40000 has an inverse-only second Taylor coefficient bound about 10.2 from half-strip Cauchy). This is a useful rigorous existence certificate, but not a competitive final sign method.

## 2. Rational Chebyshev residual on the real torus

Define c=(a+b)/(b-a) and
  r_n(x)=T_n((a+b-2x)/(b-a))/T_n(c),
  P_(n-1)(x)=(1-r_n(x))/x.
Since r_n(0)=1, P is a finite polynomial with rational coefficients (division by x exact). For x in [a,b], |r_n(x)|<=1/T_n(c), so spectral calculus gives
  ||H^-1-P(H)||<=delta_n=1/(a T_n(c)).
Use the exact rational recurrence T_(n+1)(c)=2c T_n(c)-T_(n-1)(c). No irrational approximation or interval complex momentum required for this bound.

Instead of differentiating the approximation P itself, compute the exact inverse Taylor jets using the exact identities:
  G_0=H_0^-1,
  G_1=-G_0 H_1 G_0,
  G_2=G_0 H_1 G_0 H_1 G_0-G_0 H_2 G_0.
Here H_j is the jth Taylor coefficient (H_2=second derivative/2). This convention includes all factorials; evaluate for the selected external momentum direction. For H(q+p) the first and second derivative row/column sums are exactly at most 5 for every coordinate direction, computed from the actual Laurent coefficients. Write g=48, p=g+delta_n. Replace every G_0 in the exact jet expression by P(H_0). By telescoping products:
  ||error G_1|| <= delta_n (g+p) *5,
  ||error G_2|| <= delta_n (g^2+gp+p^2)*25 + delta_n(g+p)*5/2.
At n=768 the exact rational second-jet error is <10^-10 (display approximation 3.6375015940932904e-13). The first and zeroth errors are about 1.0090e-15 and 2.1021e-18. The assertion uses rational comparison; decimals are display only.

## 3. Remaining actual coefficient calculation

Use the SAME inverse-jet algebra at q and q+p and the exact differentiated saddle response from H(p) z(p)=-B(p)u. Assemble native quaternion linear/quadratic vertices, Haar Jacobian and external second Taylor coefficient exactly as in NativeQuantumBlochStrictCertificates. If using polynomial inverse at the saddle, its error must be propagated through every vertex, not ignored. All expressions with P are finite Laurent polynomials, and their exact constant coefficient gives the infinite-volume Brillouin integral. Alias-free discrete quadrature would require a grid larger than the full Laurent support; a naive dense four-dimensional exact grid at n=768 is computationally impractical. Prefer a sharper preconditioner/localized convolution, or certified interval cubature with the real inverse derivative bounds and an independent error estimator. This cut does NOT execute the full loop integral, certify the marginal sign, determine the beta step, or prove the complete invariant projection. The exact finite high-momentum sign and floating low-momentum diagnostic remain separate.

## 4. Local execution

scripts/check_ym_native_complex_strip_20261202.py: exact coefficient symmetry, strip bound, failed-next-grid control and rational contraction; blob c60f8b74e2f7bcd5a947d1da21e02ffb114a1b22.
scripts/check_ym_native_inverse_jet_certificate_20261202.py: exact rational derivative norms and n=768 jet error assertion; blob ea5bf1fde2e21875fba9c630e615d006415f6754.
Both executed locally; readback matches. No CI, no Agda kernel claim, no physical promotion.
