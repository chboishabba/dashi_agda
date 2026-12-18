# GB16 — fixed-degree angular multiplier and exact signed-filter boundary

15 December 2026. Entry 07b6d0f2, PR #1589, mergeability false
on inspection. Johl Brown / DASHI, ChatGPT-assisted. Reuse GB15,
PM58, SY1/SY3–4, BA91, TG177, PM59–62, original P.408.
Standard modified Bessel ODE, fixed-order asymptotic expansion,
Fourier multipliers and product rule are prior mathematics.
Preserve original Wilson/Luscher/Balaban, JMD, donor and reviewer
attribution. Reopened pinned donor yang-mills-group/YM@
55ba9fc36293b3f4d52c6b1f813169a0be76ee98,
submissions/openai-20261028/submission/YM/Source/Local.lean
(09a6fb954cbd7cd1807a70356e8966e2ed54413c).
No new physical gap theorem or mandatory auxiliary gate.

## 1. Actual fixed degree of the literal calibrated marks

SectionData.evalC is a linear map into MvPolynomial indexed by
UsedEdges x Fin repDim x Fin repDim x Bool (entry or conjugate).
For each fixed degree label d, fix the supplied finite frame and
section. Let d_sec be the maximum ordinary total polynomial
degree of evalC applied to its basis vectors. This is finite,
independent of cutoff, and NOT necessarily equal to the label's
physical/Taylor degree d. No numerical d_sec is specified without
the actual selected section and basis. BA91 inverse coefficient
transport and second-grade scaling affect coefficients, not this
fixed degree. For finite products of fixed labels use the sum of
their d_sec. Time translates, reflection, finite sums and smooth
smearing do not increase the maximum monomial degree. For each
monomial, d_e is the sum of its exponents on spatial link entries
and conjugate entries in column e, after literal temporal-gauge
change. For defining SU2 each such entry has angular charge +-1;
the temporal-gauge variables used to restore the seam are independent
of the selected column angle. If the actual source representation
is not defining SU2 use the maximum absolute circle weight of
that representation as an additional fixed multiplier. Thus for
the full signed product |n_e|<=d_e, sum_e |n_e|<=d_Q, where d_Q
is a fixed total degree/weight cap for the two marks together.
Smearing may increase the number of different columns in the
dictionary, not the maximum total degree of an individual monomial.
Do not assert a uniform bound on coefficient norms; BA91 allows
polynomial growth in inverse mesh.

GB15 seam correction: raw temporal plaquette matrices are in
general conjugated by g, not literally unchanged. Their traces
and the temporal action are exactly invariant. On the twisted
temporal-gauge extension U_e(t+M)=P_x U_e(t) P_y^*, time shift
commutes with the column rotation because g_e commutes with P_x.
The actual full-column amplitude is translation invariant.
At fixed orbit the conditional Fourier multiplier therefore
commutes with simultaneous restored time translation on functions.
This is an intrinsic orbit convolution statement, not differentiation
of the actual field-dependent maximizing phase as an independent
physical coordinate.

## 2. Exact positive multiplier, with correct asymptotic coefficient

Write b_n(k)=I_|n|(k)/I0(k), k>0. The two modified Bessel ODEs
give b_n''+(1/k+2 I0'/I0)b_n'=n² b_n/k². For n!=0 the
small-k expansion I_|n|~(k/2)^|n|/|n|! shows
lim_(k->0) k I0² b_n'=0. Integrating the ODE gives
 b_n'(k)=n²/[k I0(k)²] integral_0^k I0(t)² b_n(t) dt/t >0.
For n=0, b_0=1 and b_0'=0. This proves exact multiplier
positivity, not just a numerical or asymptotic observation.

For fixed finite n the standard modified Bessel expansion,
divided by the n=0 expansion, gives
 b_n(k)=1-n²/(2k)+n²(n²-2)/(8k²)+O_n(k^-3).
The n²(n²-1) numerator proposed in the prompt is incorrect;
already n=1 has second coefficient -1/8, not zero.
Using the Bessel recurrence with the fixed-order expansions
(or differentiable standard asymptotics) yields
 b_n'/b_n=n²/(2k²)+n²/(2k³)+O_n(k^-4).
These expansions are at fixed bounded degree; no directed
finite-k asymptotic remainder asserted by the checker.

On the original fixed orbit define artificial phase variable psi
on the auxiliary angle torus, not a free random phase of the
physical law. Conditional smoothing of F gives
 Fbar(psi)=sum_n c_n exp(i n.psi) prod_e b_(n_e)(s r_e).
Exact angular response at the actual maximizing phase is
 partial_s Fbar=Lambda_s Fbar,
 Lambda_s(n)=sum_e r_e b'_(n_e)(s r_e)/b_(n_e)(s r_e).
Lambda_s is positive self-adjoint on the finite Fourier subspace
with Haar phase inner product, zero on all zero-charge modes.
For fixed bounded degree, leading term is sum_e n_e²/(2s² r_e);
next is sum_e n_e²/(2s³ r_e²), with fixed-degree remainder.
This is positivity of a quadratic form, not positivity preserving
on arbitrary functions.

An explicit uniform finite-degree operator bound follows without
asymptotic errors. GB15 gives E[d²]<=16/k², d=1-cos(theta).
Then b_n>=1-n² E d>=1-4 n²/k. If k>=8 d_Q² and
r_e>=2M for active columns, b_n>=1/2 and
 0<=Lambda_s(n)<=64/s² sum_e n_e²/r_e
                  <=32 d_Q²/(s² M).
Hence ||partial_s Fbar||_(L² Haar phase)
 <=32 d_Q²/(s² M)||Fbar||_(L² Haar phase)
on each good orbit. This is a genuine relative ANGULAR norm
estimate, removing the coefficient l1 sum for that norm, not a
relative bound on the original signed physical expectation.
The actual conditional mean is evaluated at the actual phase;
the original quotient law is not Haar on an artificial phase.
Do not transfer this inequality to D_j or |Q_j|.

## 3. Exact temporal-filter preservation and product obstruction

The original column rotation commutes with simultaneous time
translation, including the twisted seam. Thus each single-mark
linear temporal filter commutes with the angular Fourier
decomposition. Conditional integration of the PRODUCT uses total
charge n+m and multiplier Lambda_s(n+m), not Lambda_s(n)+Lambda_s(m).
At leading order the product rule includes the actual cross term
2 n_e m_e; equivalently -partial_psi²(AB)=
(-partial_psi² A)B+A(-partial_psi² B)-2 A' B'.
Opposite charges cancel exactly even when neither is neutral.
Do not replace smoothing of product with product of smoothings
or claim exact positivity of the complete signed conditional
expectation. For fixed reference k0>0, the bounded single-angle
polynomial F=b_1(k0)-cos(phi) has conditional mean zero at k0
but derivative w.r.t. k equal to -b_1'(k0)<0. At fixed amplitude
r>0, its s derivative is -r b_1'(s r)<0 at s=k0/r.
The coefficients are held fixed. Its negative has positive
derivative at the same zero mean. This is an exact finite
angular algebra control, not an actual calibrated Wilson
slow-witness counterexample. It disproves any general pointwise
or expectation-relative signed bound inferred solely from
positive multiplier or bounded total degree.

The combined physical response still includes both terms
 E_s[Lambda_s Fbar evaluated at actual phase]
 + Cov_s(Fbar,A_other+sum_e r_e b_1(s r_e)).
The first is not proved sign-controlled relative to D_j, and the
second is not paid. A proof could exploit cancellations between
them instead of separately bounding them. No further angular
programme is compulsory. The controlling target remains the
actual complete original P.408 signed endpoint bound or one
existing sufficient OR route, per-group ordered physical limits.
B2/L5 OPEN; same-family A/C and verification remain distinct.

## Verification

OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 timeout 90s python
scripts/check_ym_angular_multiplier.py:
598 exact assertions; 174 floating diagnostics PASS.
Executed Git blob acae5fa0610e2268315800d0e01ae262300114ef.
Checks include formal symbolic quotient jets, exact integer
charge-product identities and fixed numerical Bessel diagnostics.
Numerical zero-mean control is elementary; strict derivative
sign proved analytically by the ODE above. No directed numerical
enclosures, actual continuous Wilson equilibrium, Lean/Agda
kernel, CI or physical gap. Both Clay flags false.
