# Original EP Perron arithmetic and same-carrier contour transport

DASHI derivation against Ernvall-Hytönen–Palojärvi, arXiv:2003.01925v4,
printed pp21–22,27–34, Lemmas 22–28 and Theorem 29.
https://arxiv.org/pdf/2003.01925
Retain the original attribution, original zeta23 analytic zero multiplicities
and BMOR count source. Ordinary proofs below; not kernel admission of EP.
The conservative uniform estimate already exists independently.

## 1. Arithmetic Perron error (literal Lemma 28)

Assume the scalar Perron kernel bound of Lemma 27 and the zeta logarithmic
derivative estimate at c=1+1/log x from EP Lemma 16 (its original donor).
Write x>=2, H>0, l=log x, d=log(5/4), A=(5/4)^c, E=e/d.
Absolute convergence of the Dirichlet series on Re s=c gives the
termwise integral over the bounded segment by uniform domination.
Use the half-weight at n=x (if integral), with error <=(l+1)/H.
The other terms are bounded by the sum of
Lambda(n)(x/n)^c min(1,1/(H |log(x/n)|)).

Far region n<=4x/5 or n>=5x/4: |log(x/n)|>=d, so the total is at
most E x/H (l+gamma+.478/l) by the original zeta bound.

Central region x-sqrt(x)/5<n<x+sqrt(x)/4: use min<=1, Lambda(n)<=log n,
and interval cardinality <=(9/20)sqrt(x)+1. Its total is at most
sqrt(x) l C(x), with
C(x)= [log(x+sqrt(x)/4)/log x] [9/20+1/sqrt(x)]
      [1-1/(5sqrt(x))]^(-c).
Each factor is positive and nonincreasing on x>=2: the first is
1+log(1+1/(4sqrt(x)))/log x, the second immediate, the third is exp
of a product of positive decreasing functions. Thus C(x)<=C(2).

Upper annulus x+sqrt(x)/4<=n<5x/4:
log(n/x)>=(n-x)/n and n(x/n)^c<=x, giving
x/H log(5x/4) sum 1/(n-x).
The first summand plus integral of the decreasing reciprocal bounds
this last sum by 4/sqrt(x)+l/2.
Lower annulus 4x/5<n<=x-sqrt(x)/5:
log(x/n)>=(x-n)/x, (x/n)^c<=A and Lambda(n)<=l, giving
A x l/H sum 1/(x-n) <= A x l/H (5/sqrt(x)+l/2).
Empty intervals cost zero, integer endpoints assigned disjointly.
The reciprocal bound follows for an arbitrary shifted unit lattice
by taking its first point in [u,v] and integrating 1/t to v;
sum <=1/u+log(v/u). No integer alignment assumption.

Collect exactly, before decimal rounding:
 |psi0-J| <= C(2) sqrt(x) l
 + (1+A)x l^2/(2H) + (E+d/2)x l/H + E gamma x/H
 + .478 E x/(H l) + (4+5A)sqrt(x) l/H + 4d sqrt(x)/H
 + (l+1)/H.
Replace A by A(2) and use the seven rational interval certificates
2.074,1.363,12.294,7.032,5.823,12.624,.893 respectively.
This reproduces the original Lemma 28 error budget conditional on
its scalar Perron and zeta inputs. No zero hypothesis was needed.

Actual local timeout 90 python check_grh_perron_constants.py:
PASS 7 rational upper bounds and sqrt bracket. Byte-identical committed
script blob e4675304b029ed94cda60404e50cfcdefec92b24. Uses atanh log
series with positive geometric remainder, exact range reduction,
Taylor exp with geometric remainder and upward rational argument rounding.
The Euler constant upper bound is derived by telescoping:
H_N-log N-gamma=sum_{k>=N}(log(1+1/k)-1/(k+1)).
Each term = integral_k^{k+1} (1/t-1/(k+1)) dt >=1/(2(k+1)^2).
Sum >=1/(2(N+1)), giving the rational certificate at N=1000.
No floats or numerical estimation of analytic hypotheses.

## 2. Height selection: use the actual local-count carrier

The exact EP clearance and local-count constants need their original
count donor. In particular a unit neighborhood of a selected height
h in (T-1,T+1) may extend beyond (T-1,T+1); do not automatically
reuse the count on that smaller band for every shifted neighborhood.
This is a bookkeeping issue to check against EP Lemma 23, not a claim
that the published theorem is false.

A robust geometry receiver is available from
GRHLocalCountBoundedExact.localCountChi_uniform_bounded:
the half-open unit window count is <=A0 log(q(|t|+3)), A0<=100.
For either signed target band [v-1,v+1] with v=+T or -T, cover
the CLOSED band by (v-2,v-1],(v-1,v],(v,v+1].
Let L=log(q(T+6)), T>=10, q>=3. Its multiplicity count is <=3A0 L.
Sort the distinct heights within the band and append the two boundary
coordinates (duplicates may be removed). The gaps have total length 2.
A midpoint h of a largest gap is at distance >=1/(n+1) from every
zero height, INCLUDING those outside the band; n counts the distinct
interior heights and n<=3A0 L. Thus h lies strictly inside the band
and clearance >=1/(3A0 L+1). Reuse the native closed/half-open
same-carrier conversion; no new zero enumeration claim.

For |gamma-h|<=1, cover the closed neighborhood by three unit
windows, giving at most 3A0 L with multiplicities. On sigma in
[-1,c], set s=sigma+ih, w=2+ih. Under GRH, |w-rho|>=3/2,
|s-w|<=3 (c<=1+1/log2<3), |s-rho|>=clearance.
The sum of the absolute paired Hadamard differences
1/(s-rho)-1/(w-rho) in this neighborhood is <=
6A0 L (3A0 L+1).
Outside it, shells j<|gamma-h|<=j+1, j>=1, have paired norm
<=3/j^2. Cover each signed shell by at most two half-open unit
windows; total shell multiplicity <=4A0 log(q(|h|+j+5)).
Since |h|<=T+1 and |h|+j+5 <= (T+7)j, put L'=log(q(T+7)).
The whole outer norm sum <=12A0 (2L'+3) <=60A0 L':
sum j^-2<=2, log j<=sqrt(j), sum j^-3/2<=3 by integral comparison.
The bounds are conservative, not the exact EP decimal constants.
They show the geometric same-carrier logarithmic derivative receiver
can be obtained without a new zero-spacing theorem, once the actual
Hadamard difference and Gamma bound are admitted.
For BMOR-sharp tuning use the enlarged absolute band
N(T+2)-N(T-2) for strict shifted neighborhoods |gamma-h|<1.

## 3. Unified contour receiver (actual Theorem 29 geometry)

Let F(s)=L'/L(s,chi) and c as above. Fix T>=10, H=T+1, choose
h+ and h- in the positive/negative open target bands by section 2.
On the right line assume |F(c+it)|<=D(c) from its absolutely
convergent series. On both horizontal lines assume
|F(sigma+ih)|<=R for -1<=sigma<=c. For sigma<=-1 assume
|F(sigma+ih)|<=P+Q log(1+|sigma|) for P,Q>=0.
These are explicit analytic inputs, not proven by the numerical script.
The previous paired Hadamard receiver plus Gamma difference and
|F(2+ih)|<=.570 supplies a conservative route to R. The functional
equation and reflected digamma growth supply the far-left route.
Use U=k+1/2 for k positive integer to avoid all trivial zeros.
Assume the classical uniform O(log(qU)) left-line log-derivative bound
on that sequence for fixed h-/h+; no bound at a pole is asserted.

For integrand -F(s)x^s/s, positively oriented rectangle with the
right edge upward, residues:
  rho nontrivial: -m(rho)x^rho/rho;
  origin: -b_a-(1-a)log x (from the prior unified Laurent endpoint);
  a-2m, m>=1: +x^(a-2m)/(2m-a).
Left edge is O(T log(qU)/(U x^U)) and vanishes along the chosen sequence.
The trivial sum is absolutely convergent by comparison with
x^(a-2)/(1-x^-2). There is no conditional rearrangement of nontrivial
zeros: the height strip contains finitely many actual zeros.

Right edge tails omitted by h-/h+ have total length <=4, denominator
>=T-1, x^c=e x; contribution <=2 e x D(c)/(pi(T-1)).
Two horizontal near segments give <=e x R/(pi(T-1)log x).
For far-left segments substitute u=-sigma>=1, |s|>=T-1,
log(1+u)<=u, and integrate x^-u:
 contribution <=[P+Q(1+1/log x)]/(pi(T-1)x log x).
The symmetric closed H-window differs from the open h-/h+ strip
only in T-1<|gamma|<=T+1. If K is the multiplicity count there,
GRH bounds the difference of zero sums by sqrt(x) K/(T-1).
Thus the exact Theorem29 left-hand predicate (finite closed zero sum,
unified Laurent and full trivial correction) is bounded by
 Lemma28Budget(x,H)
 +2 e x D(c)/(pi(T-1))
 +e x R/(pi(T-1)log x)
 +[P+Q(1+1/log x)]/(pi(T-1)x log x)
 +sqrt(x) K/(T-1).
This is an ordinary conditional contour-composition proof, valid with
the displayed majorants. It neither substitutes a smooth kernel for
Perron nor asserts the original final decimal constants. The previous
corrected BMOR height budget is an independent input for the remaining
finite spectral sum. Exact EP horizontal bounds and all sharp numerical
assembly must still be checked against the actual donor hypotheses.

## 4. Original consumer closure

For real x>=2 use the half-jump correction <=log x/2, exact imprimitive
Euler mass from GRHDirichletWeightedPrimeExact, the principal branch,
and actual character dual assembly. The previously committed parity
average applies only to nonprincipal characters. Do not double-count
principal or missing Euler terms. Bound theta by subtracting the
proper-prime-power mass, then partial summation:
pi(x;q,a)=theta(x;q,a)/log x+integral_2^x theta(t;q,a)/(t log^2 t) dt.
A bound |theta(t)-t/phi(q)|<=Etheta(t) on all t>=2 yields error from
[li(x)-li(2)+2/log 2]/phi(q) at most
Etheta(x)/log x+integral_2^x Etheta(t)/(t log^2 t) dt.
The li normalization constant is explicit; if using a bound only
for t>=q, split the integral at q and supply a small-range estimate.

Remaining: actual Hadamard completed-function derivative representation,
Gamma and far-left bounds, scalar Perron and zeta cap admission,
BMOR source admission, EP exact near/outer and final rounding (the
conservative alternative is not the same theorem), Lean/Agda kernel
acceptance and native correspondence. No CI, merge or security claim.
