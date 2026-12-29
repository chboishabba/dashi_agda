# BMOR direct middle and large scalar enclosures

DASHI integration of Bennett–Martin–O'Bryant–Rechnitzer, Counting zeros
of Dirichlet L-functions (Math. Comp. 90 (2021), DOI 10.1090/mcom/3599,
arXiv:2005.02989v1, Defs 5.9–5.12, Prop 5.13, Lemmas 5.14–5.15,
Eq 6.1 and Sec 6.1–6.2). Original attribution retained.
This numerical acceptance is conditional on the analytic inequalities,
actual Gamma estimates and existing parameter-domain lemmas.
No original zero census, kernel proof or unconditional RH claimed.

## Scalar assembly

Let A=c-1/2, B=log(r/A), sigma1=c+A^2/r, delta=A-A^2/r.
Use t=theta(1+eta), u=theta(-eta), w=theta(1-c).
From the original equation (6.1) and the trapezoid bounds,
the error upper bound is
    S*ell + C*log zeta(c) + E*log zeta(1+eta) + R0 + G(T,a)
where
    S=kappa1/(pi B)
    C=(1+((t-pi/2)/2+pi/256+(w-u)/2+(pi-w)/48)/pi)/B
    E=(u-t+w-pi/2)/(2 pi B)
    R0=2/pi log zeta(sigma1)-log zeta(2c)/B
          +(kappa2(64)+kappa3(24))/(pi B)
    K=(kappa4+kappa5+sum_j kappa6,j)/(pi B)
    G(T,a)=(2-a)/(50T)
          +((640+216a)delta-112-39a)/(1536(3T+3a-1))
          +1/1024+K/(T+2).
Use prior direct Gamma defect bound and main-term estimate.
The shell index is empty in the large region, exactly j=1
in the middle region (boundary zero-length shell harmless).
The earlier parameter certificates and corrected angle <=1.65
supply the hypotheses of the trapezoid inequalities.

For fixed ell and a, compactify height with H=1/(T+2).
Then 0<H<=7/19, and
    G=(2-a)H/[50(1-2H)]
       +((640+216a)delta-112-39a)H/[1536(3+(3a-7)H)]
       +1/1024+KH.
Both rational terms are convex: (H/(b-dH))''=
2bd/(b-dH)^3 >=0 for b>0,d>0 and positive denominator.
Their coefficients are nonnegative since a in {0,1}, delta>=1/4.
KH is linear regardless of its sign. Hence G<=max of values
at H=0 and 7/19 for each parity. This removes the entire
unbounded T dimension without an independent rough K bound.

## Directed zeta evaluation

For s>1 and f(x)=x^(-s), the infinite trapezoid sum over unit
intervals on [N,infty) is at least the integral by convexity.
Its difference from the integral is sum of Peano-kernel integrals
with kernel (x-n)(n+1-x)/2 between 0 and 1/8.
Since f''>=0, total error <= integral_N^infty f''/8
=s N^(-s-1)/8.
Thus with N=8,
    L=sum_{n=1}^{N-1} n^(-s)+N^(-s)/2+N^(1-s)/(s-1)
    L<=zeta(s)<=L+s N^(-s-1)/8.
Evaluate endpoint arguments using monotonicity of zeta(s), then log.
This handles both signs of log zeta terms; do not substitute
upper bounds for the negative log zeta(2c) term.
Compute kappa2 and kappa3 literally at the original finite sample
nodes. Compute kappa4/5/6 via the common analytic primitive already
written in GRHEPBMORCircleExact.lean, not numerical quadrature.
Use mpmath.iv 1.3.0 at 25 decimal digits, outward binary interval
arithmetic, Fraction endpoints (not exact rational transcendental
certificates or formal verified backend). acos is evaluated using
monotonic endpoint atan2(sqrt(1-z^2),z) with clipping to [-1,1]
as in Def 5.11. The earlier geometric parameter-domain proofs
justify the branch and positivity conditions. For analytic-region
tests the finite zeta arguments must be >1; script asserts this
before accepting a cell. Subdivide failed enclosures, never accept
a sampled point as full-cell proof.

## Middle region

Literal original parameters and finite sums.
Local command: timeout 90 python check_grh_bmor_middle_iv.py
PASS full middle scalar envelope 136 cells; max depth 10
minimum lower margin 0.00151026928948284054090353720694
Range [299/50,28], both parities, all T>=5/7.
Commit 0a73da57, local git hash-object and fetched blob
b6cbf9cef74ecacf57ec92f0f2ddf7de2f1479b2 agree.
No need to assume the original unavailable middle notebook's
individual numerical inequalities or its incorrect <=1.62 check.

## Large region and infinity

Group leading slope before subtracting the target, to avoid
interval cancellation in ell*S. Use h=1/(1+ell),
    c=1+391h/(74+609h), r=149/140+769h/(30+482h),
    eta=18h/(9+h).
The compact part [27.02,10000] uses direct interval subdivision.
On h in [0,1/10001], the limit c=1,eta=0 is harmless in S,C,E,R0
because all explicit trapezoid samples omit the singular endpoint.
Only log zeta(c), log zeta(1+eta) need singularity extraction.
Integral test gives
    log zeta(c)<=log(1+ell)+log((74+1000h)/391)
    log zeta(1+eta)<=log(1+ell)+log((9+19h)/18).
Both coefficients C,E are positive on the compactified tail box,
and 2-C-E>0 (checked by directed arithmetic).
For S derivative, use cancellation of moving endpoint contributions:
    kappa1'=(eta'-c')*(u-t)/2-c'*(pi-u)
                    +r'*(sin u+sin t)/2.
The integrand at t vanishes, and left and right integrands agree at u.
B'=r'/r-c'/A, hence S'=(kappa1'*B-kappa1*B')/(pi B^2).
All of these are smooth on the compactified tail domain.
Bound S' above by an interval endpoint M and obtain
    ell*S(h) <= ell*S(0)+max(0,M)
using h*ell<1. Check 0.22737>S(0) and 2-C-E>0.
Consequently the lower bound on the target margin uses ell=10000
and log(1+ell)=log(10001) for the two positive growing terms,
with all other terms enclosed on the compactified tail box.
This covers every ell>=10000, not finite sampling.
Local command: timeout 90 python check_grh_bmor_large_iv.py
tail margin [0.255274791687814121375491446236,0.482694796275147225387832866838]
PASS full large scalar envelope 654 cells; max depth 15
minimum lower margin 0.000672686730911361360348305601856
Commit 993fbb6e, local and fetched blob
ddda83241907bf74ad65e5d79fc13b137dfb3f94 agree.

## Remaining

Both analytical regions now have an independent direct scalar
replay conditional on the original analytical reduction and
Gamma bounds. The eight individual published large-range
numerical majorants are no longer dependencies of this route.
Retain old scalar tests for cross-checks. No proof of all
transcendental enclosures inside Lean; interval backend trusted
for this receipt. Need formal actual phase/Jensen transport,
weighted maximum-principle transport, shifted Stirling remainder,
rigorous kernel replay, original certified finite zero census,
and original EP finite Perron/progression assembly.
No CI, merge, or unconditional RH/GRH/security claim.
