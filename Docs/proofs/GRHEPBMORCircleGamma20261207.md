# BMOR circle primitives, corrected middle angle and direct Gamma-defect monotonicity

DASHI proof and certificates. Bennett, Martin, O'Bryant and Rechnitzer,
Counting zeros of Dirichlet L-functions, Math. Comp. 90 (2021),
DOI 10.1090/mcom/3599, arXiv:2005.02989v1, printed pp.5–7,12–19;
original attribution retained. PNT+ and Mathlib contributors,
Apache-2.0. No external implementation copied.

## 1. Literal circle and a common primitive

Write sigma=c+r cos(theta), y=r sin(theta), H=T+2, X=j+sigma
on 0<=theta<=pi. Definition 5.9 has
  L_j=log((X^2+(T+y)^2)/H^2).
From log v<=v-1 and the exact identity
  (X^2+(T+y)^2)/H^2-1 =
     [2y-4+(X^2+(y-2)^2)/H]/H,
the nonnegative squared remainder and H>=19/7 prove
L_j<=L*_j/H. This is independent of the L-function growth estimates.
The log argument must be positive; on the actual upper semicircle
T+y>0. In the original Lemma 5.8 the inequalities on log |f_m|
are interpreted with the extended log at a zero, or a.e. off the
finite set of circle zeros, not as a positive-norm assertion at zeros.

For any j, expand the quadratic and use sin^2+cos^2=1:
  L*_j=A+B cos(theta)+C sin(theta),
  A=-4+(7/19)((j+c)^2+r^2+4),
  B=(14/19)r(j+c), C=(10/19)r.
An antiderivative of (a+b cos(theta)) L*_j is
  P(theta)=aA theta+(aB+bA)sin(theta)-aC cos(theta)
     +bB(theta/2+sin(2theta)/4)+(bC/2)sin^2(theta).
Hence kappa4, kappa5, and every kappa6,j use this SAME primitive:
k4 = [P(1,c,r;1+eta-c,-r)]_theta(1+eta)^theta(-eta)/4,
k5 = [P(1,c,r;1-2c,-2r)]_theta(-eta)^theta(-1/2)/4,
k6,j = ([P(j+1,c,r;1-2c-2j,-2r)]
        + 2 sum_{k=1}^j [P(k-1,c,r;1,0)])/4
on the clipped shell theta(-j+1/2)..theta(-j-1/2).
The shell weight 1-2sigma-2j is nonnegative on that domain.
Large ell has c-r>-1/2, so all j>=1 shells vanish; middle ell
has -3/2<=c-r<=-1/2, so only j=1 can contribute. No quadrature is
needed for these correction terms. The coefficient of ell integrates
directly to the original kappa1. Trapezoid bounds for the two zeta
integrals are still the original Lemmas 5.14/5.15; no replacement
of the actual growth majorant (Lemma 5.8) is claimed.

GRHEPBMORCircleExact.lean gives the pointwise logarithm inequality,
the affine identity, explicit derivative and interval integral
receiver, nonnegative slab weights and scalar convexity proof.
The original right arc convexity can also follow from the positive
prime-power log-zeta series: each term p^(-k sigma)/k has second
theta derivative
  r log(p) p^(-k sigma) [cos(theta)+kr log(p) sin^2(theta)].
For r>=1, k>=1, p>=2, theta<=2.1, cos(theta)>=-.505 and
log2>.69 imply this bracket is nonnegative (strict for these arcs).
Uniform convergence with derivatives follows on each fixed
sigma>=1+eta>1 by comparison with sum_n (log n)^2 n^(-1-eta).
Left arc reverses theta to pi-theta; it lies within [0,pi/2].
This is an ordinary proof of the trapezoid admissibility, not the
numerical bounds of the individual zeta sums.

## 2. Exact correction of an intermediate preprint parameter check

arXiv v1 printed p19 Section 6.2 uses eta=18/(10+9ell),
c=1+505/(111ell+430), r=149/140+747/(36ell+283).
At ell=6, z=(1+eta-c)/r<-7/100, while the alternating Taylor
lower bound on cos(81/50) is >-7/100. Since arccos decreases,
theta_(1+eta)>1.62, contrary to the displayed intermediate check.
This is about the inspected arXiv version; no claim of a journal
erratum or invalidity of the final theorem. Across [5.98,28],
positive Bernstein coefficients prove z> -3/40, and the Taylor
upper bound on cos(33/20) is <-3/40. Hence theta_(1+eta)<1.65
throughout. This still satisfies Lemma 5.14's <=2.1 hypothesis.
The unavailable original middle-range numerical notebook needs
independent replay with the corrected domain.

## 3. Conservative aggregate without extra asymptotic assumption

The displayed rational upper bounds B4,B5 for k4/(pi log(r/A0)),
k5/(pi log(r/A0)) on p19, A0=c-1/2, have limiting sum -23/128.
Their sum is <=-23/128 on ell>=27.02, verified by positive shifted
coefficients. Taken with the displayed |g|+E/pi majorant, these
particular inequalities alone yield
  1/[14(T-1/5)]+1/1024-23/[128(T+2)].
At T=5/7 this exceeds 75/1024. Therefore the printed aggregate
75/1024 does not follow just from these displayed upper bounds
at the infinite ell limit; tighter actual estimates may suffice.
No assertion that the aggregate itself is false. Direct rational
positivity shows the conservative upper bound 76/1024 for all
T>=5/7. Replacing 75 by 76 in the prior large-range scalar sum
still proves the original .22737 ell + 2 log(1+ell)-.5 target:
17 compact intervals and one infinite ray certified with no
floating point. Conditional on the original individual bounds,
including g/E, no extra aggregate estimate is necessary.

## 4. Reflected Gamma phase: no need for monotonicity of E majorant

Recovered PNT+ DigammaSeries.lean (pin 471f10c8, blob
81685e8d0bce956856c8a7076e200e306782eacd) hasSum_digamma for
ALL nonpole arguments, not just positive real part. For y>0,
  Im psi(x+iy) = sum_{n>=0} y/((n+x)^2+y^2).
The reflected difference at v>=0, x>=0 is a sum of terms
  4y(n+x)v / [((n+x-v)^2+y^2)((n+x+v)^2+y^2)] >= 0.
This comparison remains true even when x-v<0. In the upper
half-plane Gamma is holomorphic and nonzero; choose its analytic
log by continuation of the usual log-Gamma. Along the line y>0
G(x)=Im log Gamma(x+iy) has derivative Im psi(x+iy). Therefore
  D(v)=2G(x)-G(x+v)-G(x-v)
is increasing on v>=0 and D(0)=0. The absolute reflected defect
is exactly D(v). For BMOR use x=(1/2+a)/2, y=T/2, v=d/2.
So every smaller displacement is bounded by the ACTUAL endpoint
defect, regardless of whether the auxiliary Stirling upper envelope
E(a,d,T) is itself monotone. Retain endpoint numerical bound,
main-term g(a,T), analytic log-Gamma phase derivative and
functional-equation phase transport as separate formal obligations.
GRHEPBMORGammaDefectExact.lean invokes the existing digamma series,
projects to the imaginary part, writes the termwise comparison and
monotonicity receiver conditional on the phase derivative.
Also recovered Mathlib PhragmenLindelof.vertical_strip and
Gamma.Deligne GammaR reflection/duplication owners; exact
Rademacher weighted growth and Gamma ratio inequality still unpaid.

## 5. Executed receipt

Local timeout 90 python scripts/check_grh_bmor_circle_exact.py PASS:
corrected angular domain and original counterexample, convexity scalar
bounds, 2 symbolic primitive identities, conservative T aggregate,
17 compact final scalar intervals plus one infinite ray. Git blob
056e6b13588f3ffbb850badf14c0c58bc18530ec matches local hash-object.
No individual kappa4/kappa5 interval certificate, full middle-range
assembly, Rademacher/left-strip growth, endpoint Gamma cap, actual
Jensen application, certified census or original EP final theorem
claimed. Lean/Agda unavailable locally; new Lean proof candidates
unelaborated, no CI or merge. No unconditional RH/GRH/security claim.
