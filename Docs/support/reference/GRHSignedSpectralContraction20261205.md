# Signed observer and sharp spectral contraction, 5 December 2026

## Literal public arithmetic

For a finite subset of unit residues S, arbitrary complex weights c, and the
actual Dirichlet prime sums charPsi, define C_chi = sum_(a in S) c(a) chi(a^-1).
Then phi(q) sum_a c(a) psi(a,x) = sum_chi C_chi charPsi(chi,x).
Subtract the principal term: the exact residual is sum_chi C_chi e_chi,
where e_chi = charPsi(chi,x)-principalTerm(chi,x). Its absolute value is
bounded by sum_chi |C_chi| E_chi if |e_chi| <= E_chi.
A signed balanced contrast cancels the principal contribution. This is
the actual public linear functional, not a statement about hidden factors.
Preserve the unit-group dual, including noncyclic groups. Original
orthogonality Mathlib Michael Stoll et al.; geometry framing DASHI.

The RSA-260 and bounded-recovery consumers still require a separately
proved same-object correspondence; local unit compatibility is explicitly
nonseparating (RSAFactorFibreCompatibilityCore). A public prime-count
estimate is not a theorem of global reconstruction or acquisition cost.
Do not promote secret recovery, production rank, or factoring complexity.

## Global derivative assembly (mathematical, not yet Lean proof)

Use the same W, difference of the two extended quintic transitions.
Write w(u)=W(exp u), M=sqrt(x+h). The supports of the two derivative
densities are disjoint except for possible common endpoints where both
derivatives vanish. Integrating the two slope masses gives ||w'||_1=2.
Differentiating each transition twice gives S''(t)(exp u/h)^2 +
S'(t) exp u/h, using the matching derivatives at both endpoints.
Therefore ||w''||_1 <= 2 + (15/4)(2+x/h). The first term is the
two slope masses, the second is the two weighted curvature moments
already derived. Product differentiation for k=exp(u/2)w gives
||k'||_1 <= (1/2)||k||_1+2M <=3M;
||k''||_1 <= (1/4)||k||_1+M||w'||_1+M||w''||_1
<= M(9/2+(15/4)(2+x/h)). The global integration proof bodies remain
open (actual derivative support/jet equalities and Bochner norm assembly).

## Actual unit-window infinite bound (mathematical)

Use the previous source's key n=ceil(Im rho)-1, not a different
zero carrier. Let A0 be the uniform local count constant, B=log(5q),
c=log 2, and J=ceil(log_2 sqrt(x)), so 2^J>=sqrt(x).
The three central keys -1,0,1 contribute <=9 A0 sqrt(x) log(4q).
For |n|>=2 put m=|n|-1, with two keys for every m>=1.
On 2^j<=m<2^(j+1), |n|+3=m+4 <= 5*2^j. There are exactly
2^j values of m. Retaining first-order Fourier decay for j<J and
quadratic decay for j>=J gives respective bounds
10 A0 sqrt(x) (B+j c), and 60 A0 x (B+j c)/2^j.
Hence a uniform bound on every finite subset, and on the absolutely
convergent full zero sum, is

9 A0 sqrt(x) log(4q)
+10 A0 sqrt(x) [J B + c J(J-1)/2]
+60 A0 sqrt(x) [2B+2(J+1)c].

The tail uses sum_(j>=J) (B+j c)/2^j =
2^-J (2B+2(J+1)c), obtained from the existing finite dyadic_tail
identity and vanishing linear-times-geometric remainder.
This pays the mathematical estimate O(sqrt(x) log^2(qx)), subject to
actual GRH zero location, global derivative bounds and original
count/Weil theorem. Formal infinite summation still outstanding.

## Actual Gamma density and continuous majorant

D=log q+|log(2*pi)|+20+2*pi. Evenness, monotonicity, lower bound
at zero and outer Stirling yield |muq(t)| <=
(D+log(max(1,|t|)))/(2*pi). This holds for both parities and q>=1.
For A=||k||_1, B1=||k'||_1, C=||k''||_1 and T>=1,
integrate the absolute-value majorant on both half-lines using
A on [0,1], B1/t on [1,T], C/t^2 on [T,infinity).
The result is

( A D + B1 (D log T + (log T)^2/2)
  + C (D+log T+1)/T ) / pi.

This does not assume the complex Fourier transform is even, only
the even majorant. The antiderivatives are D log t+log^2(t)/2 and
-(D+log t+1)/t; the latter tends to zero at infinity.
T=sqrt(x) yields the same asymptotic scale. Source proof bodies for
the density now present; exact whole-line integral assembly open.
No EP decimal constants inferred.
