# Paper 9 — finite separation without general integration, and sharp interval-return obstruction

1 December 2026. Source-written mathematics, no native kernel acceptance. Prior art: Niven's polynomial irrationality argument (1947), finite Taylor and polynomial calculus; DASHI original-source transport and signed indexed observer; JMD/meta-introspector architecture separately attributed.

## A. Remove the general derivative/interchange obligation from the separation route

Retain the previous n=2(8b)^2, even, for r=a/b in [3,4], and the literal Niven f and F with F''+F=f, F(r)=F(0) integer. Use finite polynomial derivative only. Let

S_J(x)=sum_{j=0}^J (-1)^j x^(2j+1)/(2j+1)!,
C_J(x)=sum_{j=0}^J (-1)^j x^(2j)/(2j)!,
e_J(x)=(-1)^J x^(2J+1)/(2J+1)!.

Then S'_J=C_J and C'_J=-S_J+e_J. The finite polynomial
G_J=F' S_J-F C_J has the exact coefficient identity

G'_J=f S_J-F e_J.

Define P_J as the coefficientwise primitive of f S_J, normalized at zero; Q_J as the analogous primitive of F e_J. Polynomial identity, not a real differentiability assertion, gives

P_J(x)=G_J(x)-G_J(0)+Q_J(x).

Evaluate at the original Machin pi (sameReal transport existing on PR #1546). As J grows, S_J(pi)->0, C_J(pi)->-1 and Q_J(pi)->0 by the factorial tail and the finite coefficient bound on F. Thus P_J(pi)->F(pi)+F(0). The upper/lower inequalities on P_J(pi) can be proved from finite polynomial mesh estimates alone, without defining an integral or assuming the fundamental theorem of calculus.

For a polynomial P=sum c_k x^k on [0,4], the algebraic increment expansion gives

|P(x+t)-P(x)-t P'(x)|<=t^2 sum_{k>=2}|c_k| 2^k 5^k

for 0<=x<=4, 0<=t<=1. This follows directly from binomial terms of order >=2 (a deliberately loose bound). On the uniform mesh x_i=i*pi/M, t=pi/M, M>=4, telescope and let M grow. For each *fixed J*, this proves polynomial primitive comparison with finite left sums of f S_J, with error at most 16 C(P_J)/M. The large polynomial constant need not be uniform in J; select J for the desired uniform factorial tail, then select M. This order is essential.

Recover the bounds on f S_J from the original sine series: on [0,pi] sine is nonnegative, |sin|<=1, and on [1,2] sin>=1/3 by x*(1-x^2/6)>=1/3. This weaker lower constant is sufficient. Use the existing radius-two cubic owner; do not add a new sine inequality theorem. The number of mesh starts in [1,2] times t is >=1-2t. Also f>=0 and f>=b^n/n! there, f<= (4b)^n/n! everywhere. For fixed J with uniform tail tau_J, the finite sums are bounded above by 4(4b)^n(1+tau_J)/n! and below by (1-2t)b^n/(3 n!) -4(4b)^n tau_J/n!. Taking first M->infty, then J->infty using explicit moduli yields

1/(3 n!) <= F(pi)+F(0) <= 4(4b)^n/n! <1/2.

Polynomial increment factorization (x^k-y^k)=(x-y)sum_{i<k}x^i y^(k-1-i) gives the previous M bound for |F(pi)-F(r)| without a mean value theorem. Since F(r)+F(0) is an integer, obtain |pi-r|>=1/(3 n! M)>1/(4 n! M), retaining the previous separation budget.

### Actual native donors recovered
- Concrete.concreteCutset, BishopConcreteElementaryCutsetExact: literal signed factorial sine/cosine.
- BishopK04dK05NativeProductDischargeExact.sourcePhaseBounds: original product yields modulus.
- BishopMachinPiGlobalSineSignFromTwoBallExact.round11SinePositiveBeforeMachinPi: global strict positivity from original product and quarter equality, not a new global sign premise.
- BishopSinePositiveTwoBallFromCubicExact.oneThirdBelowSineFactor and cubic lower owner: quantitative [1,2] estimate.
- BishopMachinSelectedImaginaryPhaseWeldExact.machinImaginaryPhaseFromTwoOriginalAtans: original source phase.
- BishopOriginalFiniteNormalizedEndpointQuadratureRemainderExact and its finite power quadrature donor: finite mesh style, not a synthetic integration API.
- OriginalGlobalAcceptance.sameReal: source-written Chudnovsky/Machin identity.

Remaining native work is the concrete polynomial coefficient and finite-mesh inequality bodies, uniform compact factorial tail and the actual original atan-Cayley phase values, plus all kernel acceptance. Do not infer those inhabitants from donor names. This removes the previous *need* for a general infinite derivative-series interchange, FTC, or MVT. No new real or classical integral primitive. No Agda term of apartness claimed.

## B. Exact interval-only information barrier for fixed-lag returns

Fix fractional digit length L, width m, lag h, N=L-h-m+1>0. In a decimal cylinder with p fixed fractional digits, define comparison bits e_i=[d_i=d_(i-h)] for i=h+1,...,L. There are E=L-h comparisons. The first k=max(0,p-h) are fixed. Every subsequent comparison bit can be chosen arbitrarily: append d_(i-h) for true, (d_(i-h)+1) mod 10 for false. The referenced digit is always earlier, so choices introduce no conflict. A same-word return is a run of m consecutive true comparison bits.

Let c count complete runs in the known comparison prefix and t be its trailing true-run length capped at m-1. The exact minimum total return count is c (append false bits), the exact maximum is

c+max(0,E-k-max(0,m-1-t))

(append true bits). Both are realized by explicit full digit witnesses. This handles all overlapping windows jointly, not independent possible-return flags. For an inclusive integer prefix interval [lo,hi] with fixed integer part and length L, partition the digit trie into the common prefix, internal full cylinders and endpoint branches. Each step on either boundary adds at most nine sibling cylinders, so <=18L+2 cylinders. Take the min/max of their exact extrema. No arithmetic assumptions on unresolved suffix. This is the optimal interval-only bound.

The original partial Chudnovsky square windows were tested with these extrema; both endpoints reopened as actual integer-prefix witnesses within the interval. 270 small brute force interval fixtures and 456 original cutoff/width/lag cases; 1,615,283 counted checks, 11 tightened cases. At the deepest 4096-digit horizon the single digit lag-one bounds are unchanged at all four cutoffs: [100,3161], [196,2207], [281,1257], [374,374]. For width 3 lag 64 the corresponding exact ranges are [0,3060], [1,2010], [2,976], [3,3].

This refutes the strategy of expecting joint interval-only refinement to remove the unresolved tail: arbitrary free suffix comparisons can force persistent returns or forbid them. The obstruction concerns what the enclosure alone entails, not the actual pi trajectory or any other information in the Chudnovsky recurrence. Need source-specific cancellation/occupancy beyond the interval, or a different analytic argument. Do not promote a finite result to normality. Stop adding equivalent observers when no new asymptotic estimate results.
