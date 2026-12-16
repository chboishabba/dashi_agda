# TG124 — reflected Laurent bounds on the original late clock

14 December 2026. DASHI, ChatGPT-assisted. Entry #1589 02925a1c9. Use [P.408 SY1–3, family.1–3 and the backward witness](YMClayTerminalFixedSmearUrsellCylinder20261208.md), [WT7–9](YMClayP408WeightedBC5Transport20261214.md), [EL1–3](YMClayP408EqualLengthDual20261214.md) and [MD1–6](YMClayP408MatchedDyadicTransport20261214.md). Wilson DOI 10.1103/PhysRevD.10.2445, Lüscher DOI 10.1007/BF01614090, [NIST DLMF 18.5.1](https://dlmf.nist.gov/18.5#E1) for the classical Chebyshev identity. Preserve donor, JMD and reviewer provenance. The following signed two-sided construction, coefficient budget and late error estimates are repository deductions.

## RL1. Keep the reflected pairing throughout

Work at fixed finite original period and mesh with the complete interacting normalization, paired H and literal adjoint as in SY2. Use b for that microscopic increment, not twice that increment. For X in WT7 take the direct sum of the prescribed orientations with the same normalization as D. For D_j>0 write q_j=||C X||²/D_j. The two orientations have the same squared multiplier t. In SY2 notation y is the smaller to larger eigenvalue ratio raised to b. With F_* the total original earlier forward mass,

    D_(j+k) = integral [y^(j+k)+y^(j+J−k)] dA_*,
    q_j D_j = integral t(y) [y^j+y^(j+J)] dA_*,
    t(y)=((1−y)/(1+y))²,   J>=0.                              (RL1)

Use only shifts with both blank arcs admitted on this SAME period. The backward exponent changes by −k, including on crossing the center. Equal-energy pairs have already vanished. Reciprocal Laurent multipliers act on both terms identically. No thermal occupation bound and no Jensen replacement of the reflected square by raw variance.

## RL2. Bound both sides by physical shifts

For m>=2 and j>=m set x=(1−y)²/(4y), t=x/(1+x) and

    B_± = 2·4^(−m) (1+x)^m [T_m((1−x)/(1+x)) ± 1],
    P_± = t (1−B_±).

B_+ >=0 and B_- <=0. At x=−1 the polynomial B_± equals 1 by the leading coefficient of T_m, so P_± are polynomials in x of degree at most m. Thus P_±=sum_(|k|<=m) a_k^± y^k with symmetric real coefficients summing to zero. Define L_m=sum a_k^+ D_(j+k) and U_m=sum a_k^- D_(j+k). Then

    L_m <= q_j D_j <= U_m,
    U_m−L_m <= 8 F_* /(m² 4^m).                              (RL2)

Indeed with z=(1+y)/2, y^m(P_-−P_+)=4·4^(−m)(1−z)² z^(2m−2). Its last factor peaks at z=1−1/m and is <=1/m². Use j>=m on both arcs. A negative lower value is possible and must not be squared as a lower certificate.

The exact coefficient budget is sum |a_k^±|=m/2 for EACH side. To see this, put b_k=(−1)^k [y^k] B_±. For positive y expand the real part of (1+i(y−1)/(2 sqrt(y)))^(2m) using 1+i(y−1)/(2 sqrt(y))=i(sqrt(y)−i)^2/(2 sqrt(y)). This gives

    b_k = 2·16^(−m) [binom(4m,2m+2k) ± (−1)^k binom(2m,m+k)].

The first binomial dominates by duplicating a chosen subset. These symmetric probabilities sum to one by evaluation at y=−1. Their second moment is m/4: the alternating 2m binomial has vanishing moments through degree two, and the even part of the 4m binomial has half the full centered second moment by the same differentiation of (1−z)^n at 1, with index rescaled by 1/2. For formal Z,

    B_±(−Z)−1 = (1−Z)²/Z sum_(r=1)^m b_r
                       (1+...+Z^(r−1))(1+...+Z^(1−r)),

where the second sum runs in descending powers starting at zero. Hence −P_±(−Z) has nonnegative coefficients after replacing (1−Z)² by (1+Z)² on the right. At Z=1 the result is 4 sum_(r>0) r² b_r=m/2. This linear error amplification concerns actual shifted D's, not individual terms in a monomial expansion in x.

## RL3. Close the earlier-reference cost of the actual TG119 dual

Use EL1's positive row guards and both orientations, j>=2m. On each spectral entry the signed residual y_m−w is −w times

    e_m(t)/(1−t)^m = 2·4^(−m)(1+x)^m T_m((1−x)/(1+x)).

Here y_m denotes the transported test, not an eigenvalue. Since |w|²=t |X|² entrywise, y^(2m) times the squared error multiplier against |X|² is bounded by 4·16^(−m)(1−z)² z^(4m−2), at most 16^(−m)/m². Thus

    ||y_m−w||² <= 2 F_* /(m² 16^m).                          (RL3)

In particular the relative EL3 projection loss is at most this divided by D_j. This bypasses the unknown D*/D of the shortened two-sided kernel. No corresponding claim for deleted-row derivatives. At the original quarter calendar take m=floor(j/2), or reduce by a fixed number for row guards, since the shorter blank length is r_*+jb and the EL pads are half the corresponding blanks up to the fixed half-cell shift. For a general insertion require the literal EL representation and guards. RL2 alone only needs the SY shifts.

Take the admitted mesh limit first at each fixed physical period. On the backward hypothetical slow witness with D_j>=c_w r^j, F_*<=exp(o(j)), choose a sufficiently soft band with r>1/2. RL2 divided by D_j tends to zero at rate at least log(2r) per j up to subexponential factors, RL3 at log(4r). The same comparisons hold with limsup/liminf bounds on reference and denominator. These are consequences of the previously specified witness admissions, not lower bounds on the true spectrum. They do not assume that q_j is positive uniformly. The acquisition loss is now paid even if q_j tends to zero, in additive normalized units.

## RL4. Eliminate the private variance cost on this route

For either stencil replace each separated correlation in D_(j+k) by the covariance of its two actual conditional means given the same nonincident full-column complement Q. Use the original marginal throughout. The connected subtraction cancels in the second difference by translation. If each oriented correlation has expected absolute conditional covariance <=epsilon, then

    |L_m−L_m^Q|, |U_m−U_m^Q| <= 2 m epsilon

for one orientation, summing the bounds with the actual orientation weights. This follows from the coefficient norm and the three weights 1,−2,1. In particular family.1 gives epsilon=2 B_F B_G sum Psi_i(K_min), with the minimum available two-arc switch count over the entire window. For the original polynomially capped fixed words, fixed bounded block widths/congestion and polynomial family count, this vanishes superpolynomially in mesh at every fixed late physical period: m is then fixed and both blank distances remain positive physically. Likewise family.3 permits its successive one-sided replacements with its stated padding. No new moment admission for a generated action. One can retain the original bare marks here because the separated generated contacts in [CTW1](YMClayP408GeneratedCollectiveTransport20261214.md) cancel exactly in its scope. No MD6 initial private average variance divided by D is necessary. We did not bound that variance or claim this removal on coincident supports.

Consequently the remaining lower estimate here is solely on the signed retained L_m^Q relative to the actual D_j.
## RL5. Actual retained autocorrelation

For a real translated slice mark let h_i=Qh(t+i b) with Q time-translation invariant. Define e_i=h_(i−1)−2h_i+h_(i+1) and W_(r,i)=sum_(l=0)^(r−1) (−1)^l e_(i+l). If the initial reference separation is r_* microscopic steps, use a second copy of this notation based at t+r_* (prime). Then

    L_m^Q = sum_(r=1)^m b_r Cov(W_(r,0), W'_(r,j+1)),

using the plus coefficients and the single orientation convention. Indeed the central second difference of D at j equals Cov(e_0,e'_(j+1)) by translation. The remaining Laurent factor is the triangular sum in RL2 evaluated at −y since P_+=(1−y)²/y times that sum. Expanding both packets gives exactly its alternating coefficients, of total absolute weight sum r² b_r=m/8 before central differencing. Pair literal reflected partners for oriented paths, without asserting they are identical. This identity needs no positivity of the retained transfer. The unknown is a long-lag cross covariance, not the equal-time packet energy. Next bound the signed overlap of these packets on the surviving spatial exterior, with the original D measured on the same Q up to the RL4 error. Positivity of the coefficients after modulation does not imply positivity of the modulated Wilson correlations. In particular for the positive two-state transfer with eigenvalues 1 and 1−1/n², sign mark and b=2n, q_j<=4/n² even with arbitrarily long admissible pads. Exact acquisition therefore cannot supply a uniform BC5 margin. No new compulsory route. B2/L5 open, A0.1, A0.2/C1, B1/B3 same-H scope, G1 and V1/V2 unchanged. Both Clay flags false.

[Local checker](../../scripts/check_ym_reflected_laurent.py) passed 2,802 exact assertions including polynomial division, coefficient signs and norms, both reflected exponents, dual residual, negative lower example, normalized transfer traces and arbitrary periodic retained arrays. Finite algebra only. No continuous Wilson integration, kernel replay or independent acceptance.
