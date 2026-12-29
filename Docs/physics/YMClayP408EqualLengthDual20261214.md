# TG119 — equal-length signed Chebyshev transport on the original BC5 dual

14 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry #1589 63c6c762612ec74d963123e3676a178bf6f6dc9a. Continue [TG118 SD1–5](YMClayP408ShortBridgeDual20261214.md), [TG116 WT7–11](YMClayP408WeightedBC5Transport20261214.md), [TG117 MR1–8](YMClayP408MarkedRowBudget20261214.md), and [TG85 MT1–5](YMClayP408RetainedBridgeAmplification20261210.md). Wilson Phys. Rev. D 10 (1974) 2445 DOI 10.1103/PhysRevD.10.2445; Lüscher DOI 10.1007/BF01614090. Classical Chebyshev polynomials (T_m(cos theta)=cos(m theta), leading coefficient 2^(m-1)), joint spectral calculus and orthogonal projection retain ordinary attribution. New DASHI weld: a homogeneous equal-length original placement polynomial approximates the bounded BC5 dual with an earlier SIGNED first-contrast reference error. Prior donor/JMD/meta-introspector/reviewer provenance retained. Not a new mandatory criterion or proof of physical coercivity.

## EL1. Original earlier mark and homogeneous time budget

Use the positive injective K normalized to operator norm one, including all partition factors consistently. In TG118 notation T=l+2b+r, s=T-b, i=l+b/2, b even, Z=Tr K^(2T), Z0=K^i H K^(s-i)/sqrt(Z). A=L+R, B=R-L on HS, with L,R left/right multiplication by K^b. Then X=B Z0, D=||X||², C=-B/A, t=C² via bounded joint spectral calculus. The unnormalized optimal transported target is w=-C X=t A Z0, q=||w||²/D. Take integer m>=1 with mb<=min(i,s-i) and admitted remaining support/pads. Define the actual earlier kernel

    Z*=K^(i-mb) H K^(s-i-mb)/sqrt(Z), X*=B Z*, D*=||X*||².
    Z0=(LR)^m Z*,  X=(LR)^m X*.

The earlier reference retains the SAME Z (not Tr K^(2(T-2mb))). If the earlier bridge has zero blank length, its insertion may be an operator rather than an ordinary kernel; require the earlier X* HS for the bound, and an ordinary positive-length short feature whenever using the TG118 conditional representation. Sufficient to keep positive blank steps on both sides of the mark. A=2 at the vacuum-vacuum spectral pair; |B|<=1; t<1 on positive eigenpairs. Exact joint identity

    w=4^(-m) A^(2m+1) t(1-t)^m Z*.

The actual physical full endpoint metric remains K^T(x,y)^2 dm²/Z. No normalized inverse is inserted and no auxiliary stochastic time introduced.

## EL2. Source placement polynomial with exact static deletion

For m>=1 set

    e_m(t)=(-1)^m 2^(1-2m) T_m(2t-1),
    p_m(t)=t[(1-t)^m-e_m(t)].

The leading terms of the bracket cancel, hence p_m has degree at most m, vanishes at zero, and |p_m(t)-t(1-t)^m|<=2^(1-2m)t on [0,1]. Write p_m(t)=sum_(k=0)^m p_mk t^k. Use the actual test

    z_m=4^(-m) sum_(k=0)^m p_mk A^(2m-2k) B^(2k) Z*.       (EL1)

Every term is homogeneous of degree 2m in the two commuting transfers. Expanding gives at most 2m+1 distinct placements L^j R^(2m-j) Z*, with signed coefficients. Each is a literal shifted original mark in a bridge of length s; conditional expectation divides by the same K^s. The complete transported sum y_m=A z_m has length T. No history longer than T is required, no short-period normalization and no inverse. Coefficients can be combined exactly before integration. Equal energy pairs are deleted by the factor t; by joint calculus this does NOT require eigenvector computation in implementation. For the physical spatial C3 charge projection of CT3 the placement polynomial commutes with simultaneous conjugation by the rotation; apply it to the complete charged insertion and its literal adjoint. It does not mix neutral and charged sectors or equate rotation with replica cubic zeta. Same source for general admitted path insertion only after preserving full support and placement guard.

## EL3. Relative approximation budget with earlier SIGNED contrast

The exact residual is

    y_m-w=-4^(-m) A^(2m+1) t e_m(t) Z*
         =-4^(-m) A^(2m-1) B e_m(t) X*.

Thus by ||A||<=2, ||B||<=1 and Chebyshev bound,

    ||y_m-w|| <= 4^(-m) ||X*||,
    ||y_m-w||²/D <= 16^(-m) D*/D = epsilon_m².             (EL2)

The earlier reference is a first contrast, not an unmarked partition norm or raw mark cap. More precisely the exact squared error is the integral of 16^(-m) A^(4m-2) B² e_m(t)² against the squared spectral entries of X*. This also permits a smaller source-specific bound. The formula is valid with unequal pads, D>0 and same original period. If a dictionary contains z_m, its acquired coefficient c_F is the squared projection of w/sqrt(D) onto its sum-transport span. In particular

    q >= c_F >= (q-epsilon_m²)_+,
    E/D >= 4 c_F/(1-c_F).                                 (EL3)

For y_m nonzero the one-feature certificate is |<y_m,w>|²/(||y_m||² D), computable from actual bridge difference and sum transport using SD4, without evaluating w. If y_m is zero the lower bound is interpreted as zero (EL2 then implies q<=epsilon_m²). A valid earlier-reference calendar with m->infty and D*/D=o(16^m) pays uniform APPROXIMATION of the optimum q; e.g. log(D*/D)<= (log 16-delta)m for fixed delta>0. This is an explicit testable condition, not asserted on the physical Wilson calendar. In particular the physical cell count m may be bounded at fixed physical outer pads even as a->0. Increasing m is not a free parameter. At fixed m the residual bound remains finite but need not tend to zero. An earlier late witness may be much larger than the original D; do not interchange limits or replace the ratio by an absolute estimate. Neither this estimate nor optimized acquisition proves q bounded away from zero. If q is uniformly positive and epsilon_m²=o(1), then EL3 transfers the physical margin to a finite source-placement dictionary. The theorem narrows the acquisition issue rather than solving the remaining physical coercivity.

## EL4. Signed-row and charge compatibility

If the earlier kernel still has at least one blank K on the left, write X*=K X*_- and commute its left multiplication through the polynomial/spectral multipliers in the exact residual above. Applying actual TG117 MR1 to the COMPLETE signed residual yields ||D_e(y_m-w)|| <= sqrt(c) 4^(-m)||X*_-|| for an admitted divergence-free normalized endpoint probe. Similarly on the right. With both blanks MR1's composed bound gives ||D_e D_f(y_m-w)|| <= c 4^(-m)||X*_{--}||. The earlier deleted-row norms use the same Z and must be paid against D if seeking derivative convergence. This is not differentiation of the spectral multipliers with respect to coupling; they are fixed operators at the selected source. It does not estimate derivatives of a normalized conditional mark divided by the full endpoint likelihood. Do not sum separate unsigned placement bounds, which destroy the Chebyshev error. The error is a signed kernel with common blank rows. Both charge symmetry and endpoint adjoint geometry are preserved by the transport polynomials, but neither supplies a nonzero overlap. No claim of affordable acquisition for the true continuous Wilson conditional integrals.

## EL5. Physical obstruction and validation

For the positive two-state slow control with lambda_n=1-1/n² and b=2n, every admissible dual is bounded by q=((1-lambda_n^b)/(1+lambda_n^b))² ->0, regardless of how many additional pad cells are available. The signed time filter annihilates exact static pairs but cannot turn near-static physical pairs into hard ones. TG85's late rare-active countercontrol also remains: absolute reference pruning is not relative. No actual uniform Wilson q or earlier-reference calendar has been proved. B2/L5, source and same-H acceptance and both Clay flags unchanged (false).

Local OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 timeout 90s python scripts/check_ym_equal_length_dual.py: 2,084 exact rational assertions PASS. Executed blob e022e2e7fb2012d6851c1a6578ac58349f3cab6a. Eight polynomial orders, 96 spectral-padding fixtures, exact equal-length polynomial, static deletion, relative error, dual lower bound and six slow controls. Tests finite spectral algebra only, no continuous Wilson integration. Lean scalar source only; kernel executables unavailable. No manual CI or master mutation.
