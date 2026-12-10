# P.408 TG9–11: retained bridge amplification and relative geometric threshold

10 December 2026. Johl Brown/DASHI, ChatGPT-assisted. Entry #1589 b1037d99af. Reuse [TG1–8](YMClayTerminalFixedSmearUrsellCylinder20261208.md) and [SlabSameH §§10.2, 10.3, 18.3](YMClayTerminalSlabSameHCurvature20261204.md), on the original stationary gauge-invariant Wilson boundary law. Standard positive operator resolvents, variational shorting, reversible trace chains and Cheeger/Lawler–Sokal retain attribution; original Wilson/Balaban and distinct reviewed donor/JMD/meta-introspector provenance retained. Optional sufficient route, not another terminal requirement.

**TG9 — exact variational shorting commutes with rational amplification.** Let H be a bounded positive operator on G ⊕ B. Denote by sh_G H its shorted form, i.e. <g,sh_G H g>=inf_b <(g,b),H(g,b)>. This bounded positive quadratic form exists even when the exceptional diagonal has no bounded inverse (equivalently take the distance to the closure of H^(1/2) applied to the B subspace). For integer n>1 set s=n-1, F_n(H)=n H(I+sH)^(-1). Completing the square gives
    <f,F_n(H)f>=(n/s) inf_y [||f-y||²+s<y,H y>].
To short this form fix f_G=g and minimize over f_B, y_G, y_B. Infimization over f_B sets f_B=y_B, eliminating exactly the exceptional mismatch, then infimization over y_B gives the shorted H. Hence
    sh_G F_n(H) = F_n(sh_G H).
For n=1 this is immediate. This is an exact identity for the rational amplifier only, not sh_G(I-P^n)=I-(sh_G P)^n. No assumption of commuting colour operators, bounded inverse of the bridge killed block or exceptional mass bound is used. Shorting is order preserving by the infimum definition.

**TG10 — source-native physical-time trace comparison.** SlabSameH §18.3 gives I-P >= (1/12) sum_i (I-K_i), K_i=J_i*J_i, J_i f=E[f(X_0)|B_i], with original latent bridge sigma fields. K=(1/6)sum_i K_i is a positive self-adjoint Markov operator on the original stationary physical space; H=(I-K)/2. By §10.2, I-T=I-P^n >= F_n(H). Short both sides on the TG1 retained region G_reg. TG3–8 identify sh_G(I-T)=I-S. Write H_G=sh_G H. Then
    I-S >= F_n(H_G).
If S_K is the trace Markov kernel of K on G_reg, H_G=(I-S_K)/2. The identity holds directly as a variational form even when K has closed exceptional classes. For a reversible stationary chain, the trace is the first return to G_reg after at least one step; stationary recurrence gives return almost surely for pi-almost every retained start. Equivalently take the monotone sum of nonnegative excursion kernels. The Dirichlet minimization identity follows by the harmonic hitting extension (bounded on bounded retained tests, then L2 approximation); no bounded killed inverse is required. S_K is PSD since the direct compression and every excursion term are PSD; all commute claims concern only functions of the same operator. No use of auxiliary step count as physical time.

For n>1 set q=(n-1)/(n+1). On the original retained law,
    R=(1-q) sum_(j>=0) q^j S_K^j,
    F_n(H_G)=n/(n-1)(I-R).
R is a geometric mixture of all retained bridge paths, including each excursion before its return. On any common retained cut F,C, indicator energy gives
    w_S(F,C) >= n/(n-1) w_R(F,C)
             = n/(n-1) (1-q) sum_(j>=1) q^j w_(S_K^j)(F,C).
All factors are normalized under the same original stationary measure; conditional colours can be correlated and paths can revisit links. This is a relative cut estimate without dividing an absolute exceptional operator error by pi(F). The independent auxiliary random choice of path length is just a resolvent representation, not independent physical futures or a new physical transfer.

**TG11 — weaker microscopic geometry suffices.** Let gamma_K be the gap of S_K on the centered retained law, in [0,1]. Spectral calculus and TG8 yield
    gamma_reg >= n gamma_K/[2+(n-1)gamma_K],
    kappa_T >= (1-sqrt(d_a)) n gamma_K/[2+(n-1)gamma_K].
Thus liminf n gamma_K>0 suffices at fixed physical tau and admitted TG7 calendar, even if gamma_K->0. For a positive microscopic trace conductance h_a, Cheeger gives gamma_K>=h_a²/2. Hence
    kappa_T >= (1-sqrt(d_a)) n h_a²/[4+(n-1)h_a²].
The sufficient scale is h_a>=C sqrt(a), uniformly over admitted volumes, for n=ceil(tau/a): liminf kappa_T >= tau C²/(4+tau C²). The corresponding conditional physical energy lower bound is log(1+tau C²/4)/tau, subject to all original same-H and ordered-limit admissions. This is not a necessary exponent; a direct spectral or geometric-time cut estimate may be stronger.

For every cut F,C partitioning G_reg, §18.3 conditional capacity and variational minimization give
    w_(S_K)(F,C) >= (1/6) sum_i E[u_i v_i/(u_i+v_i)]
with 0/0=0, u_i,v_i the original bridge conditional cut masses. Thus it suffices to establish the sum >=6 C sqrt(a) pi(F) for every F of positive mass at most pi(G_reg)/2. This improves the earlier TG6 constant-overlap sufficient requirement by amplifying the entire collective bridge form, not by adding individual amplified link bounds. If gamma_K is very small or zero this sufficient comparison may be uninformative, not a counterexample to the original Wilson gap. The shared-circulation, full retained path and zero-grade response must still be evaluated on the actual joint stationary bridge law. No independent exterior approximation or all-cuts assumption is asserted as proved.

**Exact next payment:** actual isotropic bridge-trace spectral floor at order a, or overlap floor at order sqrt(a), or direct geometric-time relative retained cut flow. Direct signed P.408 remains an independent bypass of this stronger finite-cutoff route. A0/C1 applicability/reconstruction, G1 interacting all-group endpoint, B1 physical marks and calibration, B3 same-H/full vacuum and V1 formal/independent acceptance remain open. Both Clay flags false.

**Validation:** local Python/SymPy rational checker (3427 exact assertions PASS, 90s cap), including nonuniform noncommuting conditional readouts, variational shorting/amplification comparison and resolvent identity, not continuous Wilson integration. Scalar determinant factorization in the existing rational Agda owner is source-written, not kernel replayed. No CI, master mutation, independent acceptance, or actual positive Wilson cut estimate.
