# TG178 — optimal signed endpoint budget and consumer-first separator order

14 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry #1589 b2ae4d60a9e5a7e064eec444bcfe4adda52b719b. Reuse [TG177 OS1–5](YMClayP408OuterShellResummation20261214.md), BA91–94, FG1–7, [TG143 TB2–3](YMClayP408TerminalBandCut20261214.md) and P.408. Standard positive/negative spectral parts of real symmetric matrices, congruence of quadratic forms, conditional expectation, and finite positive transfer calculus; Wilson Phys. Rev. D 10 (1974) 2445, DOI 10.1103/PhysRevD.10.2445; Lüscher DOI 10.1007/BF01614090. Preserve the original donor/JMD/reviewer provenance under Docs/SourceAttributionPolicy.md. New DASHI application: sharp endpoint envelope for each admitted shell and its consumer-first order. No physical rate claimed.

## EB1. Optimize the actual TG177 endpoint inequality

Let G_1 and G_0 be the actual endpoint innovation Grams of a fixed shell (or fixed shell subset) from OS5, and T the original fixed real symmetric signed form. Write T=P-N with P,N positive semidefinite. The exact integrated shell response is Tr[T(G_1-G_0)]. Any such decomposition gives the one-sided upper bound B=Tr(P G_1)+Tr(N G_0). The usual spectral split of T is not generally optimal for the actual endpoint Grams.

Put H=G_1+G_0, K=H^(1/2) T H^(1/2). Then

    inf_(P,N>=0, P-N=T) B = Tr(T G_1)+Tr(K_-),        (EB1)

where K_- is the nonnegative magnitude of the negative spectral part. For H positive definite, set X=H^(1/2) N H^(1/2). The constraints become X>=0, X+K>=0; the objective is Tr(T G_1)+Tr X. Compress the second inequality to the negative eigenspace of K and use X>=0 to obtain Tr X>=Tr K_-. Equality holds at X=K_- and hence N=H^(-1/2) K_- H^(-1/2), P=N+T. For singular H the lower bound still holds by congruence. For the reverse inequality use the positive definite construction at H+eps I, then Tr(N_eps H)<=Tr(N_eps(H+eps I))=Tr[((H+eps I)^(1/2) T (H+eps I)^(1/2))_-], and take eps down to zero by finite matrix continuity. The infimum need not be attained at singular H. This argument changes neither the measure nor the mark. For a shell-dependent split choose it using the endpoint data, fixed throughout the restoration; OS5 then applies to each shell. Do not choose s-dependent coefficients inside the integral.

## EB2. Two complete marks; choose the first revelation backward from the consumer

On a BA93-admitted common grid group the signed placements into a complete real left mark F and a complete signed real right mark G (or apply separately with the literal coefficients if no common grid is available). With W=(F,G), T has off-diagonal entries 1/2 and diagonal zero. For endpoint s=0,beta let f_s=E_s[F|Q], g_s=E_s[G|Q]. Write A_ks,B_ks,C_ks for the variances and cross covariance of the respective martingale innovations on shell k. Set A_k=A_k0+A_kbeta, B_k=B_k0+B_kbeta. EB1 for each shell becomes

    inf B_k^upper = (C_kbeta-C_k0+sqrt(A_k B_k))/2.    (EB2)

Indeed the trace and determinant of K are C_k0+C_kbeta and -(A_k B_k-(C_k0+C_kbeta)^2)/4. Thus the eigenvalues are (C_k0+C_kbeta +/- sqrt(A_k B_k))/2. Summing EB2 supplies an upper bound on the original signed endpoint difference; for finitely many shells the infimum can be approached simultaneously. It is a bound on the signed quantity, not its absolute value. With one common split over the entire filtration the covariance Gram is independent of revelation order and the optimal envelope is (C_beta-C_0+sqrt((A_0+A_beta)(B_0+B_beta)))/2, using total variances. No change of basis can improve the latter: EB1 optimizes over all PSD decompositions. Its unsigned variance term can remain of order one when the signed response is exponentially small.

Instead take the first sigma-field to contain both endpoint functions f_0 and f_beta, e.g. sigma(f_0,f_beta), and then reveal the remaining Q coordinates. This first field is fixed as s varies, and is contained in Q. At finite cutoff the positive endpoint densities have common null sets; take common versions. At both endpoints all later left-mark innovations vanish. Only the first shell can cost a nonzero infimum in EB2. Its A_s is Var_s(f_s), and its B_s is Var_s(E_s[g_s|sigma(f_0,f_beta)]). Hence

    R(beta)-R(0) <=
      (R(beta)-R(0)+sqrt((Var_0 f_0+Var_beta f_beta)
          *(Var_0 E_0[g_0|sigma(f_0,f_beta)]
            +Var_beta E_beta[g_beta|sigma(f_0,f_beta)])))/2.  (EB3)

This is a sufficient envelope, not a requirement to prove a stronger conditional mixing theorem. If the first field is nonlocal, no rooted-local norm or activation estimate is transferred to it by naming it a shell. The original BA94 anchor is on the full signed response, not on each projected variance. Its negative credit is retained. EB3 is exact finite-law optimization, not an assertion that the prediction variance or the left variance is bounded uniformly on the physical calendar. In particular Cauchy bounds cannot turn vanishing private innovation into collective mixing.

## EB3. Gapped control and slow physical control

Use an actual positive two-state periodic transfer K_r=(1/2)[[1+r,1-r],[1-r,1+r]], 0<r<1, with spin mark F=sigma_0. At even period N=2t its correlation is C_r(d)=(r^d+r^(N-d))/(1+r^N), with d interpreted mod N. Put G=sum_(k=-2..2) c_k sigma_(t+kb), c_(+/-2)=-q, c_(+/-1)=(1-q)^2+4q, c_0=-2(1-q)^2-6q; t>2b. Then Cov(F,G)=Q_j(q) in the original five-placement filter, E/D=(1-r^b)^2/r^b. The two endpoint laws with r0=1/4,r1=1/2, b=1,q=3/4 are both gapped. The variance of F is one and Var G tends to a strictly positive constant in each law as t increases (finite full-support joint spin law; G is not constant). Their signed response tends to zero exponentially. The best single split of the endpoint Gram therefore stays bounded away from zero. No general implication from a physical gap to small unsigned TG177 endpoint budget.

Both endpoint predictions of F are the same binary spin when Q is the full history. Reveal F first; symmetry gives E[G|F]=Cov(F,G) F at either endpoint. Denote d_s=Cov_s(F,G). EB2 now gives the sharp shellwise envelope (d_beta-d_0+sqrt(2*(d_beta^2+d_0^2)))/2, which decays exponentially. At t=24 the best single split is approximately 4.59045; the shellwise upper bound is 3.85768e-9. These are bounds on the signed endpoint difference, not on its absolute value. This shows why a consumer-directed shell order can retain useful cancellation even when the globally optimized unsigned split fails.

For the slow control r=1-a^2, b=1/a integral, t=4b, q=3/4, y=r^b tends to one; the same Q_j/D tends to (1-q)^2>0. It passes the finite-law representation and cannot be excluded by the endpoint optimization. These are finite transfer controls, not 4D Wilson ensembles or continuum counterexamples. Prior Maxwell, MV8 and neutral-chain controls remain intact.

## EB4. Actual remaining proof

Use the original complete signed outer response. EB1–3 avoid charging the full left and right variances against each other when the actual shell geometry permits consumer-first revelation. They do not establish physical decay of the conditional prediction in EB3; this may be a stronger estimate than needed, and its scope is not automatically local. No new compulsory endpoint. A common strictly positive exponent for the original signed Q_j (or existing direct P.408/thermal route) remains B2/L5. In particular no separate proof of small unsigned endpoint cost should be required: EB3's gapped control shows it can fail even with the right physical rate if the order/split is wrong. Preserve same-source H/H*, both arcs, all 60 historical rows and both false Clay flags.

Local OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 timeout 90s python scripts/check_ym_outer_endpoint_budget.py: 692 exact rational/integer assertions and 1390 floating checks PASS. Checker Git blob 467838a03b5ddd98b8e9f92d348ae6283136c57f. Full small positive periodic two-state laws enumerated, all five-placement correlations checked, dense SPD optimizer and singular regularized feasible competitors tested, slow-clock negative control. These are finite algebra/numerical controls, not Wilson coercivity. Figure generated and inspected locally. No CI, Lean/Agda kernel, independent review or master mutation.
