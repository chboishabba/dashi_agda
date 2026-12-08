# P.29 — fixed-reference thermal spectral exclusion and same-period four-word weld

7 December 2026. Johl Brown / DASHI; separate JMD/meta-introspector provenance retained. Entry #1557 9716c087; #1536 4a6e4cca, #1444 9e51dfa5, #1559 f735e506, #1291 e637a9a2, #1567 23f1febc metadata checked. Actual master physical-cube CMP116 and OpenAI source max-cut notes, #1444 physical cube note, #1536 R445 two-mark W3 cut, #1557 P.15–18, P.24–28, uniform marked UV, weighted Perron, generated physical endpoint and §56–57 reopened. Targeted audit, not exhaustive proof replay. The goal is the same selected H and P.45, not completion of every sufficient route.

## P.107–108: actual same-period four-word bound
Use the P.18 original normalized positive physical transfer P, doubled S=P tensor P, Z=Tr S^L=Z_P(L)^2, original complex marked kernel A of length f, D=A tensor P^f-P^f tensor A. On an admitted even period L=2f+r+t, r is the fixed positive reference blank arc, t its complement. At large physical period set v=t-L/2=L/2-2f-r>0. Set Y=S^(v/2) D S^(r/2), M=YY*, B=D S^r D*. Then
    R=Tr M²/Z=Tr(B S^v B S^v)/Z.
The products have four marks of length f, two short gaps r, two gaps v, total 4f+2r+2v=L. At any admitted fixed short gap d with 0<d<=v,
    Tr(B S^v B S^v)<=Tr(B S^d B S^(2v-d)).
In the positive transfer eigenbasis the coefficients are |B_ij|², symmetric in i,j. Pair the two exponents, apply arithmetic/geometric mean; zero eigenvalues vanish on strictly positive arcs. Finite-cutoff bounded marked kernels and positive trace powers justify HS products. The upper trace is on the SAME period, with four separated intervals in a fixed physical window followed by a long blank arc. Expand D and D*: at most 16 signed terms, products of original normalized separated word moments in independent copies. Retain the actual reflection, adjoint, smear and placements; unmarked slots carry P^f. The reviewed donor's separated moment convergence in the prescribed mesh-first, period-next order bounds this finite expression for each admitted fixed smear with mutually separated supports. Thus limsup_period limsup_mesh R<infinity, conditional only on that already-used source moment/placement identification. No assertion of raw Euclidean short-slab L² or overlapping point moments. Take the width limit only after band exclusion for fixed smears, using P.18 fixed-moment convergence.

## P.109–110: fixed-reference long-arc thermal projection
For any spectral projection Q of S, w_Q=Tr(Q S^L)/Z. The actual P.18 positive marked mass restricted to long-arc index i in Q is
    C_Q(r)=sum_(i in Q,j) |D_ij|² lambda_i^t lambda_j^r/(2Z)
          =Tr(Q S^(L/2) M)/(2Z).
HS Cauchy-Schwarz and Q²=Q, QS=SQ give
    4 C_Q(r)²<=w_Q R.
For positive eigenvalues let e_i=-log(lambda_i)/a, h actual physical separation increment, x=exp[-h(e_j-e_i)]. For a nonnegative bump phi supported in [exp(-h m),exp(-h delta)] with 0<delta<=m, Q_(delta,m) consists of initial indices i for which some j has delta<=e_j-e_i<=m. With actual mesh rounding use slightly enlarged fixed energy interval. Positivity and 0<=1-x<=1 imply
    integral phi(x)(1-x) dmu_(a,p,b) <= ||phi||_infty sqrt(w_Q R)/2.
Hence vanishing thermal occupation of the bad initial set suffices for direct P.45 at fixed reference; no growing-separation exp(m p) amplification, exact stationary/periodic continuum identification, or separate short-slab norm. The condition may overcount unmarked transitions; direct marked P.45 remains an alternative, not a compulsory new prerequisite.

## P.111: grouped near-vacua and actual thermal tail
Suppose the physical one-transfer energies on actual spatial boxes lie in [0,epsilon_(a,p)] union [M_G,infinity), M_G>0 uniform, epsilon tending to zero in the admitted order. Doubled energies lie in [0,2epsilon] or [M_G,infinity). If 2epsilon<delta and m<M_G-2epsilon, every transition in [delta,m] starts in the high long-arc sector (both low cannot cost delta, low to high costs too much). High initial indices then belong to the product union of the two one-copy high sets, of weight <=2 T_P, where T_P=Tr(1_(E>=M_G) P^L)/Z_P(L). With aligned n=alpha L, 0<alpha<1,
    T_P<=exp[-M_G(L-n)a] Z_P(n)/Z_P(L).
This follows termwise, keeping actual multiplicities. At p=La, limsup_period p^-1 limsup_mesh log[Z_P(n)/Z_P(L)]<(1-alpha)M_G suffices, or directly T_P->0. The shorter trace is on the same spatial box and transfer, not an asserted selected shorter-period continuum limit. P.110 then excludes every compact bump in (0,M_G) and P.18/P.3 yield the same selected gap. Allows near-vacuum clusters and high-high small differences. No finite-volume unique-phase assertion. No strict interacting spectral split or count proved here.

## P.112: actual all-group temporal anchor heat trace
At s=0, the normalized one-link density k_beta has sup k_beta<=C beta^(dim G/2) by the same quadratic-action/Haar lower partition bound as §25. Thus Tr C_beta²=||C_beta||_HS²=int k_beta²<=C beta^(dim G/2). With the existing r_*=1-c_G/beta centered edge and positive spectrum including multiplicities,
    Tr C_beta^n-1<=r_*^(n-2) Tr C_beta², n>=2.
The normalized temporal transfer is the product; restriction to the commuting gauge-invariant projection containing the constant cannot increase its trace. Therefore
    0<=log Z_P(n)<=C N_link beta^(dim G/2) exp[-c_G(n-2)/beta].
At fixed physical spatial box N_link=O((p/a)^3), beta=O(log(1/a)), n a>=alpha p>0, the bound tends to zero. This pays actual temporal anchor normalized state count as well as edge. It is not isotropic continuation. Scaling bare energies uniformly down by O(a beta) can retain a positive physical edge while microscopic multiplicity makes the fixed-period trace diverge; physical state count cannot be replaced by bare link count.

## P.113: exact common vacuum-subtracted source on the actual path
At arbitrary spatial coupling s, K_s=exp(s B_sp/2) C exp(s B_sp/2), B_sp the original sum of centered spatial plaquette multiplication operators, P_s=K_s/lambda0(s). K_s'=(B_sp K_s+K_s B_sp)/2. Differentiate the finite-cutoff normalized trace, using cyclicity and Perron eigenvalue response:
    d_s log Z_P(n)=n[Tr(P_s^n B_sp)/Z_P(n)-<psi0,B_sp psi0>].
Every differentiable excited log-ratio branch similarly has derivative <psi_exc,B_sp psi_exc>-<psi0,B_sp psi0>, with full cluster compression at crossings (§24–25). For log[Z_P(n)/Z_P(L)] subtract the corresponding L-weighted response. This is the exact original thermal one-slice vs Perron-state source difference, not the extensive uncentered norm. P.112 pays its initial ratio; sufficient remaining drift budget is integrated upper bound kappa p+o(p) with kappa<(1-alpha)M_G along the entire actual path. §56–57, F19 and P.26 own the actual signed generated score, not a proven uniform drift bound. The stationary route still needs the actual physical split or directly thermally typical relative-band separation. Do not infer either from fixed-order jets.

## Negative control and whole-programme route policy
A finite spectral comparator has eigenvalues 1, 1/2, 3/8 with 2^L copies of each excited value, fixed unit-time gap log 2. Bounded mark swaps paired high levels, A=P^(f/2) B_mark P^(f/2). At fixed f,r the one-copy normalized spectral mass at ratio 3/4 is (3/4)^(f+r)/(2+(3/4)^L), nonvanishing despite the larger absolute gap. Four-mark norm bounded. This is not a Wilson model; it refutes inference of periodic soft-band exclusion solely from an absolute gap and bounded marks without thermal count.
B0: actual selected family/action/clock/dense words; A/C reviewed scope retained; independent native/OPE replay separate. B1/B2: actual strict IR producer on P.24–26 retained generated separator, signed score and full relative gauge cycles, neutral and exceptional sectors; or P.23 low-band visibility/window, or §25/P.28 excitation transport. Do not add compulsory bare perturbative series. B4: direct P.45 remains canonical. P.107–111 supply fixed-reference thermal transport if the split/count route succeeds. Neither short-slab Euclidean norm nor stationary-state order exchange is required on THIS route. P.66 BP route still needs its own norm/mark premise if used. B5: independent continuous proof review and exact-head formal replay. Stop alternative expansion when one actual terminal is proved.
Prior art: standard HS Cauchy-Schwarz, transfer positivity, reflection, Haar/Peter-Weyl and heat traces; original Wilson/Luscher/Balaban, DASHI P.18 signed replica and P.29 fixed-reference source weld; Johl Brown research direction, separate JMD provenance. Bhattacharjee et al., v3 posted 26 Nov 2026, doi:10.20944/preprints202611.1282.v3, release/abstract inspected: uniform fixed physical box thermal pressure remains a hypothesis, fixed-size exact check not uniform theorem. No external conditional theorem imported. Clay official still unsolved.

Local execution of Python exact finite controls: 15306 PASS, local blob b023cc0d32b46730bf2b6fe9d6df5de34e491474. Connector returned different blob identifiers on publication attempts. Script candidate published from UTF-8 submission; exact local/remote byte equivalence not verified, and remote replay remains pending. No continuous Wilson integration, kernel or independent analytical acceptance. No Agda/Lean executable locally, no CI/merge/master mutation. Both Clay flags false.


P.30 receipt repair (7 December): original P.29 local file recovered, replayed with 15306 exact assertions PASS and hash-object b023cc0d32b46730bf2b6fe9d6df5de34e491474. Re-uploaded exact original bytes via base64; connector now reports identical Git blob. This supersedes earlier publication mismatch; no new continuous or formal kernel acceptance.


## 8 December 2026 — full-rank physical slab crossing calculation and its exact thermal bound (sole B)

Entry #1557 73073082, preserving concurrent P.402 shared-character gluing and literal full-slice rank obstruction, and the reverse-solved roadmap 423a5270. Johl Brown / DASHI source-specific synthesis, ChatGPT-assisted; Wilson/Lüscher, positive-kernel Perron theory, Birkhoff–Hopf projective contraction, elementary total variation and trace theory retain prior attribution; separate JMD/meta-introspector, donor/reviewer provenance. Reuse SlabSameHCurvature §§2–4 original K, master BalabanClayUniformPerronContractionExact (finite/uniform diameter distinction) and P.29 same-period thermal/mark transport; not another independent terminal or a replacement for the local physical crossing rows. This is a calculation of the entire compact slab at finite cutoff, not a claim of continuum crossover.

### 1. Full slab before absolute bounds

At finite spatial torus/cutoff use the actual Slab §2 kernel K(x,y)=M(x)M(y) times the original temporal-link Haar integral, with all spatial half-actions, all temporal plaquettes and the full gauge projection. No rank-one character compression, no bare effective coarse action. For b original time cells write K_b=K^b, integrating every interior spatial slice with the actual compact Haar measure and all temporal links. Define the full crossed-partition ratio

    D_b = sup_(x,x',y,y') log[K_b(x,y)K_b(x',y')/(K_b(x,y')K_b(x',y))].

All four terms are COMPLETE slab partition functions. In particular arbitrary one-boundary normalization factors cancel, including the Perron factors and spatial endpoint half-actions. D_b>=0, finite at every fixed cutoff/volume by strict positivity and continuity. This is an exact diagnostic of the full finite-volume slab, not the sum of microscopic signed row absolute values. It concerns full boundary states, not the thin observer. It can be much stronger than needed when spatial volume grows.

For probability rows p,q whose likelihood p/q lies in [l,u] with u/l<=R, l<=1<=u, convexity of the positive part gives TV(p,q)<= (u-1)(1-l)/(u-l). Maximizing at l=1/sqrt(R), u=sqrt(R) gives TV<= (sqrt(R)-1)/(sqrt(R)+1). The degenerate R=1 case has identical rows. Thus every positive terminal weighting H(y) of K_b gives normalized rows with TV diameter <=tanh(D_b/4), uniformly over the terminal weighting. For the exact stationary physical Markov operator P=K h/(lambda0 h) of Slab §2, its b-step rows obey the same bound. Every nonconstant nonzero eigenfunction is continuous by the continuous kernel and the positive continuous h. Oscillation contraction for real eigenfunctions therefore proves

    ||P^b restricted to 1^perp||_2 <= tanh(D_b/4).

Use compact selfadjointness; no finite set of source probes or assumed absence of neutral sectors. This bound applies to the full positive finite-volume physical operator.

### 2. Exact thermal count from the same assembled slab

Let pi=h² dm as in Slab §2 and p_b(x,y)=K_b(x,y)/(lambda0^b h(x)h(y)) be the density of P^b relative to pi. It is symmetric and bistochastic. Fix x,x'. The ratio p_b(x,y)/p_b(x',y) varies by a factor at most exp(D_b) in y and has mean one with respect to the probability p_b(x',y)pi(dy). Hence its entire range lies in [exp(-D_b),exp(D_b)]. Integrating x' with pi gives

    exp(-D_b)<=p_b(x,y)<=exp(D_b).

In particular for b>=2 the exact positive trace satisfies
    1<=Tr P^b=int p_b(x,x) pi(dx)<=exp(D_b).

The diagonal trace formula follows by splitting b into two positive integer powers and using their HS kernels, with the original finite-cutoff positivity and trace-class powers of Slab §2. Thus the fully integrated slab comparison controls BOTH the edge and the actual normalized thermal multiplicity, without a separate number-of-links prefactor. At finite cutoff the original periodic partition ratio after vacuum normalization is exactly this trace. If an actual uniform bound D_b<=D_*<infinity at b a->ell held across the relevant spatial volumes and cutoffs, then q=tanh(D_*/4)<1, the physical finite-volume edge is >=-log(q)/(ba), and for n>=b>=2
    Tr P^n-1 <= q^floor((n-b)/b) (exp(D_*)-1).
The zero q case is rank-one, or use a positive overbound. This would supply P.111's edge/count ingredients on the same operator, with the actual P.107–110 separated mark receiver retained. Do not infer this from the finite-cutoff statement or require a whole-volume D_* as an additional necessary terminal: even spatially independent nontrivial cells can have an extensive global log cross ratio while a local influence margin and physical gap remain uniform. The existing local physical-cell rows of Slab §3 are weaker and remain preferable for growing spatial volumes.

### 3. Actual bare-action bound and why it cannot pay the crossover

For the ORIGINAL one-cell isotropic Wilson kernel, let E_s be the number of positive spatial bonds. Each temporal deficit is in [0,2], so
    exp(-2 beta E_s) <= K(x,y)/(M(x)M(y)) <= 1.
The four-factor cross ratio cancels M exactly; hence D_1<=4 beta E_s, including arbitrary rough boundary and the full Haar integral. For positive f,g, interpolate f_t=g exp(t log(f/g)). The derivative of log Kf_t(x) minus log Kf_t(x') is the difference of the averages of log(f/g) under the two normalized rows with terminal weight f_t. By section 1 it has absolute value at most tanh(D_1/4) osc log(f/g). Integrate t from 0 to 1 and take sup over x,x'. This proves the Birkhoff–Hopf oscillation contraction on this actual compact kernel. Apply to the positive columns of K^{b-1}, with the base case D_1, to obtain

    D_b <= D_1 tanh(D_1/4)^(b-1)
        <= 4 beta E_s tanh(beta E_s)^(b-1).

This is a nonperturbative whole-slab finite-cutoff bound, not a microscopic cluster expansion or a substitute for the collective fixed-physical-scale computation. On a fixed physical spatial torus E_s grows as a^-3, b as a^-1, beta as log(1/a). The explicit upper bound then diverges: tanh(beta E_s)^(b-1) tends to one. In particular this crude estimate cannot certify any common physical q<1; it gives no lower bound on the true D_b and is NOT evidence of masslessness. A common finite-volume contraction without a cutoff-uniform physical margin is insufficient. Even if a volume-uniform local bound is obtained instead, the selected mesh-first/period-next marked receiver and actual F_j signed forcing must remain intact; do not infer the stronger absolute multiscale sum just from an endpoint gap. No reverse propagation claimed before the actual physical-scale estimate.

External source verified in actual November 4 BBLR v7 PDF, title page and Thm161/164, pp.85–86, https://hexagonmath.org/pdf/2610.00341v7: coarsest thin straight-path SU2 estimates on restricted tori, not uniform full-tuning averaged cube estimate. Existing P.96–97 prove why thin reference erasure cannot supply physical marked information. The proposed fixed-scale-first execution still needs the actual nonperturbative coherent compact interaction, not another local extraction or a global diameter hypothesis. Sole P0 unchanged, guarded P.410 full signed initial/forcing cylinder or P.408 direct full fixed-smear decrement. Both Clay flags false.

Local OPENBLAS_NUM_THREADS=1 timeout 90s python scripts/check_ym_full_slab_crossing.py: 15840 exact Fraction assertions PASS, executed blob e34a94a433e2cc733864ce9cfb83c90ee83e2b05. Controls positive PSD finite reversible kernels with nonuniform stationary law, arbitrary terminal weights, sharp odds/TV inequality, composed kernel ratios, normalized density/trace and minorization. They do not test continuous Wilson Haar integration, a physical coupling crossover, uniform analytic rates or formal kernel acceptance. No CI/master mutation/merge.
