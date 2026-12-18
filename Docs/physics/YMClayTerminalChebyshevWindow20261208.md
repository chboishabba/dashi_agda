# P.55 — constructive fixed-window Chebyshev infrared witnesses

8 December 2026. Johl Brown / DASHI research direction and source-specific synthesis; distinct JMD, meta-introspector and reviewed donor provenance retained. Classical Chebyshev polynomial, Laplace/spectral calculus and moment methods credited separately. Entry #1557 eed1ab930574e0bbcb28d53245ebd80fe5607440; specialist [Paper 3](../papers/live/Paper3YangMillsClayDraft.md) reopened at entry, portfolio #1567 a13c0801 Paper 3 also reopened. This is a quantitative refinement of P.54, not a proof of the actual interacting gap. Read [P.54](YMClayTerminalFixedWindowGram20261208.md), [P.53](YMClayTerminalCoherentResponseTail20261207.md), [P.52](YMClayTerminalRetainedCollarLocalization20261207.md), and [P.51](YMClayTerminalPeriodicTimeDifference20261207.md). Preserve P.18.3 actual selected moment measure, reflection, normalization, all-phase versus selected-phase distinction and ordered limits. No replacement actor. P.55 distinct from original terminal equation P.45.

## P.236 — constructive one-sequence fixed-window filters

On the actual P.54 admitted limiting decrement measure nu_D, fix a proposed physical mass m>0, positive shift ell, and window W>0. Set rho=exp(-ell*m), b=W/4, h_n=W/(2n), q_n=exp(-h_n*m), n>=1. Use
    p_n(E)=exp(-b E) T_n(2 exp(h_n(m-E))-1)
          =sum_(j=0)^n c_(n,j) exp(-(b+j h_n)E).
Here T_n is the standard first-kind Chebyshev polynomial, defined by T_0=1, T_1=z, T_(n+1)=2z T_n-T_(n-1). Every translation belongs to [W/4,3W/4]; the physical time support stays fixed. For E>=m the argument is in [-1,1] and |p_n(E)|<=1. For 0<=E<=delta<m it is >=z_delta=2 exp(h_n(m-delta))-1>1, and the polynomial is positive and nondecreasing there. Thus
    |p_n(E)|² >= exp(-2 b delta) cosh²(n arcosh(z_delta)).
For u>=0, arcosh(2 exp(u)-1)=2 arcosh(exp(u/2))>=2 sqrt(u), because cosh x<=exp(x²/2) for x>=0 (integrate tanh x<=x). Consequently
    |p_n(E)|² >= (1/4) exp(-2 b delta)
                    exp(4 sqrt(n W (m-delta)/2)).          (236.1)
These are explicit unnormalized filters, not arbitrary optimizers or a growing-time support construction. No source estimate is used for this scalar algebra.

## P.237 — actual positive subgap mass detector and relaxed producer

Write M_D=nu_D([0,infinity)), finite at the admitted separated reference. Define the actual signed Gram defect
    D_n=c_n^* (G_ell-rho G_0)c_n
       =int (exp(-ell E)-rho)|p_n(E)|² dnu_D(E).
All soft contributions E<m are nonnegative. Every hard contribution E>=m is >=-rho, since the hard filter amplitude is <=1. Hence, for every 0<delta<m,
    A_n(delta) nu_D((0,delta]) <= D_n+rho M_D,             (237.1)
    A_n(delta)=(exp(-ell delta)-rho) exp(-2 b delta)
               cosh²(n arcosh(2 exp(h_n(m-delta))-1)).
There is no atom at zero in the actual decrement measure; if an infinity endpoint is present it is annihilated by the positive base time. The right side is nonnegative. All constants retain the original word calibration through nu_D and M_D. This gives a direct band-mass bound from a single actual finite combination at each order. In particular gap exclusion on (0,m) is equivalent to D_n<=0 for all n in this explicit sequence; the forward implication is spectral integration and the reverse follows from (236.1)-(237.1). More generally it suffices that
    limsup_(n->infinity) log(1+max(D_n,0))/sqrt(n) = 0.     (237.2)
Indeed every fixed delta<m has a strictly positive root-order amplification constant; any polynomial upper bound on the POSITIVE defect, or bounded positive defect, suffices. Even a bounded subsequence of positive defects suffices, and along a subsequence a sub-root-exponential upper bound suffices. Conversely any positive band mass forces D_n >= A_n(delta)*mass-rho M_D, at least root-exponential growth at every sufficiently large n. This is a weaker required estimate than strict contraction for every signed vector, but NOT derived for the actual retained interaction here. Require the same m>0 for each word in the actual selected dense family, not a different mass for each word; keep P.18.3 vacuum and phase qualifications. A zero measure is vacuous, not noncollapse.

For a quantitative obstruction to matched free deformation, apply the same filters to a gapped interacting measure and the P.53 gapless comparator with positive mass on (0,delta]. The interacting unshifted form stays <=M_int, the free form grows at least as (236.1) times that soft mass. Thus the ratio tends to zero with an explicit root-exponential bound, conditional on actual matching of the marks and a gap. No assertion that the interacting Wilson measure equals the free comparator.

## P.238 — finite original-period detector, mirror and coefficient budgets

Use the actual P.54 translations k_j=b_a+j k, where b_a,k are positive integers rounding b,h_n in the original calendar. For fixed n define h_a=a k, b_phys=a b_a, ell_a=a r, q_threshold=exp(-h_a m), rho_a=exp(-ell_a m). Use the actual polynomial coefficients at q_threshold, and the same original separated mark, reference t0 and decrement d. For each unequal positive spectral pair q=lambda_j/lambda_i, E=-log(q)/a, the direct decrement reference weight is A q^t0 (1-q^d); denote its positive sum measure by nu_a^+. It has mass <=K(t0); no new independent state. Let D_a=c^*(G_a^r-rho_a G_a^0)c, on the actual P.231 midpoint and blank-arc admission domain with W_a=max k_j. P.231 gives
    0<=D_direct-D_a=c^*(M_a^r-rho_a M_a^0)c
       <=K(t0) d/(L-2t0-2W_a-r) ||c||_1².
Apply (237.1) to the actual direct pair measure with h_a,b_phys,ell_a instead of h_n,b,ell:
    A_a(delta) nu_a^+((0,delta])
       <= D_a + rho_a K(t0)
           + K(t0) d/(L-2t0-2W_a-r) ||c||_1².            (238.1)
Here A_a(delta) is the corresponding explicit positive scalar. It is legitimate at every admitted finite cutoff, including high-high transitions; no inverse powers on the physical transfer and no period divisibility. The original compact-band selected limit uses P.18.3/P.54, not a claim that all near-zero finite lattice weight converges. Take mesh, period and any width limit for each fixed filter before n tends to infinity.

The coefficient polynomial is T_n(2x/q_threshold-1). Its l1 coefficient norm is at most (3+4/q_threshold)^n by the recurrence and the submultiplicative polynomial coefficient l1 norm (start at 1 and 1+2/q_threshold). Its leading coefficient for n>=1 is 2^(2n-1) q_threshold^(-n), giving a lower bound on that norm. An entrywise error epsilon has quadratic form magnitude <=epsilon ||c||_1²; worst-case equality is possible with the PSD rank-one error epsilon sign(c) sign(c)^T for these real coefficients. This concerns worst-case arbitrary entry errors, not the actual structured P.52 errors. Thus using generic per-entry errors with these filters may need exponential-in-order accuracy, even though the soft amplification is only exp(O(sqrt(n))). In particular if B=3+4 exp(W m/2) at the exact continuum placements (enlarge B slightly for rounding), an absolute uniform error epsilon_(a,p,n) is safely negligible when epsilon_(a,p,n) B^(2n)->0. The mirror estimate alone can pay orders n<=c log(p) with 2c log B<1, at bounded reference and fixed physical W, t0,d,r; this is a mirror-only schedule, not a joint spectral/moment convergence assertion. Entrywise localization errors from P.16/P.52 vanish for each fixed filter; any joint growing-order schedule additionally needs actual uniform entry error bounds and moment/placement control. No free exchange of limits. At fixed admitted J the elementary separated halo may beat exponential coefficient cost for logarithmically growing order where its uniform separation and calibration hold, but that does not bound D_n from the interacting retained sector.

## P.239 — manuscript and implementation boundary

The specialist Paper 3 reviewed/native split remains canonical: existence/local structure at the reviewed donor scope, decisive gap on the actual selected H, and separate native identification/noncollapse and acceptance. The portfolio's P.23–25 overlap/weighted-window alternatives are not serial prerequisites of P.55. This explicit witness is a relaxed producer for the direct periodic route. It does not supply a physical-scale uniform retained contraction or prove (237.2) on the interacting measure. Fixed-order generated jets, relative whitening, P.53 summability and fixed-window entrywise convergence alone do not bound this signed defect as n grows. The new target is to estimate just D_n for the explicit Chebyshev source combinations on the same local retained interacting law, with the actual source error paid. Further proof work must establish an interacting bound, not simply repeat the spectral criterion. Both Clay flags remain false.

[Exact checker](../../scripts/check_ym_chebyshev_window.py) locally executed with 90s cap: 11310 exact assertions PASS; Git blob 684c7af06f7bfc5121d5325b241efb4e02d7abfd. Covers rational polynomial recurrence/hard bound, soft monotonicity, coefficient upper/leading bounds, worst-case signed entry error, arbitrary finite periods and actual direct-minus-mirror scalar pair algebra, finite subgap bound and tiny-atom countercontrol. [Visualization generator](../../scripts/visualize_ym_chebyshev_window.py) blob b2ef96a11a87b72e9544c2c42869c171f1268721 rendered and inspected; analytical filter geometry, not Wilson data. [Agda scalar recurrence](../../DASHI/Physics/YangMills/YMClayChebyshevWindowExact.agda) writes the positive-increment Chebyshev algebra, source only; no postulates added, kernel not run. Finite synthetic spectral controls are not continuous Wilson integration, an actual measured Gram, or independent analytical verification. No CI, master mutation, merge or Clay promotion.
