# TG148 — marked diagonal-pair budget and actual outer-pin affinity

14 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry #1589 aa8936cacd1813a44c7e7a74278c9b84a8ab8214. Reuse [BA24–29](YMClayP408FullSpatialBidi20261210.md), [TG145 LA1](YMClayP408LocalAcceleration20261214.md), [TG146 EO1–3](YMClayP408TemporalEndpointOrbit20261214.md), [TG147 GP1–4](YMClayP408GELUProductParity20261214.md), [TG100–101](YMClayP408EndpointSwapPurity20261213.md), [TG143](YMClayP408TerminalBandCut20261214.md), and the existing [X369 GELU parity donor](../roadmaps/X369R4GELUParityChartHistoryMaxCut20261117.md). Wilson DOI 10.1103/PhysRevD.10.2445; Lüscher DOI 10.1007/BF01614090. Standard Hellinger affinity, conditional Cauchy–Schwarz, triangular discrimination and geometric/arithmetic density means are prior mathematics. New DASHI weld is the simultaneous marked diagonal-pair odd/even budget and its actual closing-arc counterpart for the original three-slice velocity. Preserve JMD, donor, meta-introspector and reviewer attribution. No neural activation is inserted into the action.

## MP1. Forward: the actual normalized marked middle source

For the EO1 aligned compact-group middle-slice Wilson law, with its full spatial magnetic factor, let
    P(dz) = nu_xx(dz), Q(dz) = nu_yy(dz), N(dz) = nu_xy(dz).
Here P,Q are the counterfactual diagonal middle-source laws, not independently sampled original periodic histories. With respect to the common Haar reference their densities satisfy
    n = sqrt(p q)/H, H = int sqrt(p q) > 0.
This follows because the unnormalized xy electric weight is the geometric mean of the xx and yy electric weights, with the complete common middle magnetic action retained. It is precisely BA27's H=exp(-J), not a new source assumption. These are aligned middle laws; do not identify their marked covariance with the full outer-pin posterior Gamma of GP2.

Put mu=(P+Q)/2, t=(p-q)/(p+q), d=1-n/mu (density ratios). Then
    E_mu t = E_mu d = 0,
    t² + H² (1-d)² = 1,
    E_mu t² + H² E_mu d² = 1-H².                         (MP1)
For any real vector of bounded literal marks h, write
    o = (E_P h-E_Q h)/2, e = (E_P h+E_Q h)/2-E_N h.
Thus o=E_mu[(h-E_mu h)t], e=E_mu[(h-E_mu h)d]. Cauchy applied in each mark direction proves the simultaneous PSD budget
    oo^T + H² ee^T <= (1-H²) Cov_mu(h).                  (MP2)
The coefficient H² and common mixture variance must be retained. At H=1 all differences vanish; at H near zero the even constraint weakens. This compares the two actual normalized source responses, not two separately chosen score bounds. It is a local forward bound, not a lower bound on physical BC5. The diagonal source means are not h(x),h(y).

A stronger near-coincidence even estimate follows from r=1-sqrt(1-t²):
    0 <= r <= t², E_mu r=1-H, d=(r-E_mu r)/H.
Hence H² ee^T <= Var_mu(r) Cov_mu(h) <= E_mu[t^4] Cov_mu(h). Together with oo^T <= E_mu[t²] Cov_mu(h), this is an exact nonlinear parity budget of the GELU type without truncation. It is not an assertion that t is small for typical full-volume endpoints.

## MP2. Actual bounded local source variation and the remaining diagonal correction

Using BA27, write N=nu_xy and L(z)=beta sum_e (rho(x_e)-rho(y_e)) dot rho(z_e) in the normalized real matrix metric (with the appropriate Wilson coupling convention). Then P=N exp(L)/E_N exp(L), Q=N exp(-L)/E_N exp(-L). With delta=(log E_N exp L-log E_N exp(-L))/2,
    t=tanh(L-delta).
If the difference is confined to a selected link set and |L|<=m, then |delta|<=m, |t|<=tanh(2m). MP1–2 yield exact bounded local estimates for both marked responses at arbitrary magnetic coupling. In particular
    oo^T <= tanh²(2m) Cov_mu(h),
    H² ee^T <= tanh⁴(2m) Cov_mu(h).
Also 2J=log E_N exp L + log E_N exp(-L) <= m² by integrating Var_(N tilted by sL)(L)<=m² against the triangular weight on [-1,1]. Hence 1-H²<=1-exp(-m²). This is a quantitative finite source estimate; m=beta times a sum of actual endpoint relative chords need not be small at the physical clock, and full-volume differences can be extensive. The original conditional Bessel/chart estimates may improve it on their admitted regular sets, without importing an unproved diagonal-law moment estimate.

The missing diagonal calibration is explicit:
    a_h = h(x)+h(y)-2 E_N h
        = [h(x)-E_P h]+[h(y)-E_Q h]+2e_h.
The analogous endpoint velocity v_h equals o_h plus half the difference of the two bracketed diagonal corrections. These equalities retain every term. The even/odd source bounds do NOT bound those corrections, nor turn the raw central readouts into their outer-pin conditional means. GP4's full covariance budget remains exact and includes the moving orbit posterior.

## MP3. Backward: integrate the actual outer odds, keeping the closing arc

Use TG145's l,r>=1, L_bridge=l+r+2, and common Z=Tr K^(2 L_bridge). Now x,y are the two literal central endpoint slices; for the outer-pin integration one can use the gauge-integrated strictly positive symmetric transfer kernels on the actual endpoint reference. If using EO1's aligned raw frame variables, keep their actual joint marginal; the outer kernels are gauge invariant and the central factor does not affect the paired pin odds.

Conditional on x,y, the outer-pin law and the law after exchanging x,y have respective unnormalized densities
    U(p,q)=K^l(p,x) K^r(y,q) K^L_bridge(p,q),
    W(p,q)=K^l(p,y) K^r(x,q) K^L_bridge(p,q).
The last factor is the original return arc. Their integrals are both
    R(x,y)=K^(2 L_bridge-2)(x,y)
by symmetric composition; this equality does not require equal pads. The two-step central factor cancels from the normalized pin laws, not from the central-pair marginal. Define
    H_out(x,y) = int sqrt(U W) dp dq / R(x,y)
               = <F_x, K^L_bridge G_x>/R(x,y),
    F_x(p)=sqrt(K^l(p,x)K^l(p,y)),
    G_x(q)=sqrt(K^r(q,x)K^r(q,y)).
Both x and y are arguments of F_x,G_x (suppressed in their names). This exact positive overlap has no independent-redraw approximation and requires no shorter-period partition.

On the equal mixture of the two normalized pin laws the odd score is tau=(U-W)/(U+W), the very same EO3 bias. Its second moment is exactly
    T_out(x,y)= [1/(2R(x,y))] int (U-W)²/(U+W) dp dq.
The pointwise Hellinger identity MP1, or sqrt(1-tau²), proves
    1-H_out <= T_out <= 1-H_out².                       (MP3)
The same tau² expectation holds under the paired central-orientation law: the central gauge-integrated pair marginal is symmetric under x,y, and both tau² and v_h² are invariant under exchanging them. With pi_2(dxdy)=K²(x,y)R(x,y) dm²/Z, conditional Jensen in EO3 therefore gives
    ||V_h||² <= int v_h(x,y)² T_out(x,y) d pi_2
              <= int v_h(x,y)² (1-H_out(x,y)²) d pi_2. (MP4)
Here V_h is the padded physical conditional velocity; v_h=(h(x)-h(y))/2 is raw. For slice marks both are the original LA1 objects. The pair law and outer score have not been changed. MP4 is an upper bound, not equality with the squared projected velocity. No assumption of independence of the outer pins or their reflection partners.

Consequently the admitted slow witness E/D<=epsilon requires
    b² int v_h² (1-H_out²) d pi_2 >= (1-epsilon/12) D.  (MP5)
This is a concrete central-pair necessary estimate with the actual return arc integrated, not an unweighted purity or local derivative. A strict common upper budget below D on the hypothetical late witness would contradict MP5 and suffice, but is not proved. For reference the local H of MP1 concerns the two middle-source diagonal laws; H_out concerns distant pin predictions on the same original period. There is no general identification or proved uniform comparison of the two. In particular a favourable local stiffness or small source difference is not a long-range contraction.

## MP4. Disposition

The marked normalized middle-source parity budget is supplied, including nonlinear even remainder; the backward velocity test now needs only the actual central-pair weighted overlap integral, or its sharper exact triangular-discrimination integral. The remaining forward mathematical work is to estimate that integral on the ordered slow-witness calendar using the actual shared-loop and collective exterior propagation, or establish the original BC5/P.408 exclusion directly. No uniform physical floor, local-to-global contraction, diagonal calibration, or new necessary gate claimed. TG147's full nonlinear covariance identity remains; A0.1, A0.2/C1, conditional B1/B3, G1, H04–06, V01–04 and 60-row TG141 crosswalk unchanged. Both Clay flags false.

Verification: local container executed OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 timeout 90s python scripts/check_ym_marked_pair_budget.py (local file at /mnt/data/check_ym_marked_pair_budget.py), 4186 exact rational assertions PASS, Git blob 4a93bbfeb73ff4beb6264886f59b406c8ca05c3e matches remote readback. Sixteen interacting seven-link Z2 two-square conditional-law fixtures, 27 signed mixed mark combinations each, and 27 positive symmetric three-state transfer/padding fixtures (equal and unequal pads), including exact return-arc normalization and rational min-affinity bounds. These are finite algebra checks, not continuous Wilson integration, a test of the uniform physical estimate or Agda/Lean kernel acceptance. Lean/Agda not found on local PATH. No CI, subagents or master mutation.
