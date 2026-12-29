# TG150 — original hyperfabric marked region and quantitative local Wilson swap loss

14 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry #1589 9b28438ab2dc2b8a4125b71d8c732ad7b6dcf8ce, 763 commits, mergeable at inspection. User explicitly identifies TG149's retained/detail split as the existing hyperfabric. Do not introduce another generic quotient architecture. Reuse [RecursiveRadixHypervoxel](../../DASHI/Foundations/RecursiveRadixHypervoxel.agda), [CoarseObservableFactorisationBidiExact](../../DASHI/Physics/Foundations/CoarseObservableFactorisationBidiExact.agda), [CoarseFineFabricCalculusExact](../../DASHI/Core/CoarseFineFabricCalculusExact.agda), [original indexed residual cube roadmap](../roadmaps/IndexedResidualCube369NineDOFMaxCut20261120.md), [P.11–13 charged local swaps in Paper3](../papers/live/Paper3YangMillsClayDraft.md), [TG97–99 signed swaps](YMClayP408RetainedBridgeAmplification20261210.md), [TG146](YMClayP408TemporalEndpointOrbit20261214.md), [TG149](YMClayP408MarkedSwapQuotient20261214.md), [TG101 EG11–12](YMClayP408EndpointSwapPurity20261213.md) and [all-group UV §§3,9, rectangular extension](YMClayTerminalAllGroupUniformMarkedUV20261204.md). Wilson DOI 10.1103/PhysRevD.10.2445, Lüscher DOI 10.1007/BF01614090. Standard Haar invariance, unitary chord triangle, Jensen and conditional expectation. New DASHI specialization is the original single-history central aligned local swap realizing the *same* mark-pair quotient as TG149's full exchange, with an explicit original plaquette-action and marked overlap estimate. No new generic hyperfabric definition. Existing abstract sectioned projection modules are not themselves a proof of this measure-theoretic disintegration or physical contraction. Preserve JMD, donor, meta-introspector and reviewer attribution.

## HS1. Forward: realize the original retained mark reversal with a local move

Use the literal raw periodic Wilson history with distinct central slices x,z,y and outer pins R, nonaliased fine 3+1 lattice and l,r>=1 as in LA1/EO1. Let I be any deterministic finite spatial link set containing the full dependency support of the original real bounded gauge-invariant slice mark h (or all members of a specified retained feature inventory). Keep the two actual central temporal link arrays. Transport x and y spatial links into z's frame using these temporal links, as in EO1. At fixed temporal frames, interchange aligned x_e and y_e only for e in I and transport back to the original slice frames. Call this involution S_I. It preserves product Haar: the frame maps are fixed left/right translations and the selected exchanges permute two identical Haar factors. Temporal links, z, outer pins and all spatial links outside I stay fixed. Gauge-invariant marks with dependency contained in I exchange exactly, including shared four/six-loop marks. No global temporal gauge or independent aligned history assumption.

The two central temporal plaquette weights at each e exchange (up to trace-invariant inversion/conjugation); their combined action is invariant. Every spatial plaquette wholly contained in I at x,y exchanges its complete action in the common frame. All spatial plaquettes disjoint from I are unchanged. The only changed action terms are spatial faces crossing I at x or y, and the two exterior temporal faces for each e in I (at x-1 and y). Denote this deterministic inventory by A_out(I), and the two central temporal faces at each e by A_mid(I). The rest of the original action including closing arc is untouched.

## HS2. Explicit action bound from the literal original plaquette geometry

Use the original Wilson action S=beta sum_p s_p with s_p=1-Re tr rho(U_p)/d = ||rho(U_p)-1||_F²/(2d) in the defining/chosen faithful unitary representation. More general normalization must carry its explicit factor. Write X_p=beta s_p. If k<=4 entries of a plaquette product change, unitary telescoping bounds its new chord to identity by the old chord plus the sum of the k changed link chords (inversion preserves chord norm). Squaring gives

    s'_p <= 2 s_p + 2 k sum_(changed e in p) c_e,
    |s'_p-s_p| <= 3 s_p + 2 k sum_(changed e in p) c_e,

where c_e=||rho(x_e_aligned)-rho(y_e_aligned)||_F²/(2d). For a changed outer face the left/right original frame transport preserves this norm. The central middle link gives

    c_e <= 2 (s_(x,z;e)+s_(z,y;e)).

At each selected spatial link occurrence at x or y, there are at most four crossing spatial plaquettes and one outer temporal plaquette. Each e has two such occurrences; hence the crude incidence coefficient 8*10*2=160 is valid. With Delta_I=S(S_I U)-S(U),

    |Delta_I| <= 3 sum_(p in A_out) X_p
                  + 160 sum_(p in A_mid) X_p
              <= 160 sum_(p in A_out union A_mid) X_p.       (HS1)

The inventory has at most 12 |I| distinct plaquettes (at most eight crossing spatial, two exterior temporal, two middle temporal per link); count actual distinct faces when sharper. This bound does not charge spatial faces wholly inside the swap region. The constant is deliberately conservative and independent of full spatial volume, beta and outer pads at fixed I. Coupling anisotropy would require retaining the actual separate coefficients; here use the original isotropic source. No unproved diagonal-law moment is needed.

## HS3. Same mark consumer, quantitative local loss

Let mu be the complete original periodic law and mu_I^s=S_I pushforward mu. Let M_I=(mu+mu_I^s)/2 and tau_I=(dmu-dmu_I^s)/(dmu+dmu_I^s)=tanh(Delta_I/2). The fixed full-history action ratio is valid because S_I is Haar preserving. On the TG149 retained consumer F=(phi(x),phi(y),R) with support in I, S_I induces exactly the same pushforward map as full x/y exchange (gauge-invariant phi). Therefore both full swap laws have exactly the same F marginals as this local experiment; this is the original consumer-relative factorisation principle. In particular TG149's tau_F=E_(M_I)[tau_I|F] and B_F=E_(M_I)[v² tau_F²], v=(h(x)-h(y))/2. No requirement to calculate a full-boundary odds ratio. Jensen or the existing MQ2 weighted projection identity gives

    B_F <= E_(M_I)[v² tau_I²]
        = ell - E_mu[v² sech²(Delta_I/2)],                 (HS2)
    ell=E_mu v².

The equality uses invariance of v² and |Delta_I| under S_I, not invariance of mu. The original whole periodic marginal, including all hidden interactions and the closing arc, is retained. Thus the existing marked consumer has a strict local forward attenuation budget in terms of original Wilson plaquette energies. For any other I containing the same feature dependencies, the same B_F can be bounded by that other local action cost. There is no independent multiplicative gain from multiple different choices of I unless proved on their actual common law.

On the admitted original UV all-set calendar let E_mu exp(theta sum_(p in A) X_p)<=exp(J0 |A|), with J0 absorbing the source's 1/24 convention and theta>0. By HS1 take t0=theta/160, N_I=|A_out union A_mid|. Then E_mu exp(t0 |Delta_I|)<=exp(J0 N_I). For ell>0 and |h|<=M_h, the probability weighted by v²/ell has exponential moment at most M_h² exp(J0 N_I)/ell. The elementary inequality sech²(d/2)>=exp(-|d|) and Jensen for x^(-1/t0) on x=exp(t0 |Delta_I|) give

    ell-B_F >= ell [ell/(M_h² exp(J0 N_I))]^(1/t0).       (HS3)

Zero ell implies zero velocity. All quantities refer to the same original fixed-cutoff periodic law. A sharper conditional or direct weighted estimate is HS2 without the cap replacement. This proves a quantitative loss for the retained consumer at finite cutoff, and an explicit volume-uniform bound for fixed microscopic dependency I on the inherited moment calendar. It does not assume the entire physical field factorizes or suppress the moving suffix: that posterior is integrated in the actual pushforward. This is not a bound on the signed EG11 cross term separately.

## HS4. Backward comparison: exact remaining scale mismatch

LA1 implies b²||V||²>= (1-epsilon/12)D on a slow witness E/D<=epsilon. MQ2 and HS2–3 imply the necessary condition

    (1-epsilon/12)D/b² <= B_F <= ell (1-r_I),
    r_I=[ell/(M_h² exp(J0 N_I))]^(160/theta).

If the actual weighted local loss can be sharpened to give b²(ell-loss)<= (1-c_G)D with common c_G>0 on sufficiently soft witnesses, the witness is excluded. But no estimate of ell relative to D/b² is supplied by HS3; ell is an unpadded raw velocity variance, while D/b² is a late reflected conditional square. For a macroscopic calibrated smear the dependency inventory can grow with the mesh and the explicit r_I can vanish rapidly. One must not simply count more local switches or multiply their losses, nor use local cap estimates as physical attenuation. For extensive marks, termwise local swaps do not in general induce reversal of the complete mark; coherent signed synthesis or actual relative physical comparison must be paid. The earlier P.29 absolute-cut obstruction and TG97 signed interaction negative controls remain applicable. No all-group continuum promotion from the fixed-support estimate; G1 and A/C/H/V crosswalk unchanged. The next quantitative attack should use the shared four/six-loop mark contribution and actual moving-suffix covariance on the retained interface, estimate its *relative* physical loss with the coherent signed synthesis retained, or directly solve original P.408. No separate required hyperfabric theorem or alternative gap condition. B2/L5 OPEN, both Clay flags false.

## Verification

Executed locally in the available container: OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 timeout 90s python /mnt/data/check_ym_hyperfabric_local_swap.py: 11,837 exact rational/group assertions PASS. A blank-line difference in publication was reconciled and the exact remote-source blob d3b80bc91f492c12b2120c2226c927ab87c177f8 was executed again with the same count. The checker uses 24 seeded finite Q8 histories on an eight-time-row two-square strip with arbitrary noncommuting temporal frames; 3 mark inventories and 128 central orientations each; exact middle/inside action cancellation, local cost bound, marked pushforward equivalence, positive quotient residual, and 1600 rational sech-bound checks. Tests of group/finite conditional algebra only, not Haar integration on continuous G, the inherited UV moment proof or the uniform physical margin. No Agda/Lean executable found on local PATH. No CI, subagents or master mutation. TG141 60-row historical ledger unchanged.
