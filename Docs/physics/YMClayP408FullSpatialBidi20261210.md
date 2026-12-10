# P.408 — temporal anchor, full spatial interaction, and periodic signed response (bidi)

10 December 2026. Johl Brown/DASHI, ChatGPT-assisted. Entry specialist PR #1589 d56445df. Reuses P.408 spatial.band SB1–4, joint.filter, long.range.backsolve, RC1–3 and original Wilson/Balaban source. Peter–Weyl, compact convolution, trace ideal estimates, normalized Gibbs differentiation and centre symmetry are standard prior mathematics. No new physical actor or compulsory terminal. L5 OPEN.

## BA1. Backwards: periodic thermal anchor paid at bounded-mark scope

At s=0 the literal gauge-invariant temporal transfer is the restriction of the tensor product C of normalized one-link convolutions, with Perron vector 1 and eigenvalue 1. Write c_* for the largest nontrivial one-link coefficient. SB1 gives c_*<=1-c_G/beta for beta sufficiently large. Let B_beta=||k_beta||_2^2-1, where k_beta is the normalized temporal density. Compact Laplace bounds already used in SB1 give B_beta<=C_G beta^(dim G/2) (||k||_2^2<=||k||_infty). For any integer m>=2, Peter–Weyl gives sum_(pi != triv) dim(pi)^2 c_pi^m <= B_beta c_*^(m-2). With N_l spatial links the trace of the nonvacuum gauge-invariant subspace at s=0 is therefore bounded by
    R_m=Tr_perp C^m <= (1+B_beta c_*^(m-2))^N_l-1.
The gauge projection commutes with the tensor product and contains the same constant vacuum. This bound includes all representations, not just the first band. At fixed physical box N_l=O(a^-3), beta=O(log(1/a)), and m>=c_p/a for c_p>0, R_m=O(N_l beta^(dim G/2) exp(-c_G(m-2)/beta)); it tends to zero faster than any power of a. No spatial-action perturbation has been taken.

For a fixed bounded slice mark F, literal original positive periodic pairing C_F(r)=Tr(F* C^r F C^(M-r))/Tr C^M. The term i=j=0 in its positive spectral sum is constant in r; it cancels in the literal zero-sum second/fourth filter. The rest is at most ||F||^2(R_r+R_(M-r))/Tr C^M, splitting by i>0 or j>0 and using C^m<=I. Thus at every one of the five admitted noncontact placements with both blank arcs >=c_p/a, the original periodic signed filter at s=0 tends to zero faster than any power of a if ||F|| grows at most polynomially in 1/a. The same trace estimate applies to padded H/H* at s=0 if their actual operator norms satisfy the same polynomial condition and both blank arcs are retained; not an assertion of that norm bound for arbitrary calibrated dense words. This controls thermal high-high pairs at the ANCHOR only without a stationary limit exchange. It does not bound thermal pairs at s=beta.

## BA2. Forward: complete spatial restoration on original raw Wilson carrier

Keep the original time coupling beta and let s range from 0 to beta multiplying every spatial plaquette at every time. A_per=sum_(spatial P, all time) Re Tr rho(U_P)/dim rho. For any literal raw path filter Q fixed along s, normalized Gibbs differentiation gives
    E_beta Q = E_0 Q + int_0^beta Cov_s(Q,A_per) ds.
All classical compact, generated and untouched factors are present at the isotropic endpoint; no decimation is needed. If using s-dependent conditional estimators or padded kernels instead of fixed raw insertions, retain the explicit derivative term or use the raw insertion identity. For BA1 marks the mesh-first target is now exactly limsup_a [int_0^beta Cov_s(Q,A_per) ds]_+ <= exp(-eta_G p+o_H(p)). This is an alternative signed full-action evaluation, not an additional criterion or a claimed sign. No need to subtract an independent gapless Maxwell reference. SB2's stronger hard finite-cutoff gap path remains optional.

## BA3. Exact zero first response at the temporal-only SU2 endpoint

On even spatial periodic sides, multiply spatial links in direction i by epsilon_i(x)=(-1)^(sum_(j<i) x_j), using i,j=0,1,2 and leave temporal links unchanged. Every spatial plaquette trace changes sign, every mixed temporal-spatial plaquette is unchanged. Haar invariance maps mu_s to mu_-s. For the beta-rescaled spatial slice deficit f, this sends f to 2 beta-f. The signed D/E filter is invariant, since its bilinear translation average kills additive constants. Consequently E_s Q=E_-s Q, Cov_0(Q,A_per)=0 and the first nonzero possible Taylor response is second order: d_s^2 E_s Q|_0=Cov_0(Q,A_per^2). This is exact on the full periodic raw SU2 law for this mark, not a monotonicity or all-group statement. It does not imply the sign at finite strength.

## BA4. Actual original anisotropic Wilson computation

Original periodic 4^3 x 16 SU2, beta_t=2.3, s=0,0.575,1.15,1.725,2.3; beta_t-scaled spatial plaquette deficit mark, r=4, increment k=2, q=.8, translation averaged. At each setting two independently initialized short chains, 16 burn and 32 observed sweeps per chain (320 measurements total). Directional checkerboard exact one-link heat-bath rejection in quaternion coordinates, not importance reweighting. 40 one-link full-action change checks PASS. Separate random configuration centre transform: 6144 exact numerical plaquette sign checks, four observation comparisons PASS. 12 numerical truncated SU2 one-link trace inequalities checked (not a proof of the analytic bound).

| s | Q sample mean | eight-block scatter SE | pooled sample Cov(Q,A_per) |
|---:|---:|---:|---:|
|0| .00403835 | .00193586 | .01016446 |
|.575| -.00152252 | .00219688 | -.09368314 |
|1.15| -.00137711 | .00130315 | -.07343424 |
|1.725| -.00055235 | .00110497 | .02173762 |
|2.3| .00038346 | .00097123 | -.01820434 |

At s=0 exact covariance is zero by BA3; sample D or E violates exact positivity at several settings. The covariance estimates and quadrature are unresolved; no reliable integration, sign or physical rate can be inferred. Only a diagnostic of the FULL interaction, not calibrated dense words, certified sampling, continuum, or an accepted proof. No CI/kernel/native workstation/independent acceptance. Both Clay flags false.

The exact remaining payment is the common physical positive-part bound on the integrated complete spatial score (or direct original P.408 signed filter). BA1 pays periodic anchor including its thermal trace at stated scope, BA3 fixes the first endpoint derivative for the specific mark. Neither pays isotropic nonperturbative neutral propagation. A0/C1, G1, B1/B3 and V1 retain their existing scopes.
