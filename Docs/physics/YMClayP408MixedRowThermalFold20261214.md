# TG155 — same-period thermal fold of the complete mixed virial row

14 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry #1589 afd478b297573a452a270024943c60d44994ef43, 788 commits, mergeable at inspection. Reuse [TG154 RO1–8](YMClayP408PerronRowOccupation20261214.md), [TG153 PR1–5](YMClayP408MixedPerronResponse20261214.md), [TG152 MV1–4](YMClayP408MidpointVirial20261214.md), [TG145 LA1](YMClayP408LocalAcceleration20261214.md), [TG120 TI3](YMClayP408ThermalLinkInnovation20261214.md), [TG83 TF1–2 and TG143 related original late-band machinery](YMClayP408RetainedBridgeAmplification20261210.md), [P.63 physical separator](YMClayTerminalPhysicalSeparatorResidual20261208.md), [original all-group UV moment owner](YMClayTerminalAllGroupUniformMarkedUV20261204.md) and original hyperfabric #1291. TG83 already owns the general dyadic fold; the new source-specific use is to order absolute energies BEFORE folding the entire signed local mixed virial row from RO3, at zero internal blank gap allowed by its actual UV local moments. This avoids the shifted occupation and pointwise Fisher cost for the combined row, and gives a common high-band budget for the complete LA1 acceleration/velocity using actual slice moments. Classical Schatten Hölder, Cauchy–Schwarz, spectral Jensen and ordinary path-measure Hölder retain prior attribution. Wilson DOI 10.1103/PhysRevD.10.2445, Lüscher DOI 10.1007/BF01614090. Preserve distinct JMD, donor, meta-introspector and reviewer attribution. No new generic hyperfabric or compulsory mass-gap criterion.

## RF1. Retain the entire original mixed row

Keep the original normalized positive injective physical transfer K, L=l+r+2, l,r>=1, N=2L and Z=Tr K^N. The entire negative mixed term in MV1 is, by RO3, the padded HS operator

    M_h = K^(l+1) A K^r / sqrt(Z),   A=K_(G_h)=-D_h K.

Its adjoint orientation is K_G*. The actual row G_h includes both the magnetic half derivative and temporal gauge frames (RO1). Do not split the two Perron terms when estimating M_h. RO4 gives bounded fixed-order original periodic Lp moments for each admitted fixed normalized local loop. For a signed sum h=sum alpha_j h_j, the row G_h is the complete signed sum. Its actual original-law Lp moment, not the sum of separate local squared estimates, is the cost below. No uniform continuum calibrated extensive Lp bound is assumed.

For E_i=-log(lambda_i)/a, define Q=1_[E0,infty)(H_a), and w=Tr(Q K^N)/Z, with the ACTUAL single-copy full-period occupation. Restrict any HS entry set J to min(E_i,E_j)>=E0 (both in Q); it may additionally impose the near-static band |E_i-E_j|<=nu or other retained spectral conditions. In the orientation E_i<=E_j, use

    lambda_i^(2(l+1)) lambda_j^(2r) <= lambda_i^(N-2).

For the reverse orientation use the corresponding row of A*. Break equal-energy ties consistently. Summing the complete relevant row, only as an upper bound, gives

    ||1_J M_h||_HS²
      <= C_Q(A)+C_Q(A*),
    C_Q(A)=Tr(Q K^(N-2) A A*)/Z.                         (RF1)

Here 1_J denotes entrywise orthogonal HS projection, not a projection on raw links. The two missing powers are the two literal row widths. Unlike a direct RO7 replacement, RF1 does not estimate the excitation term alone. Both terms of the Perron split remain in A.

## RF2. Exact original-period fold at zero internal gap

For n=2^k>=2 fixed and N>=2n set B=A A*, v=N/n-2>=0, M=K^(v/2) B K^(v/2). The auxiliary fractional spectral power is not an invented fractional Wilson time placement. Then the existing TG83 proof specializes to

    C_Q(A)^n <= w^(n-1) Tr(M^n)/Z,
    Tr(M^n) <= Tr(B^n K^(N-2n)).                         (RF2)

For the first line apply Schatten Hölder to Q K^(N(1-1/n)) and M; trace cyclicity and Q commuting with K reproduce exactly C_Q. For the second write Tr(M^n)=Tr((B K^v)^n). At even multiplicity k apply |Tr X^k|<=Tr((X*X)^(k/2)) to X=B K^v. By cyclicity the latter is Tr((B² K^(2v))^(k/2)). Repeat to multiplicity one. Positive B, K and the admitted trace powers ensure nonnegative left traces; spectral truncation gives the same result on the compact finite-volume physical carrier. At v=0 the fold is equality; A is a smooth bounded marked integral at finite cutoff and the relevant products are trace admissible. No positivity of A, G_h, or individual signed row contributions is presumed. The last integer power N-2n belongs to the ORIGINAL period.

The last trace in RF2 is the original Wilson 2n-row marked path integral with G_h and its reflected adjoint row alternating, with zero additional blank gap between them. Although adjacent row marks share slice variables, ordinary scalar Hölder on the original joint path law gives

    0<= Tr(B^n K^(N-2n))/Z <= E_mu |G_h|^(2n).

Each marginal moment equals the corresponding original periodic row moment by time translation/reflection of the actual lifted law; for a non-reflection-symmetric calendar use the maximum of the actual oriented moments instead. No independent row assumption. No separated continuum composite-field moment is invoked at coincident or adjacent lattice rows: the actual finite-cutoff normalized local UV moments of RO4 supply this bound for fixed loops. The gauge-integrated marked physical trace retains all temporal frame variables in each row and matches the original Gibbs path integral by composition. This is why zero blank gap can be used HERE, not automatically for renormalized physical continuum fields.

Consequently

    C_Q(A) <= w^(1-1/n) ||G_h||_(2n,mu)^2,

and by RF1

    ||1_J M_h||_HS² <= 2 w^(1-1/n) ||G_h||_(2n,mu)^2.   (RF3)

This replaces, for the combined mixed row only, the shifted thermal tail of a separate PR4 estimate by ordinary original occupation and an actual moment. No exp(4aE) weight, shorter-period normalization, supremum Fisher constant, or multiplicity factor appears in RF3. For a general complete signed marked insertion of integer width f on the same law, the same argument with N-2f instead of N-2, v=N/n-2f>=0, and its actual original oriented block moment works; no automatic moment bound for such a wider block. A literal hyperfabric conditional representative may be used only when it preserves the original marked insertion at the stated outer pads and has the appropriate enlarged actual width/moment admission. This is not a new assumption of product structure after blocking.

## RF3. Use the same high-energy cut on the complete physical contrasts

For real h as a multiplication operator H, the complete LA1 acceleration and velocity entries in the same padding are respectively

    A2_ij=lambda_i^l lambda_j^r (lambda_i-lambda_j)^2 h_ij/sqrt(Z),
    V2_ij=lambda_i^l lambda_j^r (lambda_j²-lambda_i²) h_ij/(2 sqrt(Z))

(the harmless orientation sign of V is retained in any mixed Gram). On J additionally require |E_i-E_j|<=nu and put v0=exp(-a nu). Ordering as above gives the complete squared bounds before h_ij:

    lambda_i^(2l)lambda_j^(2r)(lambda_i-lambda_j)^4
        <= lambda_i^N (1-v0)^4,
    lambda_i^(2l)lambda_j^(2r)(lambda_i²-lambda_j²)^2/4
        <= lambda_i^N (1-v0²)^2/4.

For the reversed orientation use Hermiticity. The sum of squared mark entries in a row is <i,H² i>. The spectral scalar Jensen inequality for the probability measure of the multiplication H in the normalized vector i gives <i,H² i>^n<=<i,|H|^(2n) i>. Hölder on the original normalized occupation yields

    Tr(Q K^N H²)/Z <= w^(1-1/n) (Tr(K^N |H|^(2n))/Z)^(1/n)
                   = w^(1-1/n) ||h||_(2n,mu)^2.

Thus the complete original signed sources satisfy

    ||1_J A2||² <= 2(1-v0)^4 w^(1-1/n) ||h||_(2n,mu)^2,
    ||1_J V2||² <= (1-v0²)^2/2 w^(1-1/n) ||h||_(2n,mu)^2.  (RF4)

The advantage over RO8's global cap is the actual moment and original occupation on the same near-static high-high set; no assumption that the mark commutes with K. This is the local-width counterpart of the existing TG83 relative-band machinery, not a distinct terminal. The acceleration and velocity are the COMPLETE physical operators, so equal-energy cancellation holds before any bound. A2= M_h + F_h with F_h the complete remainder of MV1 (same padded normalization and actual sign convention); triangle with RF3–4 gives ||1_J F_h||<=||1_J A2||+||1_J M_h||, preserving the need for cancellation. No upper estimate of either individual Perron term in M_h follows from RF3. RO6–7 remain correct and may be used for the isolated excitation term on admitted low absolute bands.

## RF4. Backward consequence and scale limitation

On an original slow witness with E/D<=epsilon, LA1 pays b²||V2||² >=(1-epsilon/12)D. If the high-high near-static set carries b²||1_J V2||²>=xi D for some xi>0, RF4 forces, for nu>0 and a nonzero moment,

    w >= [2 xi D/(b² (1-exp(-2a nu))² ||h||_(2n,mu)^2)]^(n/(n-1)).   (RF5)

This necessary occupation bound is on the actual active original copy, not on the two-sided excited density or a fictitious shorter period. If instead the ordinary occupation contribution is o(D) after the displayed physical scaling, this particular high-high near-static part of the slow velocity cannot survive; the remaining near-static band has min energy < E0 and max energy < E0+nu. The complementary relative-energy band is governed by the existing TG143/LA1 signed contrast. On the bounded absolute band use the original RO6 with its true low-energy factors and the complete retained force/correction response. No claim that ordinary high energy occupation is uniformly small on the actual mesh/period/late calendar. To remove the mixed row itself at the required acceleration scale by RF3 would still require b^4 w^(1-1/n)||G_h||_(2n,mu)^2=o(D); this is more demanding and not inferred from RF4. The physically calibrated growing-smear moments and the retained low-absolute-band relative signed response remain unpaid. No uniform mass-gap margin derived.

The weighted tail cannot simply be replaced by w in RO7: finite spectral diagnostic take vacuum eigenvalue 1 and m^(N-4) states of eigenvalue 1/m, N>=8. Ordinary high occupation is m^-4/(1+m^-4), but the four-power-shifted occupation is 1/(1+m^-4), tending to one. This is a multiplicity countercontrol only, not a Wilson spectrum or a counterexample to RO7. RF3 avoids this inference by folding the actual *combined* row. Keep prior high-high multiplicity and near-degenerate slow controls, and TG141's 60-row A0.1, A0.2/C1, conditional B1/B3, G1, H04–06, V01–04 crosswalk. Direct original P.408 remains sufficient. Both Clay flags false.

## Verification

Actual local container execution OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 timeout 90s python /mnt/data/check_ym_mixed_row_thermal_fold.py: 57,945 exact rational assertions PASS. Final executed Git blob e547b9f9741f99618a94b92b669f4685fc982907 matches the remote checker. Sixteen strictly positive symmetric four-state transfers with signed nonsymmetric marked row kernels, dyadic folds n=2,4,8 on admitted integral test calendars, both orientations, arbitrary spectral projection and near-ratio subsets, equal/unequal pads and original raw 2n-mark moments; twelve additional slice-mark fixtures for the actual complete acceleration/velocity factors and thermal moment inequality; 54 shifted-occupation countercontrols. No continuous Wilson integration, independent proof of inherited moment admission, uniform thermal occupation estimate, kernel replay, CI or master mutation. Finite exact tests verify the algebra and not the physical margin.
