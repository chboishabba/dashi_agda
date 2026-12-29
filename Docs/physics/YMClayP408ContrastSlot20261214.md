# TG169 — contrast-slot transport and near-source relative payment

14 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry [#1589](https://github.com/chboishabba/dashi_agda/pull/1589) df8f2db2a2de7ff92d8c63103de381a61bb8b500. Continue [TG168 CC3–6](YMClayP408CollectiveContact20261214.md), [TG165 MC1–7](YMClayP408ModularScore20261214.md), [TG167 PI2](YMClayP408PolarIncrement20261214.md), [TG127](YMClayP408ShiftedScore20261214.md), [TG143 TB3](YMClayP408TerminalBandCut20261214.md), and original BC5. Original Wilson DOI 10.1103/PhysRevD.10.2445; Lüscher DOI 10.1007/BF01614090. The commutator product rule, Gaussian Fourier transform, trace cyclicity and Cauchy–Schwarz are classical. The aligned contrast-slot response, crossing allocation, relative bound and diagonal occupation countercontrol are DASHI deductions. Preserve JMD, donor, reviewer and meta-introspector provenance under [source policy](../SourceAttributionPolicy.md).

**Result.** For fixed-temporal spatial restoration and a literal bounded Hermitian slice multiplication mark, commute the source through the microscopic contrast BEFORE splitting its relative-energy support. The combined signed response then has an exact near-source allocation bounded relative to the actual D without a raw mark norm or inverse D. The extensive source norm and physical-clock factors remain. A diagonal two-sector control rules out automatic cancellation of the remaining occupation covariance. This is a partial payment of the existing route, not a gap proof or a new compulsory producer.

![Original contrast, source crossing, and surviving occupation response](figures/YMContrastSlot.svg)

## CS1. Differentiate the already-contrasted mark

At fixed original finite spatial lattice let K=K_s=exp(-sT/2) C exp(-sT/2), with the original positive compact injective transfer, fixed temporal convolution C and spatial multiplication T (full B for spatial restoration). A fixed bounded Hermitian slice multiplication H commutes with T. More generally a fixed weighted spatial perturbation can be applied to an admitted base magnetic multiplication. Retain the original literal even b, positive u,v, n=u+v+2b=N/2, Z=Tr K^N. Write C1=[H,K]. Then exactly

    K'=-{T,K}/2,
    C1'=-{T,C1}/2,                                              (CS1)

where {A,B}=AB+BA. The second equality uses [H,T]=0, not commutation of T and K. This step is for spatial restoration, not isotropic differentiation including the electric generator, nor a moving or finite-width mark. The original block contrast is

    Cb=[H,K^b]=sum_(l=0)^(b-1) K^l C1 K^(b-1-l).

For p=u,u+b/2,u+b define

    U_(p,l)=K^(p+l) C1 K^(n-p-l-1)/sqrt(Z),
    U_p=sum_l U_(p,l),
    X=U_(u+b/2), Y=U_u-U_(u+b), M0=(U_u+U_(u+b))/2.

These are precisely BC5 X,Y, with D=||X||_HS², E=||Y||_HS², r=E/D for D>0. On each energy pair, all U_(p,l) are nonnegative scalar multiples of the same C1_ij. In particular any partition of the sum into two partial sums S,R gives ||S||²+||R||²<=||U_p||². The Y_l=U_(u,l)-U_(u+b,l) also align entrywise with Y, and the mean terms M_l=(U_(u,l)+U_(u+b,l))/2 align with M0. Exact entry multipliers of X are s_b=2 sinh(b omega/2) for Y and cosh(b omega/2) for M0, omega=L_i-L_j. Hence ||M0||²=D+E/4.

## CS2. Split the source AFTER the commuting-mark cancellation

For any bounded Hermitian source A define a linear response allocation D_A by substituting A for T in BOTH equations CS1 and differentiating the finite products, holding the common factor 1/sqrt(Z) fixed. This is a linear map of A, not in general the physical derivative with score A. Indeed the actual derivative of C1 for arbitrary A would contain the additional -{[H,A],K}/2. If T=A+F, the two additional commutators sum to zero by the original [H,T]=0. Therefore D_T=D_A+D_F gives the full original spatial derivative, with no independent bare-mark payment for these cancelling terms. The omission is NOT justified for the separately differentiated filtered source. The normalized ratio derivative is exactly

    r' = R(T) = R(A)+R(F),
    R(A)=2 Re(<Y,D_A Y>-r<X,D_A X>)/D.                        (CS2)

The omitted common partition derivative cancels in this ratio; it is included if one wants D' or E' separately. A scalar multiple of I produces D_I U_p=-n U_p, so R(I)=0.

This is a joint allocation of TG168's original spatial bulk/contact derivative, not a claim that R(A) equals its separate S_nu bulk insertion. In particular choosing A=chi_nu(ad L)T uses the same Gaussian scale as TG168 but redistributes the mark commutator correction before splitting. The complete derivative is unchanged. Do not add a new requirement to separately control both allocations.

## CS3. Exact insertion slots and common crossing

Let w_j=1 for 1<=j<=n-1, w_0=w_n=1/2. On a finite spectral span define B_j(A)=K^j A K^(-j) (only use its bounded extension when justified). For each j, let S_(j,p)=sum_(p+l>=j) U_(p,l) and R_(j,p)=U_p-S_(j,p). The Leibniz derivative of each word has n transfer factors counting C1 as one; half insertions at either side of each factor combine into full interior insertions. By CS1 the same rule holds across C1, exactly. Thus

    D_A U_p=-sum_(j=0)^n w_j
       [B_j(A) S_(j,p)+R_(j,p) B_(n-j)(A)*].                  (CS3)

For general A the products on the right mean the original un-conjugated insertions, not a standalone inverse power of the compact transfer. The equation is first a finite product identity, valid directly on the bounded K,H,T at fixed original cutoff with original pads and trace class powers. In particular no assumption that separately compressed H and T commute is made: CS1 is applied BEFORE the linear allocation and spectral expansions.

For Y use the same slot j in its two placements. Divide l into those with j<=u+l (both left), j>u+b+l (both right), and u+l<j<=u+b+l (crossing). Define Y^L_j as the sum of Y_l in the both-left group plus half the crossing Y_l, and Y^R_j likewise for both-right plus half the crossing. Let M^c_j=sum of M_l in the crossing group. Then exactly

    D_A Y=-sum_j w_j [
      B_j Y^L_j + Y^R_j B_(n-j)* +
      M^c_j B_(n-j)* - B_j M^c_j ].                           (CS4)

The signs of the last two terms matter. They are obtained by writing U_(u,l) B_right - B_left U_(u+b,l) as the sum of its half-difference terms and its mean commutator-like term. In particular Y^L_j+Y^R_j=Y, ||Y^L_j||²+||Y^R_j||²<=E, and ||M^c_j||²<=D+E/4. Crossing is possible only for j=u+1,...,u+2b-1: exactly 2b-1 slots, all interior. Outside that region each insertion acts directly on a partial or complete second contrast, rather than on a raw mark. This is a joint response of both original arcs, not a per-contact norm summation.

## CS4. Near-source relative estimate with no inverse D

Take chi_nu(w)=exp(-w²/nu²) for nu>0, A=chi_nu(ad L)T, F=T-A, with L=-log K. The weighted conjugation B_j(A) has spectral multiplier exp(-j w) chi_nu(w). Completing the square gives

    exp(-j w-w²/nu²)=exp(j²nu²/4) exp(-(w+j nu²/2)²/nu²).

The latter shifted Gaussian has a Fourier representation by a probability Gaussian measure times a phase of modulus one. The conjugations exp(it L) are unitary, so B_j(A) extends boundedly, with norm at most exp(j²nu²/4)||T||. The entry identity K^j A=B_j(A) K^j then holds by boundedness on the dense energy span, as does the adjoint identity; no bounded K inverse is required. Thus CS3–4 are genuine padded Hilbert–Schmidt equations at fixed original cutoff. Since R(I)=0, use

    M_nu=exp(n²nu²/4) inf_(c real)||T-c I||.

For the centered source, aligned partial sums and Cauchy imply

    ||D_A X|| <= sqrt(2) n M_nu sqrt(D),
    ||D_A Y|| <= sqrt(2) n M_nu sqrt(E)
                 +2(2b-1) M_nu sqrt(D+E/4),                  (CS5)

where the displayed individual derivative bounds are for the same centered choice of A. The first estimate uses ||S||+||R||<=sqrt(2)||X|| and sum w_j=n; the second applies the same argument to Y^L,Y^R and counts only the crossing slots for the mean. Optimizing the scalar shift in the ratio yields

    |R(A)| <= M_nu [4 sqrt(2) n r
                       +4(2b-1) sqrt(r(1+r/4))].             (CS6)

This is already relative to the actual calibrated D and holds for arbitrarily small nonzero D. No raw mark norm, shifted-period occupation, or absolute contact divided by sqrt(D) appears. It also distinguishes the long-period O(n r) common term from the O(b sqrt(r(1+r/4))) crossing term. This bound is for the joint near-source allocation, not the isolated TG168 near bulk. At nu=1/n the Gaussian amplification is bounded by exp(1/4), with no inverse-nu-squared term here. The complementary allocation R(F) is unchanged and is not bounded by CS6: moving its insertions across arbitrary positive powers can have exponentially growing energy multipliers. TG168's polar skew estimates remain available for that source, but they must still pay its relative signed pairing, including the reassigned mark terms. The extensive centered source norm in CS6 may grow like the face inventory, and n,b diverge on the actual physical clock; fixed-n decay in r is not a uniform mesh/period bound. In particular do not interchange mesh-first and late-period limits.

## CS5. Exact remaining diagonal occupation response

For the part A_0 of a source commuting with K, diagonalize A_0 within each degenerate energy eigenspace, with real entries a_i. The geometric weights of U_(p,l), after dividing by the nonzero U_p, give the same weighted mean ell_ij in [0,b-1] for all three placements (the weights are proportional to lambda_i^l lambda_j^(b-1-l)). Set

    F_ij=(u+b/2+ell_ij+1/2) a_i
          +(n-u-b/2-ell_ij-1/2) a_j.

Summing the insertion slots gives

    (D_A0 X)_ij=-F_ij X_ij,
    (D_A0 Y)_ij=-F_ij Y_ij+b(a_i-a_j)(M0)_ij.

For the original normalized pair law rho_X=|X_ij|²/D and f=4 sinh²(b omega/2),

    R(A_0)=-2 Cov_(rho_X)(f,F)
           +2b E_(rho_X)[(a_i-a_j) sinh(b omega)].             (CS7)

This is the exact occupation and contrast-drift split in the commuting-mark ALLOCATION. It need not equal the independently differentiated eigenvalue response if [H,A_0]!=0; CS2 accounts for the corresponding complementary source. At ties X vanishes, so ell may be assigned any value there. The bounded diagonal score and original trace pads make the displayed pairings finite. The occupation covariance does not vanish just because a_i=a_j on each marked pair: distinct marked sectors can have different common scores and different f. Neither term has an unconditional sign.

A concrete control uses two two-state blocks. In the energy basis K0=diag(1,exp(-delta),1,exp(-2delta)), H is the direct sum of two Pauli X matrices, and T=diag(0,0,1,1). These commute in the required [H,T]=0 sense, and T also commutes with K0. Take even b, delta=b^(-2), u=v=b, n=4b. Then b² times the two contrasts f tend to 1,4, and their normalized D weights tend to 1/5,4/5. There is no drift term; F=n a_i. Hence

    b² r -> 17/5,
    b R(T) -> -96/25,
    R(T)/(b r) -> -96/85.                                     (CS8)

Replacing T by I-T reverses the response exactly. To obtain strictly positive-entry transfers, transform each block by the two-state Hadamard basis (H and T become diagonal multiplication matrices), and add b^(-10) times the all-ones 4x4 matrix to K0 in this basis. The resulting K is positive definite and strictly positive entrywise. A common positive scalar normalization can be used if a contraction is required. The smooth near-source allocation at nu=1/(4b) has the same limits: K-K0=O(b^-10), the logarithm is uniformly Lipschitz here by its convergent power series near I, and [L,T]=O(b^-10). Gaussian conjugation averaging gives ||chi_nu(ad L)T-T||=O(b^-9) using the first absolute Gaussian moment. Integer product differences and their single insertions are bounded by O(b³ b^-10) (a deliberately loose cap), with K powers through O(b) uniformly bounded. This is negligible against X=O(b^-1), Y=O(b^-2), their nonzero leading norms and the derivatives in CS8. Thus even a positive transfer with an almost exactly diagonal near-source allocation may have a diverging relative logarithmic loss and either sign. This is a finite model control, not the defining Wilson convolution, a continuum counterexample, or evidence for gaplessness in Yang–Mills.

## CS6. Remaining exact dynamic cut

Forward: original commuting spatial score and slice mark give CS1, all microscopic contrasts align, and CS4 confines raw-mean crossings to 2b-1 slots. The near-source joint response now has an actual D-relative bound CS6 and the diagonal occupation identity CS7. Requirements: pay the actual original Wilson signed occupation and crossing response on the physical clock (not merely a centered score supremum), and the complementary source pairing from CS2/TG168, with literal calibrated fixed-smear admission. Do not relabel the near-source estimate as a proof of the isolated bulk cancellation; it is an exact redistribution of that joint response on the stated slice scope. Backward: TG143 TB3 common compact physical band share, E>=delta_G D, or direct P.408 remains open. No sign from commutation, no uniform restoration estimate from CS6, no general path-mark extension or isotropic electric derivative inferred. Preserve TG141 OG5, all 60 historical rows, same-H conditional B1/B3, A0.1/A0.2/C1/G1/H04–06/V01–04. Both Clay flags false.

## Verification

[Python/SymPy checker](../../scripts/check_ym_contrast_slot.py) executed locally with OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 timeout 90s: 9,936 exact rational assertions and 6,295 numerical diagnostics PASS. Executed blob 82246258bf91ce3d044f9c5fa07518ab4460beb7. Exact slot identities, arbitrary split including the otherwise omitted commutator, both crossing orders, partial alignment, scalar invariance and diagonal occupation/drift entry identities; numerical Gaussian conjugation and relative bounds at unequal pads, 12 finite random eigenbases, two scales, three smoothing fractions and the positive two-sector control through b=128. These are finite tests, not continuous Wilson integration or independent review. [Rendered and inspected diagram](figures/YMContrastSlot.svg), blob 4ab997884a15e43800dd89400d447dcde34cfc4e. Extend existing [Lean](../../Artifacts/ym-terminal-frontier/ScalarScoreTimeBudget.lean) and [Agda](../../DASHI/Physics/YMCollectiveColumnWeld.agda) owners with algebra only. No kernel executables/replay, CI, subagents or master mutation. Parent links: [Paper 3](../papers/live/Paper3YangMillsClayDraft.md), [roadmap](../roadmaps/YMClayTerminalWholeSystemReverseSolve20261208.md#tg169--contrast-slot-relative-response), [remaining ledger](../roadmaps/YMClayTerminalRemainingLemmaLedger20261204.md).
