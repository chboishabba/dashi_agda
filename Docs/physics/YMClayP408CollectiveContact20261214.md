# TG168 — collective ordered contacts and smooth bulk transport

14 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry [#1589](https://github.com/chboishabba/dashi_agda/pull/1589) 41fd6f63fbde50851ff440f29ba70fb528fc8934. Continue [TG167 PI1–6](YMClayP408PolarIncrement20261214.md), [TG166 §§1–7](YMClayP408LocalPolarContact20261214.md), [TG165 MC1–7](YMClayP408ModularScore20261214.md), [TG155 RF2](YMClayP408MixedRowThermalFold20261214.md) and the existing [TG143 TB3](YMClayP408TerminalBandCut20261214.md). No new compulsory route. The physical source is Wilson DOI 10.1103/PhysRevD.10.2445 and Lüscher DOI 10.1007/BF01614090. The standard ingredients are Peter–Weyl and the SU(2) tensor rule as attributed in TG166–167, the TG165 logarithmic divided differences and positive Fourier filters, dyadic trace Hölder as in TG83/TG155, and Schatten complex interpolation (e.g. Joel A. Tropp, [Matrix Analysis, ACM 204 lecture notes, lecture 7](https://tropp.caltech.edu/notes/Tro22-Matrix-Analysis-LN.pdf), 2022). The polar identification, higher local moment application, same-period collective contact bounds and signed smooth bulk transfer below are DASHI deductions. Follow the [source attribution policy](../SourceAttributionPolicy.md); preserve previous JMD, donor, reviewer and meta-introspector provenance.

**Result.** The complete magnetic score supremum in TG166's second ordered product can be removed from a new absolute padded estimate, with a strictly sublinear volume exponent at fixed positive pad fractions. The original slice-mark moments can also replace its raw supremum. The off-resonant portion of the signed bulk tangent can be transferred into the same local skew source exactly; the two orders and both arcs remain. This is not a relative physical margin.

![The original bulk, both contacts and backward requirement](figures/YMCollectiveContact.svg)

## CC1. Identify the original skew source of the magnetic contact

Use the defining SU(2) original finite lattice and actual physical invariant space of TG165–167. Let K=MCM be the original positive compact transfer, C^(1/2)M=U K^(1/2), L=-log K, rho=K^N/Z, W=U rho U*, and Z=Tr K^N. Here M=exp(-sB/2) for fixed-temporal spatial restoration, or the isotropic magnetic half. T denotes the differentiated magnetic multiplication, in the form T=sum c_p O_p with O_p=1-t_p on the original spatial faces. A scalar in T is irrelevant to the skew. For the log-isotropic derivative T=beta B; for the spatial-only derivative T=B or a fixed spatial perturbation. Retain the actual calibrated mark fixed during differentiation, or add its literal derivative if it moves.

For T commuting with M, TG167's local skew conjugation

    A_T=C^(1/2) T C^(-1/2)-C^(-1/2) T C^(1/2)

satisfies, in the energy basis of L,

    Atilde_T=U* A_T U,
    (Atilde_T)_ij=-2 sinh(omega_ij/2) T_ij,
    omega_ij=L_i-L_j.                                            (CC1)

Indeed C^(1/2) T C^(-1/2) U phi_j=C^(1/2) M T phi_j/sqrt(lambda_j), using the actual polar eigenstate and commutation with M. The adjoint pairing gives the reversed multiplier. The domain and local polynomial spin estimates of PI1–3 apply; no naked bounded inverse of C or K is used. All identities are on the finite physical spectral span and use the same polar state.

Let m,e,g be TG165's even filters (g was denoted G there):

    m=( (omega/2)coth(omega/2)-1 )/omega²,   m(0)=1/12,
    g=(omega/2)/sinh(omega/2),              g(0)=1,
    e=(1-g)/omega²,                         e(0)=1/24.

The TG166 magnetic contact generator is therefore exactly

    Q_mag=-(m g)(ad L) Atilde_T.                                  (CC2)

Here m g is positive Fourier with mass 1/12, by the convolution of TG165's positive Fourier measures. This is an equality of the original matrix entries, including degeneracies. It gives, using the same original rho and skew symmetry,

    ||rho^(1/2) Q_mag||_HS <= sqrt(c^T G c)/12,

where G is the complete TG167 skew Gram, not g or the filtered row norm of TG166. In particular G=2(J-Delta) from PI2, and the complete negative subtraction is retained. This relation does not use a new Markov relaxation process or a new Gibbs law.

## CC2. Move the complementary relative-energy bulk to the same contact

Write the full original MC3 logarithmic tangent as dot L=S+[L,Q], S=T-P, with P=U* E_el U for the isotropic derivative and P=0 for the spatial-only derivative. Choose any nu>0 in dimensionless relative energy. Define

    chi_nu(w)=exp(-w²/nu²),
    d_nu(w)=(1-chi_nu(w))/w² = int_0^(1/nu²) exp(-t w²) dt,
    d_nu(0)=1/nu².

Both are positive Fourier filters, of masses 1 and 1/nu². Use the exact identity

    S_nu=chi_nu(ad L) S,
    Q_nu=Q+d_nu(ad L)[L,S],
    dot L=S_nu+[L,Q_nu].                                         (CC3)

No division at resonance: the expression for d_nu is regular. This is a reallocation of the complete existing derivative, with no truncation and no sign assumption on the bulk. In particular the actual off-resonant fraction (1-chi_nu)S is moved to the skew correction. It is not an assertion that the near-resonant or diagonal bulk vanishes.

For magnetic T, CC1 gives [L,T]=-g(ad L) Atilde_T, so the complete reallocated magnetic contact is

    Q_nu,mag=-[(m+d_nu)g](ad L) Atilde_T.                         (CC4)

The combined filter is positive Fourier with mass k_nu=1/12+1/nu². For the original electric derivative, keep TG166's A_el=M^(-1)[E_el,M²]M^(-1), with [L,P]=g(ad L) A_el. Then

    Q_nu,el=[(e-d_nu)g](ad L) A_el,
    ||Q_nu,el|| <= (1/24+1/nu²)||A_el||.                          (CC5)

It is essential that e-d_nu, not e+d_nu, occurs in the identity. The norm bound uses their separate positive masses and is not a claim that their difference is positive. The electric norm retains the local but coupling-growing TG166 bound.

For every actual positive integer arc n, differentiating the transfer power and using MC5 gives

    dot K^n=-int_0^n K^(n-t) S_nu K^t dt + [K^n,Q_nu].            (CC6)

To justify removal of finite spectral compression at the fixed original lattice, S_nu retains the TG165 absolute L form bound by positive modular averaging. The magnetic scalar multiplier (m+d_nu)(w)w is bounded by 1/2+1/nu, since (1-exp(-x²))/|x|<=min(|x|,1/|x|). Thus every magnetic column has bounded squared norm at fixed cutoff by the finite ||T|| and this constant, and the electric contribution is bounded by CC5. K^p is trace class for every positive p as in MC1. The same Hilbert–Schmidt padded products and trace-norm Duhamel endpoint integrability as MC3 justify CC6 and its cyclic trace. In the full periodic marked trace the commutator corrections move exactly to [Q_nu,H] and [Q_nu,H*], while the unmarked partition commutator contributes zero. The partition derivative cancels in dot E-(E/D)dot D. No separate large intermediate bulk/contact cancellation need be estimated for the transferred fraction. The remaining bulk insertion is S_nu, on the same physical law. Nu is not a physical energy unless divided by mesh; choosing it at physical scale can cost nu^(-2) and is not free.

## CC3. Local higher spin moments and collective interpolation

The purpose of this step is to pay the second ordered product without ||T||. For any fixed positive integer n, the individual skew A_p for O_p has

    Tr(W |A_p|^(2n)) <= C_n beta^(-n)                              (CC7)

in the sense of uniform finite spin compressions, on the admitted original isotropic UV calendar. On the entire finite spatial restoration the right side may instead be C_n. Here and below constants can depend on n and the fixed group/representation; no n-uniform claim.

Proof: use the finite spin cutoffs P_R and A_(p,R)=P_R A_p P_R, which are skew-adjoint finite matrices. As in PI3 each application changes the four original link spin labels by ±1, at most 16 shift components of norm at most one before their scalar multipliers. In a chain of length n, every intervening label is at most the initial label plus n. Put x_l=2(j_l+n+2)/beta and Q0=prod_l(1+x_l). By the same Bessel ratio bound as PI3 each squared skew factor is <=(Q0-1)². A fixed shift chain still maps distinct input sectors to orthogonal output sectors; the intermediate cutoffs only restrict admissible paths. Summing at most 16^n chains by Cauchy, we bound ||A_(p,R)^n||_W² by C_n times the W expectation of (Q0-1)^(2n). Since Q0-1 is the sum of 15 square-free nonempty monomials,

    (Q0-1)^(2n) <= 15^(2n-1) sum_(nonempty I) prod_(l in I) x_l^(2n).

PI4 and Holder on the commuting local spin labels give E_W prod_(l in I)(j_l+n+2)^(2n)<=C_n beta^(n|I|); the nonempty monomials therefore each cost <=C_n beta^(-n). At general spatial coupling use PI4's beta^(2k) pointwise moment alternative to get C_n. Since the finite compression is skew, its 2n-power absolute moment is precisely ||A_(p,R)^n||_W². This proves the needed compressed estimate without an assertion of global essential skew-adjointness of the unbounded A_p.

Take dyadic n>=2. For any positive state W and bounded finite rank A, B0=A A*, the existing TG155/TG83 dyadic trace fold (now with W in place of K^v) gives

    ||W^(1/(2n)) A||_(S_2n)^(2n)
       =Tr((B0 W^(1/n))^n) <= Tr(W B0^n).                         (CC8)

One direct proof is |Tr X^(2k)|<=Tr((X*X)^k) for X=B0 W^(1/n), followed by trace cyclicity and repetition with B0² and W^(2/n). Apply to A_(p,R) and CC7, then pass to the unique Schatten extension: the uniformly bounded sequence in reflexive S_2n has weakly convergent subsequences; its matrix entries in the W eigenbasis converge by the polynomial shift domain and smooth polar eigenstates of PI3. Finite spectral spans determine the limit. Weak lower semicontinuity of the Schatten norm supplies

    ||W^(1/(2n)) A_p||_(S_2n) <= C_n/sqrt(beta)

on the original isotropic calendar, and <=C_n throughout finite spatial restoration. The same extension is valid for the corresponding right-weighted operator by skew adjointness. Sum the individual high endpoint bounds by the Schatten triangle inequality. For the collective low endpoint use the exact Gram PI2, not the triangle bound:

    ||W^(1/2) A_T||_HS=sqrt(c^T G c),
    ||W^(1/(2n)) A_T||_(S_2n)<=C_n ||c||_1/sqrt(beta).             (CC9)

No collective fourth moment decorrelation has been assumed. For 2<=r<=2n let theta=(2n/r-1)/(n-1), so 1/r=theta/2+(1-theta)/(2n). Schatten complex interpolation on a finite compression in the W eigenbasis, using the analytic matrix W^(z) A_T and the unitary imaginary powers on its strip boundaries, gives

    ||W^(1/r) A_T||_(S_r)
       <= (sqrt(c^T G c))^theta (C_n ||c||_1/sqrt(beta))^(1-theta). (CC10)

Compression does not enlarge either weighted endpoint norm, and the same weak limit argument gives the displayed extension. In the finite spatial restoration replace sqrt(beta) in the second endpoint by one. If G vanishes then the original faithful weighted skew is zero, so the usual endpoint conventions cause no ambiguity.

Positive Fourier averaging by (m+d_nu)g consists of unitary conjugations by exp(itL), which commute with rho. Thus the same one-sided weighted Schatten estimate, times its actual mass k_nu, holds for rho^(1/r) Q_nu,mag by CC4. The adjoint gives its right-weighted counterpart. Set

    B_nu(r)=k_nu (sqrt(c^T G c))^theta
                      (C_n ||c||_1/sqrt(beta))^(1-theta)
                +(1/24+1/nu²)||A_el||.                           (CC11)

Omit the electric term in spatial-only restoration. This bounds the full left and right weighted Q_nu in S_r on the actual same-period state, without any absolute-energy moments or shifted-period occupation. It consumes the exact G, not an independently estimated positive local commutator. Using PI6 only at the final upper estimate yields at isotropy B_nu,mag(r)<=C_(n,nu)||c||_2^theta ||c||_1^(1-theta)/sqrt(beta).

## CC4. Both ordered products on the same original padded contact

Keep TG166's literal Hermitian bounded slice mark H, with no microscopic insertion width, positive integer u,v, even b and N=2(u+v+2b). For a,d>0 with a+d=N/2 put r_a=N/a, r_d=N/d. Choose one dyadic n such that both exponents are <=2n. The ordinary Schatten Holder reciprocal identity is 1/r_a+1/r_d=1/2. Hence, separately for the two ordered products but using the same Q bound and normalization,

    ||K^a Q_nu H K^d/sqrt(Z)||_HS
        <= B_nu(r_a) ||H rho^(1/r_d)||_(S_r_d),
    ||K^a H Q_nu K^d/sqrt(Z)||_HS
        <= ||rho^(1/r_a) H||_(S_r_a) B_nu(r_d).                  (CC12)

Indeed the two fractional normalization factors multiply to Z^(-1/2), not a new partition. For the actual unbounded Q these are extensions of the padded products by the fixed-cutoff argument in CC6. The right norms of a Hermitian H equal their left counterparts. No row-freezing approximation, full-score supremum, or 1/alpha finite-pad correction is used in this estimate. The two products still subtract as [Q_nu,H]; a sign cancellation is not asserted.

For literal real slice multiplication H=h, use CC8 also on H and interpolate to obtain ||rho^(1/r) H||_(S_r)<=||h||_(2n,mu), since Tr(rho |H|^(2n)) is exactly the original periodic moment, and the 2-norm is the actual second moment. A scalar can be subtracted from h in this contact estimate. For arbitrary bounded Hermitian H one can instead use ||H||. Write M_H for the lesser admitted cap and

    V_(a,d)=K^a [Q_nu,H] K^d/sqrt(Z),
    ||V_(a,d)||_HS <= M_H [B_nu(r_a)+B_nu(r_d)].                  (CC13)

All constants uniform in volume on the admitted fixed-stencil local spin moment calendar. A general positive-width path insertion needs its actual width, trace moment and pad allocation; it is not covered by setting width zero. No arbitrary continuum renormalized composite moment has been inferred.

For the original X,Y contacts substitute [Q_nu,H] for H in BC5. The exact X placements are (u+b/2,v+3b/2) and (u+3b/2,v+b/2), with signs +,-. The Y placements are (u,v+2b), (u+2b,v), (u+b,v+b), with signs +,+,-2. Each placement has a+d=N/2. Their triangle bounds from CC13 therefore control both complete contact norms. Keep the existing TG166/167 bound if it is smaller.

For fixed positive fractions of the full period in both pads, choose n once large enough that theta has a positive lower bound for all these placements. For m unweighted spatial faces the new magnetic contact cost at isotropy is at most C_(n,nu) M_H m^(1-theta/2)/sqrt(beta) for a placement, rather than an m factor from ||T|| in the second product. At equal central padding a=d=N/4 and dyadic n=8, r=4 and theta=3/7, giving exponent 11/14. The exponents can approach 3/4 at that placement with larger fixed n; there is no uniform limit in n. The log-isotropic source T=beta B introduces its actual factor beta. At spatial-only intermediate coupling use the finite-restoration endpoint bound without sqrt(beta). Extremely unequal pads may require n to increase; no uniform such calendar inferred. This is an absolute estimate for the second ordered product and the combined contact, not a bound after dividing by sqrt(D).

## CC5. Pair the new contact with the actual signed physical ratio

With the original BC5 slice-mark X, Y and D=||X||², E=||Y||², r0=E/D, write s_eta=2 sinh(eta/2). The central padded kernel V_(u+b,v+b) from CC13 gives exactly, on the original energy entries,

    (X_c)_ij=2 sinh(b omega_ij/2) V_(u+b,v+b),ij,
    (Y_c)_ij=4 sinh²(b omega_ij/2) V_(u+b,v+b),ij.                (CC14)

The two signs for X are those of H K^b-K^b H. Restricting to the actual near relative band J_eta={|b omega|<=eta} gives ||1_J X_c||<=s_eta ||V|| and ||1_J Y_c||<=s_eta² ||V||, with the actual physical clock. This improves the near-contact bound without changing the mark placements or assuming low absolute energies.

In the actual normalized pair distribution rho_X, let f=4 sinh²(b omega/2). The signed contact term in dot r0 is MC6:

    dot r0_c=2 Re <(f-r0) X,X_c>/D.
    |dot r0_c on J_eta|
        <=2 s_eta ||V||/sqrt(D) sqrt(int_(J_eta) (f-r0)² d rho_X).
                                                                    (CC15)

The complementary term is bounded with the complete X_c placement budget and its actual complementary contrast variance. On the TG143 calendar with cutoff v<r_ref, the latter is bounded by

    int_(y<v) (f-r0)² d rho_X
       <= 4 v^(j-2) F_*/D + 4 r0² v^j F_*/D

using MC7 and TB1. This bound is on the original slow-witness reference, not a new temperature. The fast-tail factor may vanish after the prescribed ordered limits, but it cannot be multiplied by a mesh-divergent uncalibrated contact cost and declared small. The near estimate still contains M_H, the actual pad exponent and D. Keep the complete signed pairing and its common partition cancellation; no independently measured observer or norm replaces it.

The full derivative is now the S_nu Duhamel response plus CC15 and the complementary contact, with no separate off-resonant bulk payment. The near-resonant S_nu insertion, including its diagonal/occupation contribution, has no proved favorable sign. A dimensionless nu of physical order mesh would make k_nu diverge as mesh^(-2), so merely decreasing nu cannot prove the physical limit. The existing TG166 four-state control still has b^10 D->11/6, b²(E/D)->35/11 and b^(-2) dot(E/D)->(96/121)(q(1)+1)>0. CC3 exactly reproduces this full derivative for any chosen nu. Therefore neither the improved absolute two-product bound nor the smooth bulk transfer implies a uniform relative derivative without the actual source geometry.

## CC6. Exact remaining max-cut

Forward: TG167's actual skew Gram and original spin moments now feed both ordered products, with the complementary bulk fraction transported into the same contacts and the literal slice-mark moments on the same period. Requirements: bound the combined *signed* remaining S_nu bulk and padded contact contribution relative to the actual calibrated D along the admitted physical restoration calendar (or bypass interpolation by direct P.408). Do not impose a new requirement to prove all microscopic high moments of the complete unmarked score or a uniform auxiliary gap. Backward: TG143 TB3 still needs a common physical compact-band share or E>=delta_G D on the original slow witness, or direct P.408. The raw mark moment and pad fractions must be checked for each actual admitted use; the original calibrated general temporally smeared family is not covered by this slice-mark proof. No proof of coherent physical attenuation or common B2/L5. Preserve TG141 OG5's all 60 historical rows, conditional B1/B3, source A0.1, A0.2/C1, G1, H04–06 and V01–04. Both Clay flags false.

## Verification

[Python/SymPy checker](../../scripts/check_ym_collective_contact.py) executed locally with OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 timeout 90s: 38,277 exact rational/symbolic assertions and 8,435 numerical matrix diagnostics PASS. Executed Git blob 3e50ce3668757c65abe462e481cda6f147cd8f90. Exact smooth signed reallocation, all 1,152 pad calendars and their five placements, dyadic trace folding and shift-chain domination; numerical twelve noncommuting product-electric fixtures, three nu values and four pad calendars, both isotropic-form and spatial-only tangents, moment and interpolation bounds, actual BC5 near factors, and the original TG166 slow four-state family through b=128. These are finite controls, not continuous four-dimensional Wilson integration or independent proof of the inherited UV admissions. [Rendered and inspected diagram](figures/YMCollectiveContact.svg), blob 0927bb405cae33ac6f1c4d19570f365553688a97. Existing [Lean](../../Artifacts/ym-terminal-frontier/ScalarScoreTimeBudget.lean) and [Agda](../../DASHI/Physics/YMCollectiveColumnWeld.agda) owners extended with exact scalar reallocation and normalization algebra. No local Lean/Agda executables, kernel replay, independent review, CI, subagents or master mutation. Synchronize [Paper 3](../papers/live/Paper3YangMillsClayDraft.md), [whole-system roadmap](../roadmaps/YMClayTerminalWholeSystemReverseSolve20261208.md#tg168--collective-ordered-contacts) and [remaining-lemma ledger](../roadmaps/YMClayTerminalRemainingLemmaLedger20261204.md).
