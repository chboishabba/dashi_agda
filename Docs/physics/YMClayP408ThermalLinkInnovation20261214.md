# TG120 — two-energy thermal suppression of the original link innovation

14 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry #1589 5a0bb7c421b0d95bd7ebe853b34a1dafbd0ffabe. Continue [TG119 EL1–5](YMClayP408EqualLengthDual20261214.md), [TG118 SD1–5](YMClayP408ShortBridgeDual20261214.md), [TG103 WA2](YMClayP408WallAssembly20261213.md), [TG104 CD1](YMClayP408CoupledDetailClock20261213.md), [TG111 ZW1–6](YMClayP408ZeroWallScore20261213.md), and [TG83/TG85/TG68](YMClayP408RetainedBridgeAmplification20261210.md). Wilson, Phys. Rev. D 10 (1974) 2445 DOI 10.1103/PhysRevD.10.2445; Lüscher, DOI 10.1007/BF01614090. Conditional projection, spectral calculus, Perron conjugation and triangle inequality retain ordinary attribution. The new DASHI deduction is a TWO-ABSOLUTE-ENERGY matrix element bound on a conditionally centered physical multiplication, followed by an occupation-weighted original periodic near-static trace bound. Not a new general operator theorem, new mandatory criterion or independent verification of WA2. Prior donor/JMD/meta-introspector/reviewer provenance preserved.

## TI1. Use the original electric interaction on the full slice space

Use the admitted finite spatial Wilson transfer K=M E M, normalized by its positive largest eigenvalue. M is the spatial magnetic half-weight; E includes temporal electric and gauge integration. Its exact Perron transform T on the stationary physical gauge-invariant L2 law pi is unitarily equivalent to K at this SAME cutoff and spatial box. In particular multiplication by an invariant scalar h intertwines unchanged, and the normalized eigenvalues lambda_i and finite trace partition are identical. No thermodynamic or continuum limit exchange is used. In the admitted SU(2) nonaliased convention of WA2, retain all central spatial links except one, P conditional expectation onto this retained field and Q=I-P. Conditional expectation commutes with gauge action by invariance of the raw stationary measure and of the retained sigma field under that action; it preserves physical invariant functions. On the full physical space including constants (both sides annihilate constants), WA2 proves

    rho Q <= I-T²,   rho=sech² beta.                         (TI1)

The specific source input is one temporal plaquette coupling the deleted link to the past, while the original spatial magnetic and Perron factors enter the base measures at fixed retained data. More generally the calculation below holds for any such admitted full-space loss and conditional projection, not from a bound on a compression. No claim for arbitrary compact groups beyond the inherited source estimates.

For bounded real invariant literal slice mark h, decompose h=h_c+h_d with h_c=P h and h_d=h-P h. Write H_d for multiplication by h_d, H=||h_d||_infinity. In particular for one original normalized SU2 plaquette deficit h=beta(1-Re P_face), with a link of that face deleted, H<=2 beta. The conditional expectation uses the stationary source with its actual magnetic and Perron weights, not a flat Haar projection. The exact cancellation P H_d P=0 follows by conditional expectation. h_c is a genuine generated conditional mark, not a bare mark on the untouched links and not assumed small.

## TI2. Two-energy matrix element bound

Set H_a=-a^(-1) log T spectrally on the positive physical transfer, and F_E=1_[0,E](H_a), E>=0. Then TI1 gives

    ||Q F_E||² <= d(E):=min(1,(1-exp(-2aE))/rho).

Using the exact identity H_d=Q H_d + P H_d Q (because P H_d P=0), for any E,F>=0,

    ||F_E H_d F_F|| <= H min(1,sqrt(d(E))+sqrt(d(F))).       (TI2)

Both initial and final states are controlled, with no assumption that P commutes with the transfer. This differs from ZW2's one-vector vacuum/innovation soft norm. In particular a complete equal-cutoff low-low block is bounded in OPERATOR norm by H min(1,2 sqrt(d(E))), not by a per-entry estimate which then pays multiplicity. The result holds for every pair of normalized physical states in those spectral spaces. On the inherited conditional SU2 calendar beta=(11/(3 pi²)+o(1)) log(1/a), for fixed finite E the squared block norm of one normalized plaquette innovation is O(beta² a^(1-22/(3 pi²)+o(1)) E), tending to zero. This is an absolute bound on a particular generated difference of observables; no normalized late BC5 bound follows without the next relative payments. Fixed-smear calibrated extensive sums cannot inherit the one-mark infinity norm without paying the actual synthesis.

## TI3. Insert into the original periodic BC5 trace

Use TG118 notation b even, i=l+b/2, j=r+b/2, Tlen=i+j+b, Z=Tr K^(2Tlen), D(h)=||K^i(h K^b-K^b h)K^j||²_HS/Z. The notation Tlen is a length; T above is the Perron transform. For nu>0 define the near-static band of pairs |E_p-E_q|<=nu, with energies E_p=-log(lambda_p)/a, and D_near(h) its contribution to D. Equal-energy pairs already vanish. Let v=exp(-a nu), f_nu=1-v^b. For pairs in the band, order the indices by lambda_p>=lambda_q (E_p<=E_q). The weight before the mark square is bounded by

    lambda_p^(2i) lambda_q^(2j) (lambda_p^b-lambda_q^b)²
      <= f_nu² lambda_p^(2Tlen),

and similarly for the reversed orientation, including unequal outer pads. Thus for real h_d, with symmetric/Hermitian matrix entries, the sum over the two orientations pays at most twice the sum over the smaller absolute energy. For fixed p the entire admitted row/column subset q in the band with E_q>=E_p lies in F_(E_p+nu), as does p. TI2 gives

    sum_(q in this subset) |(H_d)_pq|²
      <= H² min(1,4 d(E_p+nu)).

Consequently with the actual single-copy original full-period Gibbs occupation omega_p=lambda_p^(2Tlen)/Z,

    D_near(h_d)
      <= 2 H² f_nu² sum_p omega_p min(1,4 d(E_p+nu)).        (TI3)

The estimate uses the actual eigenvalue powers and partition; no independent shorter partition, no thermal state count or bound on each matrix entry times dimension, no equality between the periodic slice marginal and the stationary one. The latter was used only to prove an operator norm in the unitarily equivalent physical space. Positive trace powers and bounded multiplication justify the countable sums; nonnegative termwise truncation suffices. General oriented path marks are not multiplication by h_d and require their own admission and cancellation.

For a cutoff E0>=0 write W_hi(E0)=sum_(E_p>E0) omega_p. Then the occupation expectation in TI3 is bounded by

    min(1,4(1-exp(-2a(E0+nu)))/rho) + W_hi(E0)
    <= min(1,8a(E0+nu)/rho) + W_hi(E0).                    (TI4)

It is the smaller absolute energy which indexes this split; at its boundary the second energy can be as high as E0+nu. If one instead cuts both energies at E0, the boundary strip must be retained. The actual thermal tail has not been paid. The exact weighted version TI3 can be sharper and does not assume a finite uniform mean energy. Fixed absolute E0, fixed physical b a, and the SU2 calendar above make the LOW-energy term of TI3 go to zero for the one plaquette innovation, with no spatial-volume factor, before any division by D(h). No claim about the true high-high occupation or full periodic normalized marked ratio.

## TI4. Remaining payment is on the generated conditional mark and late norm

Let X(h) be the normalized signed first-contrast kernel as in TG118, and project spectrally onto the above pair band, denoted N_nu. It is an orthogonal projection on HS and commutes with the scalar spectral contrast. Linearity and triangle inequality on the complete same-period signed kernels yield, for D(h)>0,

    sqrt(D_near(h)/D(h))
       <= sqrt(D_near(h_c)/D(h)) + sqrt(B_d/D(h)),          (TI5)

where B_d is the right side of TI3, or an admitted upper bound from TI4. No cross term is silently removed. On the complementary band t=C²>=tanh²(ba nu/2); hence the actual normalized physical contrast obeys

    q >= tanh²(ba nu/2)
         * [1-(sqrt(D_near(h_c)/D(h))+sqrt(B_d/D(h)))²]_+.  (TI6)

This is a quantitative source-native contribution to the original physical target q of WT7–8. It is not another dual acquisition method. To get a positive common physical margin from it requires a common fixed physical nu>0 and a relative bound strictly below one for the sum in TI5 on the admitted calendar. Neither generated h_c nor the ratio B_d/D(h) has been paid uniformly; the small absolute low-energy term is NOT o(D(h)) for a moving late witness merely from its absolute convergence. The retained generated h_c can carry the entire coherent infrared component. Can repeat TI1–5 for an admitted sequence of actual conditional projections with their own physical form constants and telescope the marks before estimating; no automatic one-link estimate for a growing deleted set or free cancellation of the cross terms. No need to use this route if the original signed response/thermal alternative succeeds.

## TI5. Countercontrol and validation

Positive reversible product of two two-state chains with retained eigenvalue lambda_n=1-1/n², detail eigenvalue 1/2, retain first bit. I-K²>=3/4 Q while the mark equal to first-bit sign has h_d=0, and on b=2n, a=1/n the exact BC5 ratio (1-lambda_n^b)²/lambda_n^b tends to zero. Thus even perfect two-energy control of the innovation does not control the retained mark or supply a positive full margin. This is not a Wilson counterexample.

Local OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 timeout 90s python scripts/check_ym_thermal_link_innovation.py: 1,674 exact rational assertions PASS, executed blob e5fa9ecd1714b9f2e7a25a1411fb9769519e332f. Twelve strictly positive reversible four-state transfers with noncommuting P, exact full-space form checks, four ratio bands, 144 padding/band fixtures and two thermal cuts per fixture; six coherent slow controls. Finite matrix checks only, no full continuous Wilson integration or kernel replay. Local energy-band schematic rendered and inspected. Scalar Lean source only, compiler unavailable. No manual CI, master mutation or independent acceptance. B2/L5 common physical margin, actual relative retained/late normalization, full calibrated word coverage and source/same-H reconstruction remain open. Both Clay flags false.
