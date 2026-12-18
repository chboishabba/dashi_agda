# EP recovery-first: actual Perron and Hadamard source specialization

Parent c9c447c48fc965e321ca04c88ff69d36e5fd23cb. Recovery, not a replacement analytical architecture.

## Existing owners and exact scope

- Agda merged PR #128 (3b7bc38f38908110cd1bfce7f7f2fcf9d12b6380), DASHI/Analysis/PrimeCountingTransforms.agda blob 97af064df8c814c67397767ea44774811f85ba53: PrimePowerPerronMellinBridge.perronMellinIdentity is the forward log-zeta/Mellin witness, and PrimeThetaPartialSummation is the partial-summation witness. These are record fields, not an unconditional inverse finite-height theorem.
- Lean main Imported/reference/zeta23/Zeta23/ThmE/LandauChi.lean blob 9b9f9a330778f58c963002e2b488fb5d6661669b: L_logDeriv_partial_fraction proves a local finite sum with multiplicities and O(log(q(|t|+3))) remainder.
- FullLineChi.lean b7bb191530c723adbf736cc86475dfc886f394ad: good_heights_chi already selects the SAME positive/negative height R in [j,j+1] with nonvanishing and O(log^2(q(j+3))) on [1/2,2]. Do not rebuild the conservative height selector.
- FullLineChiProof.lean 9416a67313657b74c4c490f7fc262e07c4d0ce9c: norm_logDeriv_L_le_of_one_lt_re, digamma_growth_wide, norm_logDeriv_archChi_le, gammaFactor_eq_parity and logDeriv_completedLSym_sub_L.
- CountByIntegralChi.lean 924cc5c863b9429d18c53faf2ddb99bf66010592: completedLSym_one_sub, completedLSym_eq_zero_iff, analyticOrderNatAt_completedLSym, logDeriv_completedLSym_split.
- VerticalLineChi.lean 59b02623e04e65e37288e68b82a1ed1d32090612: neg_logDeriv_LFunction_eq, actual twisted von Mangoldt LSeries; GammaSideChi.lean 07b64e0a553cf16d7498fb2ec52901ec7537d4ab: logDeriv_archChi.
- Analytic/RectangleLogDeriv.lean db30df619c414827f45a20b95fd173edd3600ee1: residueTheorem_finset, rectangleIntegral'_mul_logDeriv_of_poles, rectangleIntegral'_mul_logDeriv.
- RvMChi.lean dbd208e727e5661db1e9d99034de7f06ab55fa04: rvmChi is the dyadic asymptotic plus local count, not the exact BMOR numerical global count.
Original Alpöge–Furman / Anthropic zeta23 authorship and Apache-2.0 attribution retained.

External upstream PNT+ (AlexKontorovich/PrimeNumberTheoremAnd, pin 471f10c8164d59ed782680c5cd5d884e632e43c9, Lean v4.36.0):
- PrimeNumberTheoremAnd/PerronFormula.lean blob 20133d1c04ca31c1f9e6da5eeb88eaa42deda03b: formulaLtOne, formulaGtOne, contourPull, residuePull1/2, horizontal and vertical integral bounds. Actual integrated inverse kernel y^s/[s(s+1)] with limit (1-1/y)_+, not the sharp finite-height kernel y^s/s.
- PrimeNumberTheoremAnd/Mathlib/Analysis/Complex/HadamardFactorization/Order.lean blob 02e0c427228ad182b67f7d66702012af82a6f25b: EntireOfOrderAtMost, hadamard_factorization_of_order, hadamard_factorization_of_order_reindex. Actual generic entire-function product theorem, not restricted to zeta. Matteo Cipollina and PNT+ contributors, Apache-2.0. Generic quotient source blob 20048812c96d5f73d715b837503851871df26b26. Zeta-specific IEANTN/HadamardLogDerivative.lean blob 0addaa093c68e0a8840b084bf1d0c70a08e80148 contains finite and conditional genus-one bridges; do not infer arbitrary Dirichlet factorization from its name.
The PNT+ pin is an upstream reference, not claimed already vendored or compatible with the zeta23 environment. No external code copied.

## Exact scalar EP Lemma 27 — specialize the existing residue receiver

Source: EP arXiv:2003.01925v4 printed p27, rendered PDF page 26; EP cites Davenport, chapter 17. Let y,c,T>0, a=log y and
I=(1/(2 pi i)) integral from c-iT to c+iT of exp(a s)/s ds.
Let delta=0,1/2,1 according as y<1,=1,>1.

If a !=0, apply the existing finite rectangle residue theorem to exp(a s)/s.
Close right for a<0 and left for a>0; the only pole is 0 with residue 1,
included exactly in the left case. For fixed T, take the remote vertical
line sigma=c+U (a<0) or c-U (a>0); its norm is bounded by
2T exp(a sigma)/|sigma| -> 0. Both horizontal rays are integrable and
their total normalized norm <=
(y^c/pi) integral_0^infty exp(-|a| u)/T du = y^c/(pi T |a|).
In particular |I-delta| < y^c/(T |a|).
This argument uses a fixed finite height and sends the REAL boundary
outward, not the height to infinity. It is not differentiation of a
conditionally convergent integral.

To recover the independent small-window bound, if T|a|>=1 the preceding
estimate already gives |I-delta|<y^c. Otherwise pair t and -t on the
original finite right line:
I/y^c = (1/pi) integral_0^T [c cos(at)+t sin(at)]/(c^2+t^2) dt.
For 0<aT<1, the integrand is nonnegative, and cos<=1, sin(at)<=a t
give 0<=I/y^c <= atan(T/c)/pi+aT/pi <1/2+1/pi<1.
Since 0<1/y^c<1, their difference has absolute value <1.
For -1<aT<0, cos(at)>=0 and sin(at)<=0, and |sin(at)|<=|a|t
give -1/pi<I/y^c<1/2; here delta=0. Thus |I-delta|<y^c.
For a=0, I=atan(T/c)/pi, and |I-1/2|=atan(c/T)/pi<c/T.
Combining proves the exact Lemma27 strict min bound including the
half-jump. Ordinary mathematical proof; existing generic residue theorem
is source-inspected but this specialization is not yet a Lean elaboration.
Consequently Lemma28 now needs only its Dirichlet-series interchange
and explicit zeta derivative cap as formal source welds, not scalar
Perron mathematics.

## Global order of the actual completed actor

Use completedLSym chi, not an independently defined entire function.
For Re s>=1/2 the existing completed_eq_gamma_mul_L and parity identity
give its expression q^(s/2) Gamma_R(s+k) L(s,chi), k=0 or 1.
Existing LGrowth.norm_LFunction_le_of_re_pos gives
|L(s,chi)|<=2q |s|. Write z=(s+k)/2, Re z>=1/4.
From Euler's Gamma integral, |Gamma(z)|<=Gamma(Re z).
For a=Re z in [1/4,infinity), split the positive integral at 1:
Gamma(a)<=4 + (ceil(a))! (for t>=1, t^(a-1)<=t^ceil(a)).
Then log(4+ceil(a)!) <= C (1+|s|) log(2+|s|) for absolute C.
The q and pi exponential factors and polynomial L-growth are absorbed
in a conductor-dependent constant. This proves
|completedLSym chi(s)|<=exp(C_q(1+|s|)log(2+|s|)).
For Re s<1/2, use actual completedLSym_one_sub, chi inverse primitive,
and |1-s|<=1+|s|; the finite nonzero root-number norm is absorbed into
C_q. For every eps>0, log(2+r)<=C_eps(1+r)^eps. Hence actual actor
is EntireOfOrderAtMost 1, with differentiability from the existing
differentiable_completedLSym owner and nontriviality at s=2.
No GRH needed. Apply generic hadamard_factorization_of_order with rho=1
after version-matched transport: exponential polynomial degree <=1
and genus-one product, with no zero at origin from
completedLFunction_ne_zero_of_re_nonpos. Reindex by actual zeros and
analytic multiplicities via completedLSym_eq_zero_iff and
analyticOrderNatAt_completedLSym. Differentiating product normally
on compact zero-free regions yields paired difference at s,w, with
the constant exponential derivative cancelling. The actual order
argument is now ordinary proof; formal Gamma bound, canonical-product
log derivative, version-matched divisor-index equivalence and kernel
acceptance remain. The previous unified Laurent bound can consume it.

## Acceptance and priorities

Direct Lean adapters GRHEPExistingAnalyticExact.lean commit
32c2cd1d1d3bf64377d93e7c6f9dd8de6450f322 call actual good_heights_chi,
norm_logDeriv_L_le_of_one_lt_re, neg_logDeriv_LFunction_eq, actual paired
arch identities and zero/multiplicity owners. Source-written, unelaborated.
Good-height donor bound is conductor-dependent existential, not EP's
sharp explicit decimal. Remaining exact differences: c>2 extension for
x near 2, far-left Gamma/reflection bound on actual chosen lines, formal
finite rectangle with origin/trivial poles, original BMOR global
constants and exact rounding. Do not re-open generic Perron, contour,
good-height, Gamma or Hadamard architecture. Search coverage: Agda/Lean
default code, Perron commit/PR searches, #128/#1533/#1568 file inventory,
Lean root/subtree enumeration, targeted branch-name queries and actual
PNT+ files. Large ImportedLeans tree truncated; not proof of absence
elsewhere. No local Lean/Agda or CI. No merge or new security claim.
