# TG181 — EV8 magnetic Gram block saturation, not small Feshbach coupling

14 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry PR #1589
aa3e0f55e11cb5af3c22fc43e53cc544ede78a47. Reuse [TG179 EV2, EV8](YMClayP408ElectricVisits20261214.md),
[TG173 EC4](YMClayP408ElectricClusterCut20261214.md),
[TG176 PR1–4](YMClayP408PacketReturn20261214.md),
[TG177 OS1–5](YMClayP408OuterShellResummation20261214.md),
[TG180 LC1–4](YMClayP408TwoSidedElectricCut20261214.md) and TG143.
Wilson, Confinement of quarks, Phys. Rev. D 10 (1974) 2445,
DOI 10.1103/PhysRevD.10.2445; Lüscher DOI 10.1007/BF01614090;
standard polar decomposition and Schatten Hölder (Barry Simon,
Trace Ideals and Their Applications, Ch. 2); Geneviève Dusson,
Israel Michael Sigal and Benjamin Stamm, The Feshbach-Schur map
and perturbation theory, arXiv:2105.02058, for classical Feshbach
context, not a supplied Wilson gap. Tadeusz Bałaban, Convergent
Renormalization Expansions for Lattice Gauge Theories, CMP 119
(1988) 243–285, DOI 10.1007/BF01217741, and CMP 122 (1989)
355–392, DOI 10.1007/BF01238433, as attributed in the existing
conditioned-observable owner. Preserve donor/JMD/reviewer
provenance per Docs/SourceAttributionPolicy.md. New DASHI deduction:
EV8's nearly scalar compression forces strong relative off-block
coupling in the same original thermal Schatten metric. Not a
proof of physical coercivity.

## MB1. Audit the actual proposed weld

At entry, DASHI/Physics/Closure/YMFeshbachSchurFiberGapBridgeReceipt.agda
records finite Z/7 fibre evidence, with Feshbach projection, Schur
complement, tensor domain and full-gap promotion explicitly false.
Its gate3DensityStillOpen field has equality to true for
gate3DensityOfCarrierCoreProved despite the old receipt text saying
unproved; this is a naming/text discrepancy, not physical evidence
to resolve here. YMHamiltonianDominationCompositeBoundary.agda is
explicitly a fail-closed ledger, not a domination theorem.
DASHI/Physics/YangMills/BalabanClayT5ConditionedObservableLocalizationSummationExact.agda
proves finite summation from localTermExponentiallyLocalized and
finiteDecaySumBelowTailBound; the physical expansion, shell norm
and infinite-tail inputs are conditional. The proposed E1D1
plaquette-fluctuation file is named in
[the original handoff](YMClayCrossNumeratorBishopTemporalHandoff20261111.md);
the handoff demands a genuine normalized blocked-vs-bare Wilson
cross-numerator estimate. Do not treat the suggested filename as a
proved estimate. None supplies B2/L5.

## MB2. Actual off-block size forced by a nearly scalar insertion

On the original isotropic EV2 calendar K=S* S, G=S S*, N even
>=2, Z=Tr K^N>0. Let P=P_B be a raw electric patch character
projector, Q=I-P. Define A=S* P S, B=S* Q S=K-A (physical
space), J=Q G P (raw space). The symbol B here is the complement
row, not the original marked block. EV8 gives

    A=p K+D, B=(1-p)K-D, p=r^(-|patch|),
    ||D||_N/Z^(1/N) <= eps=p u,
    u=(1+T)^|patch|-1,

where T is EV4's sum of suppressed nonidentity translations.
The same bound follows from the single centered Fourier
expansion in EV4. No commutativity of D,K assumed.

Put a0=||A||_N/Z^(1/N), b0=||B||_N/Z^(1/N),
c0=||J||_N/Z^(1/N). The polar decompositions of P S and Q S
identify the nonzero singular values of J with those of
B^(1/2) A^(1/2); thus by Schatten Hölder c0<=sqrt(a0 b0).
The raw diagonal blocks P G P and Q G Q have the nonzero
spectra of A,B respectively.

The original thermal weighted product gives

    Tr(A B K^(N-2))/Z
      = p(1-p)+(1-2p) Tr(D K^(N-1))/Z
                   - Tr(D^2 K^(N-2))/Z
      >= p(1-p)-|1-2p| eps-eps^2.                   (MB1)

Use cyclicity and Hölder; the last trace is nonnegative.
On the other hand AB=A^(1/2)(A^(1/2) B^(1/2))B^(1/2).
Hölder including K^(N-2) (identity when N=2) gives
|Tr(A B K^(N-2))|/Z<=sqrt(a0 b0)c0. Thus

    c0 sqrt(a0 b0) >= [p(1-p)-|1-2p| eps-eps^2]_+,
    c0 <= sqrt(a0 b0).                             (MB2)

Since a0<=p+eps, b0<=1-p+eps, for 0<p<=1/2 and 0<=u<1
the numerator factors as (p-eps)(1-p+eps). Both norms are
nonzero (by reverse triangle). Therefore

    (1-u)/(1+u) <= ||Q G P||_N /
         sqrt(||P G P||_N ||Q G Q||_N) <= 1.        (MB3)

In particular for fixed p, u->0 forces c0->sqrt(p(1-p)).
For varying patch p the relative ratio still tends to 1.
This is conditional on EV2 and its original norm/calendar;
not an operator-infinity estimate or a bound on each eigenmode.
On EV4's fixed r, logarithmic beta, l<=floor(log_r log(1/a))
calendar, u->0. Small centered compressed insertion does NOT
give small relative off-diagonal coupling of this block. This
is an actual consequence for the original Wilson row, not a
synthetic slow-register analogy.

## MB3. Exact limiting geometry and the neutral-channel caveat

At D=0, A=pK, B=(1-p)K. On the positive support of K the polar
identification of the two ranges makes G unitarily equivalent
there to K tensor the 2x2 matrix

    [[p, sqrt(p(1-p))], [sqrt(p(1-p)), 1-p]].

This matrix is a rank-one projection. Its eigenvalues are 1,0;
the physical spectrum of K survives unchanged, with an additional
null copy in the lift. Dropping the off-block terms would change
the nonzero spectrum. This explains the saturation, not a claim
that the actual Wilson Gram has D=0 at finite beta. For a
particular eigenvalue lambda>0, the P-block diagonal is p lambda,
and the exact Schur return at z=lambda is
p(1-p) lambda^2/(lambda-(1-p)lambda)=(1-p)lambda;
the sum gives lambda, not p lambda.

The raw P_B is not a projection onto a chosen physical neutral
excitation or singlet of a fusion channel. The true gauge-invariant
subspace already contains neutral contractions. Do not identify
the raw electric complement with a gapped coloured Hamiltonian
sector, or the full null space of G with physical excited states.
MB3 refutes the proposed small-EV8-coupling inference on this
particular cut, not Feshbach theory, a differently constructed
projection, or a possible Wilson gap. It does not imply that the
Schur return has no signed cancellation on the physical witness.

## MB4. Consequence for the existing BIDI work

Forward: EV8 pays compressed nonidentity insertions, but the scalar
propagation and the magnetic Gram off-block return remain large
relative to their two diagonal blocks. Use the complete G with its
actual marks and polar metric, not a weakly coupled replacement.
Requirements: actual signed connected return on the original
localized TG177 endpoint (OS4 includes both moving marks); the
conditioned-shell majorant in the Bałaban owner is an optional
sufficient producer only if its full original-source hypotheses
are proved. No need to separately prove an unsigned shell bound
or a small off-diagonal norm. Backward: TG143/P.408 common physical
rate. This is the same B2/L5; no new compulsory criterion. Both
Clay flags false; OG5, source/field/group/acceptance scope unchanged.

Local OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 timeout 90s Python
[scripts/check_ym_tg181.py](../../scripts/check_ym_tg181.py):
400 exact rational assertions and 794 floating checks PASS.
Exact noncommuting 2x2 rows with even N, dense positive matrix
fixtures, finite SU2 square with character truncation (48 states),
256-node Gauss-Jacobi magnetic matrix, original normalized
Bessel convolution on four links and a single C3 raw residue
fraction. For beta=8,16,32 the measured u is 0.31592066,
0.02194616,0.00015497399; relative off-block norm is 0.98653332,
0.9998388,0.99999999. Reduced square diagnostics are floating,
not interval enclosures or full Wilson lattice verification.
Executed Git blob d9f49371fdb997ffa651a5379592246c16344ff5.
Local figure generated and inspected. Lean scalar inequality
source added; no Lean/Agda executable or kernel replay, CI,
master mutation or independent acceptance.
