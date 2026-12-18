# P.53 — quantitative coherent response and quadratic infrared obstruction

Johl Brown / DASHI source-specific research direction and synthesis. Distinct JMD, meta-introspector and reviewed donors preserved. Classical spectral calculus, Hausdorff moments, Gaussian covariance and Wick pairing separately credited. Entry #1557 584e5a2395570a97ffe9327d610381b15a4ad923. Read [P.51](YMClayTerminalPeriodicTimeDifference20261207.md), [P.52](YMClayTerminalRetainedCollarLocalization20261207.md), [slab §§23, P.18.2–3](YMClayTerminalSlabSameHCurvature20261204.md), [all-depth §§37–39](YMClayAllDepthOrthogonalGeneratedWholeCut20261204.md). The latter already controls high-relative activity, rank selection, and the regular whitened relative backbone; slab §23 already proves the low-momentum Gaussian retained linear obstruction. Do not duplicate them or promote their local estimates to physical mixing. Targeted source audit, not exhaustive transitive or external proof verification. P.53 tranche is distinct from terminal marked equation P.45.

## P.226 — actual sharp finite-period polynomial response bound

Use the actual normalized symmetrized separated marked correlation K of P.51, all marked kernels padded to the same width f, on the same period L. For each unequal positive unordered eigenvalue pair q in (0,1) and weight A>=0, its K(t) contribution is A(q^t+q^(L-t)). For J_d(t)=K(t)-K(t+d), at strictly positive blank arcs and 2t+d<L, the actual pair difference is A q^t(1-q^d)(1-q^(L-2t-d)). Equal-energy contributions cancel and zero eigenvalues do not contribute on these arcs.

Fix an admitted reference t0, step d>0 (no requirement d divides L), n>=0, t=t0+nd, and require every placement through t+d before overlap and 2t+d<L. Set x=q^d. Each pair difference is bounded above by A q^t0 x^n(1-x), which is at most its nonnegative K(t0) contribution times c_n, where c_0=1 and
    c_n=n^n/(n+1)^(n+1), n>=1.
This maximum over [0,1] is attained at x=n/(n+1) by differentiating x^n(1-x). Summing the positive pairs yields
    0 <= J_d(t0+nd) <= c_n K(t0) <= K(t0)/(n+1).       (226.1)
A single near-static atom at the maximizing x in the long-period limit gives sharpness among unrestricted positive spectral laws, not a Wilson counterexample. At general physical additional time T=a(t-t0)>0 and shift s=ad>0 replace n by T/s in the same scalar optimization:
    c(T,s)=s/(T+s) (T/(T+s))^(T/s) ~ s/(e T).
Moreover the decreasing mirror factor gives J_d(t+d)<=J_d(t) on admitted successive placements, and the finite positive sum telescopes:
    sum_(j=0)^n J_d(t0+jd)=K(t0)-K(t0+(n+1)d)<=K(t0).
This is a genuine cutoff-uniform time response comparison in units of the actual separated reference, not a new conditional inverse, not a positive exponential rate, and not a coincident norm estimate.

## P.227 — Loewner response comparison for complex signed word families

For any finite collection of actual common-width marked kernels, polarize the self trace K and J using D(A)=A tensor P^f-P^f tensor A, which is linear in A. At each unordered spectral pair the weights are a positive constant times the sum of the two outer products of its oriented marked matrix-element vectors. Denote the positive Gram matrices at the separated reference and at each decrement by K0 and J_n respectively. The scalar factor in P.226 does not depend on the chosen word. Thus
    0 <= J_n <= c_n K0   in Loewner order,
    sum_(j=0)^n J_j <= K0,
    J_(n+1) <= J_n
as quadratic forms on arbitrary signed/complex coefficient vectors; the endpoint K(t0+(n+1)d) is PSD. A kernel of K0 is also a kernel of every J_n. Mixed-word bounds follow by Cauchy–Schwarz in the positive J_n form, not by assuming entrywise positive covariance. The normalized comparison is independent of number of words, volume or support. Bounded K0 in an absolute norm for growing families is not inferred. Reflection is the actual adjoint placement, not mere coefficient conjugation.

## P.228 — ordered physical limit and actual summability

P.18.2/P.29 supply the bounded separated reference for each admitted fixed-width calibrated word on the actual selected calendar. P.18.3 further supplies the positive reconstructed moment measure on [0,1] when the actual ordered moments exist, with x=exp(-s Delta), and the possible static atom at 1. No new limit order or uniform width bound. Therefore (226.1) gives an actual O(s/T) physical upper bound in those admitted limits, and for the fixed shift s the limiting response is j_n=int x^n(1-x) dmu(x). Summing by monotone convergence,
    sum_(n>=0) j_n=mu([0,1))<=mu([0,1]),
and j_n is nonnegative and nonincreasing. Hence n*j_n ->0: for n>=2, floor(n/2)*j_n is bounded by the tail sum from floor(n/2) through n, tending to zero. In particular each actual fixed word response is o(1/n), not just O(1/n). For mixed words apply the positive form bound or polarization; for each fixed finite family it also gives an entrywise and finite-dimensional norm result. Do NOT infer summability of separate pointwise limsups without the actual common moment limits, or a uniform o(1/n) over arbitrary varying words/limits.

The entire P.52 retained localization and P.16 conditional removal are used only where their original physical calibration, finite smears, selected collar and analytical halo hypotheses hold. At each fixed placement the full and retained localized responses then have identical limits, so the above estimates transport to the surviving localized response. This is a first quantitative physical-time upper bound on that response under these source hypotheses, but says nothing about a positive gap. The same construction gives the actual near-static decrement mass <=(1-exp(-s m))*mu([0,1]) for 0<Delta<=m; shrinking m does not prove absence of any fixed positive interval.

## P.229 — localized quadratic curvature negative control

The existing slab §23.2 low-momentum Gaussian retained obstruction concerns transverse linear tests. In the continuum free linearized comparator take d_G independent real Maxwell components A^b with their transverse equal-time covariance, normalized so the nonzero spatial Fourier modes have time covariance exp(-|k|t)/(2|k|) times the transverse projector. Let f be a real C_c^infty spatial smear with nonzero integral. Put X_b(t)=int f(x) F^b_12(t,x) dx, F^b_12=partial_1 A^b_2-partial_2 A^b_1. This kills longitudinal modes and is invariant under linearized abelian gauge transformations. Its single-component covariance is
    C_f(t)=int_R3 |fhat(k)|^2 (k_1^2+k_2^2)/(2|k|) exp(-|k|t) dk/(2pi)^3.
The spatial curl vector is perpendicular to k, so no gauge-dependent longitudinal contribution remains. In radial energy coordinates E=|k| the positive density is
    r_f(E)=E^3/(2(2pi)^3) int_S2 (omega_1^2+omega_2^2)|fhat(E omega)|^2 dOmega.
By continuity at zero, r_f(E)~c_f E^3 with c_f=|fhat(0)|^2/(6pi^2)>0. In particular the finite smeared variance exists by rapid Fourier decay, and r_f is strictly positive on a sufficiently small interval (0,epsilon).

Use the centered quadratic mark B(t)=sum_b (X_b(t)^2-E X_b(t)^2). This is localized in the compact spatial support of f and invariant under global adjoint colour rotations as well as linearized gauge shifts. Wick pairing and independent colours give
    C_B(t)=2 d_G C_f(t)^2.
The spectral density is 2 d_G (r_f*r_f)(E), positive arbitrarily close to zero and asymptotic to 2 d_G c_f^2 E^7/140 (integral of u^3(E-u)^3 from zero to E). The reference is finite, the variance is strictly positive, and no static atom is needed. Its shifted time difference at positive shift s is asymptotic to
    2 d_G c_f^2 (8! / 140) s t^(-9).
This follows by the Laplace integral with the additional factor (1-exp(-s E))~s E; bounded density and rapid decay justify dominated rescaling or splitting at a fixed small energy. Thus it is summable and far below the universal O(1/t) bound, yet not bounded by any B exp(-m t) for m>0. This is the free continuum linearized comparator, not a claim that the full nonabelian Wilson mark equals a square of separately smeared curvature; full local gauge covariance there needs its actual parallel transports. Not a counterexample to interacting YM or an assertion of convergence of the actual coarse nonlinear theory to the free model in the infrared.

The consequence is a precise obstruction: positivity, separated normalization, localization, whitening of relative variables, removal of static modes, nonzero scalar variance and even fast polynomial decay do not force a common positive rate. Any successful interacting proof must suppress the positive low-energy quadratic sector itself; a uniform perturbative approximation to this gapless comparator down to arbitrarily low physical momenta cannot prove the gap. The test distinguishes gauge-fixed linear obstruction from a colour-singlet observable of the linearized model. It gives no numerical lower bound on the interacting deformation without an actual source correspondence.

## P.230 — verification, source scope and remaining producer

[Exact checker](../../scripts/check_ym_coherent_response_tail.py) locally executed 18259 assertions PASS using Fraction/SymPy under 90s cap, blob f1c307901c423a15fe5d2e44bf9c03b9322f1a7e. Tests periodic positivity, monotonicity, telescoping, sharp scalar cap, rational complex quadratic forms and mixed CS, extremizing near-static atoms, symbolic convolution/Laplace power. [Visual generator](../../scripts/visualize_ym_coherent_response_tail.py), blob cdeed07af067c498f0cff3d1f1b95b4f3f27f356, rendered and inspected; density E^7 exp(-E)/7! is an illustrative positive spectral model with the free quadratic infrared power, not a measured Wilson spectrum nor the exact density for general compact f. [Agda rational telescope](../../DASHI/Physics/YangMills/YMClayCoherentResponseTailExact.agda) source written, kernel pending, no postulates added. No continuous Wilson integration, independent analytical verification or CI. Preserve both Clay flags false.

The original selected donor existence and nontriviality claims at reviewed scope are already distinguished in P.18.4 and the external intake; native same-source identification and acceptance remain separate. The committee's public October assessment (https://github.com/yang-mills-group/YM) expressly does not prove a mass gap; latest official Clay problem page still lists the problem as unsolved (https://www.claymath.org/millennium/yang-mills-the-maths-gap/). No external gap theorem imported. Next physical producer: an interacting uniform suppression of compact positive subgap bands via the actual renormalized retained mixed-source/odd physical interaction, or equivalent common positive physical-time exponent. P.226–228 now provide a baseline in the actual calibrated reference form, not this nonperturbative exponential improvement. Physical-scale contraction, all-group calibrated native correspondence/noncollapse and independent analytic/formal verification remain open.
