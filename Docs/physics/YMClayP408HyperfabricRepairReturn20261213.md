# TG102 — source-validated hyperfabric repairs and physical-clock coherent return

13 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry #1589 baa449f11769571dd8e6e812c61316ae957a9b19, including the concurrent TG101 EG1–12. User explicitly requested constructive cross-project geometry rather than another purity obstruction.

## Owners and provenance

Read [LILA binary fibre implementation](https://github.com/chboishabba/LeechTransformer/blob/32ca8a22f1508ba3a2e24e6c3b577fcc21b26a44/models/x369_binary_hyperfabric.py), [persistent full compatible loss relation](https://github.com/chboishabba/LeechTransformer/blob/32ca8a22f1508ba3a2e24e6c3b577fcc21b26a44/docs/X369_NATIVE_CORPUS_RUNBOOK_20261213.md), [PNP productive constituent transport](https://github.com/chboishabba/dashi_agda/blob/36a25c1f5bda811e29453c0d1261ed75bfed6813/Docs/proofs/PNPProductiveConstituentTransport20261213.md), [dashiRTX retained transport](https://github.com/chboishabba/dashiRTX/blob/a397085986777994c8373b568f8028d4f6a525a9/native/TRANSPORT_PROOF.md) and its operator_chart.rs, and the actual [typed pants gluing](../../DASHI/Reasoning/TypedHyperfabricPantsGluingBridgeExact.agda) and [local fibre](../../DASHI/Reasoning/LocalFibreHyperfabricExact.agda) owners. These supply the operation/reconstruction, guarded attachment, coherent return and seam-compatibility patterns, not a previously proved YM mass gap or typed cross-prover import. Original Leech-LILA Anatolii Kornienko, DOI 10.5281/zenodo.18784424. Classical conditional variance, finite Walsh/character transforms, harmonic extension, Schur complement, spectral calculus retain their ordinary mathematical provenance. Wilson, Confinement of quarks, Phys. Rev. D 10 (1974) 2445, DOI 10.1103/PhysRevD.10.2445; original Balaban and distinct reviewed donor provenance unchanged. SU2 single-link conditional law also standard Creutz, Phys. Rev. D 21 (1980) 2308. New results below are DASHI source-specific repair/return deductions. Consume TG21–22, TG68, TG70 and TG101 without treating the finite-period endpoint reveal as a stationary transfer.

## HR1 — source-preserving angular repair within the original fibre

For a nonaliased interior SU2 spatial link q fix the full original exterior, including the adjacent temporal links. Its conditional density relative to Haar is proportional to exp(beta q·S) with S the four spatial and two temporal unit staples. If S != 0 put n=S/|S| and z=n^-1 q. For any unit quaternion g define

    R_g(q)=n g (n^-1 q) g^-1.

This is a Haar-preserving bijection on the same complete exterior fibre, with q·S unchanged exactly; the inverse is R_(g^-1). It need not preserve the six individual plaquette traces. In particular g in {1,i,j,k} induces the Klein four group of action-preserving involutions, with exact four-channel Walsh inversion and Parseval on that orbit. At S=0 choose any unit n for the chart; the conditional density is constant. Fixed coordinate axes are auxiliary, not gauge-invariant labels. Full conjugation averaging is the conditional projection onto Re z, since it is transitive on each imaginary sphere. The two endpoints of the radial interval are null. With t=beta|S| the radial law on c=Re z is proportional to sqrt(1-c^2) exp(t c) dc. Thus no oriented state is deleted without keeping its residual: if F is the complete exterior, R=F join c, then

    ||f-E[f|F]||² = ||f-E[f|R]||² + ||E[f|R]-E[f|F]||².

The first norm equals half the conditional Haar-g averaged squared repair difference. The second is the exact radial variance. An equal-action angular repair is not a physical Hamiltonian time step. For a colour of links with no shared incident face, all these conditional repair laws factor after fixing the actual exterior; the product signed transform acts on the whole colour, without assuming arbitrary colours commute. This implements PNP's source-preserving operation on the actual Wilson stalk, rather than choosing arbitrary raw link swaps. It is not the TG101 conditional endpoint prediction difference: an exterior-dependent repair can change the endpoint likelihood and cannot be inserted into EG11 as a fixed-endpoint symmetry.

## HR2 — literal time-loss payment and a certified single-fibre compression

At a fixed finite spatial cutoff take the Perron ground state psi of the original positive gauge-integrated Wilson transfer K, normalize its eigenvalue to one, and form its stationary reversible Markov operator T=psi^-1 K psi. Use the actual raw slice Haar lift, restricting physical functions to gauge invariants. In a finite open stationary history the endpoint psi factors depend only on the external slices; lifting temporal holonomies leaves all original Wilson factors. Condition on the full exterior of an interior link as in HR1. Work on mean-zero physical L², not on a thermal excited-pair relative-energy band.

At integer b>=1 set A=I-T^(2b). For any f,

    <f,Af> = sum_(k=0)^(b-1) E Var(T^k f(X0) | X_-1).

Indeed the k-th summand is ||T^k f||²-||T^(k+1) f||² by the Markov property. Replacing the conditioning field by the complete exterior of a chosen link or nonincident colour, including X_-1, decreases the variance. Consequently the time sum pays both HR1 residual components for the actual evolved f, and permits averaging over any deterministic finite colour cover (not summing as if independent). At b a fixed in physical units this identity has the actual physical clock and no frozen independent thermal Markov approximation.

Let B be the retained spatial slice with one raw link removed, and P=E[.|B] on the stationary slice. P preserves gauge invariants since the original law and the retained-coordinate sigma field are gauge-invariant as a field. With B fixed let nu_s be the spatial-only conditional density exp(beta q·S_s) normalized relative to Haar, S_s the four spatial staples. Each complete conditional p_omega(q) has ratio to nu_s between exp(-4 beta) and exp(4 beta): its two additional temporal staples have dot product with q between -2 and 2. The marginal p_B is their actual mixture, not nu_s; the same ratio bounds hold for it. Hence p_omega >= r p_B, r=exp(-8 beta). By minimizing squared deviation over constants, Var_pomega(f) >= r Var_pB(f). The k=0 summand proves on the original carrier

    A >= r (I-P),  Q A Q >= r Q, Q=I-P.                  (HR2)

The second inequality is on the residual Hilbert space. It does not require a spectral gap of the full physical transfer. This pays an actual single-link pivot at finite cutoff. The microscopic coefficient need not remain positive in the continuum limit, and repeating HR2 on a Schur-compressed action without a fresh guard is invalid.

## HR3 — regular fibre comparison with a cutoff-independent local coefficient

This strengthens the crude exponent for a regular aligned fibre, without assuming a typical exterior under a marked tilt. Use one known spatial staple s1(B) as centre and R0>=1. Write G for the event all six exterior staples are within R0/sqrt(beta) of s1, and C for the cap of q within the same radius. For beta>=4 R0², |S|>=3 and |n-s1|<=2 R0/sqrt(beta). The elementary S³ Haar cap estimates give c(1+t)^(-3/2)e^t <= Z(t) <= C(1+t)^(-3/2)e^t for t>=0: integrate polar angle with measure proportional to sin²(theta) dtheta, bounding the small-angle Gaussian and its complement. Therefore all conditional densities have supremum <=C beta^(3/2); on G, every q in C has p_omega(q)>=c beta^(3/2) exp(-27 R0²), since beta|S|<=6 beta and |q-n|<=3 R0/sqrt(beta). The marginal mixture p_B has the same upper bound. In particular on G and C, p_omega>=c_R p_B for c_R>0 depending on R0 only. Apply the variance minimization on C, with m_B=p_B(C) and g_B=Pr(G|B). This proves

    <f,Af> >= c_R E_B[g_B m_B Var_(p_B|C) f].            (HR3)

Empty caps are assigned zero variance contribution. For bounded |f|<=M, the two-draw identity also gives

    <f,Af> >= c_R [||Q f||² - 2 M²(Pr(G^c)+2 Pr(q notin C))].

Indeed restrict the pair to C², multiply by g_B, and bound the omitted squared differences by 4 M²; g_B m_B >= g_B m_B². This is a local regular coercivity estimate on the actual non-Abelian fibre, with an explicit exceptional norm payment. If the original joint exponential plaquette moment is available uniformly in the stationary period limit, the two exceptional probabilities have O(exp(-c R0²)) bounds: a bad staple separation forces one of the incident deficits >R0²/(8 beta) by the triangle inequality, and q outside the cap forces d1>R0²/(2 beta). No such stationary transfer of a periodic-only estimate is asserted here. Even with those moment bounds, arbitrary normalized slow states need their own weighted exceptional payment; one cannot silently divide a cap error by the late witness. No physical uniform lower bound on the full retained block follows.

## HR4 — exact coherent return with its physical metric

For any admitted orthogonal retained chart P on the SAME vacuum-centered stationary physical Hilbert space write

    A = [ C  B ; B*  D ],   D>=r I_Q.

Here C=PAP, B=PAQ, D=QAQ; in this display B denotes the off-diagonal operator, not the sigma field. HR2 supplies such a block for one actual link. For 0<=eta<r put

    S_eta = C-eta I_P-B(D-eta I_Q)^(-1)B*.

Completing the square for f=x+y (x=P f, y=Q f) gives the exact form

    <f,(A-eta I)f> = <x,S_eta x>
        + ||(D-eta I)^(1/2)[y+(D-eta I)^(-1)B*x]||².

Thus A>=eta I iff S_eta>=0. The return term must be subtracted before checking the retained energy. In the unshifted harmonic chart y0=-D^-1 B*x, its physical norm is

    ||x+y0||²=<x,M0 x>,  M0=I_P+B D^-2 B*.

This is the missing metric in a value-only residual elimination. Indeed exact resolvent subtraction gives

    S_eta=S_0-eta M_eta,
    M_eta=I_P+B D^-1(D-eta I)^(-1)B*,
    M0 <= M_eta <= [r/(r-eta)] M0.

Functional calculus on D proves the two bounds. In particular if the actual retained energetic form obeys S_0>=gamma M0 with gamma>0, then A>=eta I at eta=gamma r/(gamma+r). This is a quantitative receiver for the existing direct stationary P.408 route, not a new compulsory terminal theorem. At fixed physical tau=2ba, a common eta>0 gives H_a>=-log(1-eta)/tau above the vacuum by spectral calculus. Carry that uniform bound through the original same-source dense reconstruction/ordered limits; do not infer a uniform finite-period BC5 ratio for arbitrary excited-excited transitions. The shift-dependent square-completion can recurse on compatible retained charts at the same eta, with each new pivot checked on the actual compressed form; no claim that local unshifted bounds survive arbitrary gluing.

This is dashiRTX coherent return with the physical norm included. LILA's shared/oriented chart and PNP's guarded attachment provide actual local operators, not just metaphor. A slow mode cannot disappear in a valid elimination: it survives in the retained shifted form or a failing pivot. Next attack the retained neutral S_eta on physical spatial blocks, preserving the exact seam and its metric, with HR3 paying regular local residuals and the existing TG88 witness-relative rough budget at its admitted scope. Do not add purity, Schur, or arbitrary-chart elimination as a compulsory Clay gate. Direct original P.408 or signed BC5 remains the selected producer; actual common eta or delta is still OPEN. A/C, group/source correspondence and independent/kernel acceptance unchanged.

## Tests and boundary

Local Python/SymPy checker [check_ym_repair_return.py](../../scripts/check_ym_repair_return.py), 17,558 exact assertions PASS. Rational SU2 staples, conjugation involutions and plaquette-changing equal-action repairs, signed Walsh reconstruction/Parseval, finite non-Abelian Q8 conditional-law mixtures and variance comparison, shifted noncommuting rational Schur algebra, reversible-chain time telescoping and conditional variance controls. These are finite checks of the identities, not equilibrium Wilson integration, proof of HR3's analytic Haar estimates, an actual multiscale physical margin or a native/Agda/Lean kernel receipt. Lean scalar identities source-written only. No CI/master mutation. Both Clay flags false.
