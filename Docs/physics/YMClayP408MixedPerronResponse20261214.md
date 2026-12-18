# TG153 — exact Perron force split and two-sided mixed excitation loss

14 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry #1589 7da6d625b49366eba0879b6b2cf5e9a717d8bc4b, 776 commits, mergeable at inspection. Reuse [TG152 MV1–4](YMClayP408MidpointVirial20261214.md), [TG151 IC1–5](YMClayP408HyperfabricIncidentCurrent20261214.md), [TG106 PF1–2 and TG108](YMClayP408PerronFlux20261213.md), [P.57 relative staple](YMClayTerminalRelativeStapleContactProjection20261208.md), [P.62 collective Hodge](YMClayTerminalCollectiveHodgeLift20261208.md), [P.63 physical separator](YMClayTerminalPhysicalSeparatorResidual20261208.md), [TG111 ZW1–3](YMClayP408ZeroWallScore20261213.md), TG143 TB2 and original indexed hyperfabric #1291. Classical ground-state transform, compact Haar integration by parts, score covariance/Fisher information, bounded bilinear form factorization and Schatten Hölder are prior mathematics. Wilson DOI 10.1103/PhysRevD.10.2445 and Lüscher DOI 10.1007/BF01614090. New source-specific deduction: apply the normalized PF1 row derivative to BOTH sides of TG152's literal mixed exterior insertion, separating the actual ground-state force exactly and obtaining the padded excitation form with two loss factors. No new generic hyperfabric or compulsory spectral receiver. Retain original JMD, donor, meta-introspector and reviewer attribution.

## PR1. Separate the actual ground-state force without changing the periodic law

At finite spatial volume and cutoff use the original positive transfer K normalized to Perron eigenvalue 1 and its positive smooth L2-normalized invariant ground state psi (on the admitted gauge-invariant carrier). Set pi0=psi² dm, U f=psi f and T=U* K U. This is the exact unitary representation of K on L2(pi0); T is the reversible Markov transfer and 0<=T<=I. Using this representation of the periodic trace is NOT replacing the periodic law with a stationary expectation. The stationary probability enters only as the exact Hilbert metric for the conjugation and row derivative. Keep L=l+r+2, Z=Tr T^(2L) and actual pads as in MV1.

For a real smooth invariant slice mark h, H_h=Hess h and g0=grad log psi. MV1's mixed exterior contribution -E0 H_h[a,c] has Haar kernel
    -K^(l+1) (grad* H_h grad / beta²) K^(r+1)/sqrt(Z)
in its padded HS normalization. Indeed multiply the conditional expectation by K^L(p,q)/sqrt(Z); the product of the two kernel gradients, with H_h at z, is integrated in Haar z. The divergence operator is interpreted in its symmetric smooth form; the positive pads smooth its inputs. This identity uses exactly the two original kernels, not two independent pin draws.

At fixed cutoff, for smooth f,g, expand grad(psi f)=psi(grad f+f g0) and integrate the mixed terms once in pi0:
    U* (grad* H_h grad/beta²) U = R_h + W_h,
    R_h = grad_pi0* H_h grad/beta²,
    W_h = [H_h[g0,g0]-div_pi0(H_h g0)]/beta²
        = -div_Haar(H_h grad psi)/(beta² psi).              (PR1)
W_h is multiplication. The last equality uses div_pi0 V=div_Haar V+2 g0 dot V and the product rule. For complex f,g use conjugation on the first factor. All smooth invariant test functions retain the same gauge metric as MV1. In particular R_h annihilates the constant vector on both sides. For matrix elements of the original mixed insertion with either state equal to the Perron vacuum, W_h supplies the ENTIRE response. W_h includes actual vacuum derivatives; it is not a bare classical force or assumed small. The minus sign of the mixed term in MV1 applies to BOTH pieces. Other MV1 forces and exact MV3 corrections remain.

## PR2. Two-sided weighted bound using the existing actual PF1 row

At fixed x the positive normalized row of T is the literal temporal gauge lifted kernel times the future spatial half and psi(y), divided by its own integral. For a smooth scalar f the derivative of this normalized integral is
    grad_x T f = Cov_row(s_x,f(y)), s_x=grad_x log k(x,y,temporal frames).
The x magnetic half cancels from normalization; do not differentiate the Perron factor in the numerator as if it were an additional x-dependent score. This is PF1 before its test-field integration by parts. The raw electric score per spatial link e satisfies |s_e|<=C_G beta for the fixed compact faithful representation and normalized metric, uniformly in exterior, volume and gauge frames. Keep the frames inside the covariance. Define I(x)=Cov_row(s_x), V_f(x)=Var_row(f(y)) (absolute square for complex f). Conditional Cauchy gives
    |grad_e T f|² <= C_G² beta² V_f(x),
    int V_f d pi0 = ||f||²-||T f||² = ||S f||²,
    S=(Iop-T²)^(1/2).                                      (PR2)
More generally grad T f lies in the range of the positive finite tangent Fisher matrix I(x) and ||I(x)^(dagger/2) grad T f||²<=V_f(x). This is the optimal pointwise covariance metric, with pseudoinverse zero on nullspace. It follows by scalar Cauchy in every tangent direction and optimizing over directions. No uniform lower bound for I, no independent stationary row mixing, and no upper bound on the total unweighted gradient on a growing volume inferred.

For one beta-rescaled fixed simple loop with bounded dependency set I_h, H_h has support on the corresponding link blocks and ||H_h||op<=C_h beta by compactness and finite derivative inventory (including mixed link derivatives). Use PR2 on I_h and integrate Cauchy:
    |<T f,R_h T g>_pi0|
       <= c_h ||S f|| ||S g||,                            (PR3)
where c_h<=C_G,h beta for a fixed loop. For a deterministic signed sum of translates of a fixed finite loop inventory with coefficients alpha, this gives c_h<=C_G beta sum_j |alpha_j|; it is a local operator-form bound, not a volume-uniform calibrated smear bound. The potentially sharper exact constant beta^(-2) ess sup_x ||I(x)^(1/2) H_h(x) I(x)^(1/2)|| follows from the Fisher version of PR2. For a fixed local support, the bound uses only the score covariance compressed to that support, whose norm is at most C_G beta² |I_h|. On a growing support the full signed Fisher sandwich may be smaller but is not estimated here. The absolute value is necessary because H_h can be indefinite.

By PR3, the symmetric bilinear form on ran S defines a bounded self-adjoint operator B_h on its closure, extended by zero on ker S, with ||B_h||<=c_h. Thus exactly as a bounded form,
    T R_h T = S B_h S.                                     (PR4)
No inverse of T or small spectral denominator is needed. This is a specific two-sided extension of PF1, not an assumed comparison of the auxiliary Hodge spectrum to the physical H. The original late padded excitation insertion is therefore
    T^l S B_h S T^r /sqrt(Z).
It has zero matrix elements whenever either state is the Perron vacuum, at ALL original pads, even before the thermal/continuum limits. PR4 applies also to complexified tests by the Hermitian form and covariance inequality. The ground-state force and the remainder are not each required to be small or to have favourable cross Gram signs.

## PR3. Actual padded quantitative budget and the remaining relative comparison

For any spectral projections P,Q commuting with T and contained in actual admitted finite-cutoff spectral ranges, use X=T^l S P, Y=T^r S Q. Schatten Hölder gives
    ||P T^l S B_h S T^r Q||_HS²/Z
      <= c_h²/Z min{
         Tr(P T^(2l) S²) ||Q T^(2r) S²||op,
         ||P T^(2l) S²||op Tr(Q T^(2r) S²),
         [Tr(P T^(4l) S^4) Tr(Q T^(4r) S^4)]^(1/2)
      }.                                                   (PR5)
The first two follow from the HS-operator norm product bound; the last from the Schatten 4, infinity, 4 bound. Keep the actual finite periodic Z; there is no stationary limit, independent normalization of spectral blocks or volume-free estimate for these trace factors. When both projections lie in 0<=H_a<=E_* with T=exp(-a H_a), each squared loss is at most delta_*=1-exp(-2aE_*)<=2aE_*; the bound has an explicit delta_*² factor with the remaining padded spectral occupation. In the exactly vacuum-to-excitation block the contribution is identically zero. This controls the mixed excitation part of MV1 quantitatively on the actual padded operator, as opposed to an estimate on raw local midpoint variance. It does not control the full acceleration alone.

Backward: the BC5/TB2 slow witness is a small *ratio* contrast between two spectral indices. This does not imply small absolute energies on both sides or vacuum occupation of one side. Even lambda_i=lambda_j<1 can have nonzero excitation loss while their original first and second commutator multipliers vanish. Do not identify delta_* with the ratio contrast, assume vacuum dominance in the ordered limit, or drop the cross terms between W_h, R_h, magnetic force and exact MV3 corrections. On the genuine low absolute band, the actual relative estimate against sqrt(D)/b² would still require control of the normalized occupation factors and c_h at the calibrated smear scale. On other blocks use the original ratio-band/late-tail machinery with its guards, not PR5 as an absolute-energy substitute.

The next forward physical calculation is the vacuum-force and signed excitation/force cross Gram, with the exact local correction and the actual separator means of P.63. PR1–5 separate an exactly absent sector and give a genuine two-sided physical loss factor for the remaining mixed gradient term; they do NOT establish the uniform common BC5 acceleration floor. Direct P.408 remains equally sufficient. P.57/P.62–63 contact, Hodge and retained/detail transport are existing owners, not reopened. A0.1, A0.2/C1, conditional B1/B3, G1, H04–06, V01–04 and 60-row TG141 ledger unchanged. Both Clay flags false.

## Verification

Local container OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 timeout 90s python /mnt/data/check_ym_mixed_perron_response.py: 11,146 exact rational/Laurent assertions PASS. Executed git blob 0b09972e1b6e1829f198f370498d66fd64db7d30 matches the remote checker. 120 positive trigonometric ground-state fixtures and exact periodic Laurent integration-by-parts split, twelve nonuniform reversible positive four-state row-score algebra fixtures with indefinite Hessian matrices and exact bilinear loss controls, and 58 absolute-versus-ratio spectral controls. The finite row scores are synthetic and not derivatives of continuous Wilson kernels; the PF1 derivative and compact score cap are analytical. No continuous Wilson integration, uniform physical estimate, kernel replay, independent acceptance, CI, subagents or master mutation. Lean/Agda absent on local PATH.
