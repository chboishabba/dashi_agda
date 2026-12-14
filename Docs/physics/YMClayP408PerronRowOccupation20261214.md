# TG154 — local virial row producer and single-copy excitation occupation

14 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry #1589 cf8aea58e92c2210c5d40e371db411db9999b211, 782 commits, mergeable at inspection. Reuse [TG152 MV1–4](YMClayP408MidpointVirial20261214.md), [TG153 PR1–5](YMClayP408MixedPerronResponse20261214.md), [TG120 TI1–6](YMClayP408ThermalLinkInnovation20261214.md), [TG106 PF1–2](YMClayP408PerronFlux20261213.md), [TG151 IC1–5](YMClayP408HyperfabricIncidentCurrent20261214.md), [P.57 relative staple](YMClayTerminalRelativeStapleContactProjection20261208.md), [P.62 collective Hodge](YMClayTerminalCollectiveHodgeLift20261208.md), [P.63 physical separator](YMClayTerminalPhysicalSeparatorResidual20261208.md), and [original UV moment §§3,9, rectangular extension](YMClayTerminalAllGroupUniformMarkedUV20261204.md). Original indexed hyperfabric #1291, consumer-relative and same-source owners retained. Standard differentiation under compact integral, Haar integration by parts, Perron transform, conditional covariance, operator row norms and spectral calculus are prior mathematics. Wilson DOI 10.1103/PhysRevD.10.2445; Lüscher DOI 10.1007/BF01614090. New source-specific application: the complete mixed virial insertion is a literal one-step marked Wilson kernel with a local derivative-free-in-Perron force producer; its conditional mean and innovation are exactly TG153's vacuum and excitation terms. Combine TI3 with PR4 on the original periodic near-static band, retaining the four missing powers in the occupation. Not another generic hyperfabric definition or a required new gap criterion. Preserve original JMD, donor, meta-introspector and reviewer attribution.

## RO1. Complete local source, with both magnetic halves and the original gauge frames

At the same finite-cutoff original Wilson transfer as MV1 and PR1, use Haar on the raw spatial links and the lifted temporal frame theta. Write K(x,y)=int k(x,y,theta) dtheta, where k includes the two spatial magnetic half-weights, the electric plaquettes, and the same transfer normalization as K. Its restriction to the physical invariant space is the original transfer. Keep l,r>=1, L=l+r+2 and Z=Tr K^(2L). For real smooth invariant slice mark h write H_h=Hess h and D_h=grad* H_h grad/beta², the Haar divergence form (grad*=-div_Haar). All x derivatives use the same bi-invariant metric as MV1 and hold y,theta fixed.

With S(x) the sum of normalized spatial real plaquette traces and u(x,y,theta) the gradient in x of the actual electric trace sum, define

    L_x=grad_x log k/beta=s(x)/2+u(x,y,theta), s=grad S,
    J_x=grad_x L_x=Hess S(x)/2+grad_x u.

The x half-action must be included here, unlike the normalized PF1 row derivative where it cancels. The y half and overall scalar normalization have zero x derivative. Define the literal one-row mark

    G_h(x,y,theta)=H_h[L_x,L_x]
             + [(div H_h) dot L_x+H_h:J_x]/beta.           (RO1)

The product rule yields Hess_x k/k=beta J_x+beta² L_x tensor L_x, so the actual signed marked kernel satisfies

    K_G(x,y)=int k(x,y,theta) G_h(x,y,theta) dtheta
            =-D_h K(x,y).                                  (RO2)

No derivative of the Perron state or log of a separately normalized generated law occurs. Differentiation through the compact finite integral is justified at fixed cutoff by smoothness. D_h preserves gauge-invariant functions since h and the metric are invariant. On smooth kernels D_h is symmetric in Haar, not necessarily nonnegative. Apply RO2 before composition (or integration by parts in the original middle Haar integral). The entire negative mixed term in MV1 is exactly

    -K^(l+1) D_h K^(r+1) = K^(l+1) K_G K^r
                         = K^l K_G* K^(r+1).             (RO3)

It has the original total length and closing-arc normalization sqrt(Z). The adjoint orientation is necessary: K_G need not be self-adjoint. The equality holds with unequal pads too; use actual positive powers and smooth kernels. The two-row centered insertion K K_G=K_G* K is symmetric. This is a calculation of the entire mixed exterior term separately, not an approximation or a replacement of the total acceleration by G_h. Keep every other MV1 potential and exact correction term, with its original sign, before squaring. The effect of RO3 is to acquire the complete mixed term on a literal original local row, bypassing separate estimates of vacuum derivatives and mixed excitation for computing its reflected Gram.

For a fixed beta-rescaled smooth loop deficit with bounded simple filling, derivatives of h through order three are O(beta) on the fixed dependency stencil. H_h and div H_h are zero outside this local derivative support. Each L_x component is a finite sum of trace gradients, bounded by C times the square root of the corresponding plaquette deficits (use Re trace of a skew generator and subtract the identity from the unitary product). J_x is bounded on the fixed stencil by the compact trace Hessian and incidence. On the actual original periodic OR admitted stationary UV moment calendar, ||L_x on this support||_(2p)<=C_p beta^(-1/2) for fixed p>=1. Consequently

    ||G_h||_p <= C_p,    ||G_h||_infinity <= C beta           (RO4)

for beta>=1. Indeed H_h quadratic term costs beta times the local squared L_x norm, div H_h term costs at most a constant times L_x, and H_h:J_x/beta costs a constant. No relative late norm, uniform physically calibrated growing-smear estimate or all-group continuum theorem follows. Constants are local and representation-dependent. The original periodic UV moment applies directly to G_h in its actual one-row insertion, unlike an artificial row drawn at a periodic pin with stationary Perron weights.

For signed linear combinations of translated fixed loop stencils RO1–3 are linear in h. Reuse P.57/P.63's original conditional product and contact calculus: at an independent raw link set with complement Q, centered terms G_j-Q G_j with disjoint selected dependencies are conditionally orthogonal. Since the actual stencils have bounded overlap, conditional Cauchy and 2|alpha_i alpha_j|<=|alpha_i|²+|alpha_j|² together with RO4 give ||(I-Q) sum alpha_j G_j||²<=C sum |alpha_j|², for the selected fixed-stencil family. A raw fixed-physical separator with disjoint complete marked cell dependency sets transports each separated reflected pairing exactly to its actual generated means, by P.274–275. Retain the adjoint orientation of the reflected row and condition coincident products jointly. The induced separator means interact; neither their covariance nor the whole signed off-site Gram is bounded by this contact estimate. No new product property of the generated marginal.

## RO2. Backward interpretation of the existing Perron force and excitation

Let U f=psi f, T=U* K U, pi0=psi² dm on the same finite-volume physical space. Retain the original periodic trace whenever it is used. In the stationary normalized one-row law with weights k(x,y,theta)psi(y)/psi(x), RO2 implies

    W_h=-E_row[G_h|x],
    T_G f=E_row[G_h f(y)|x]=U* K_G U f=-(R_h+W_h)T f,
    C_h f=Cov_row(G_h,f(y))=T_G f+W_h T f=-R_h T f.       (RO5)

The first equality follows from K psi=psi and RO2, or by differentiating that equation twice and expanding Hess psi/psi as the row mean of beta J_x+beta² L_x tensor L_x. This recovers PR1's W_h=-div_Haar(H_h grad psi)/(beta² psi) without evaluating psi derivatives. Covariance in RO5 is linear in f with real G_h; use absolute squares for complex tests. C_h 1=0. The same local source is therefore the ground-state conditional force AND the corresponding centered excitation. RO4 plus conditional Jensen gives ||W_h||_(L^p(pi0))<=C_p on the admitted stationary law. This is not a uniform bound for W_h under the periodic slice marginal.

With S_0=(I-T²)^(1/2), conditional Cauchy also gives
    ||C_h f||² <= esssup_x Var_row(G_h) ||S_0 f||².
This is an auxiliary bound using a pointwise conditional variance (not an annealed Lp bound). The stronger two-sided PR4 remains the owner for T R_h T. In particular T T_G=T_G* T=-T W_h T - S_0 B_h S_0 exactly. No split estimation required for RO3. In the stationary triple the past and future rows are conditionally independent given x, with one row reversed into the same orientation. Therefore for two such local real marks the covariance of the corresponding W_h(x),W_k(x) is exactly the connected two-row pairing of G_h(x,y_plus,theta_plus) and G_k(x,y_minus,theta_minus). This evaluates their coherent stationary Gram from local marked row sources; it is NOT a periodic-to-stationary order identification. RO3 directly gives the correct periodic insertion without adding stationary row leaves or a second partition. Keep all mixed force/correction terms when building the actual physical BC5 comparison.

## RO3. Single-copy periodic occupation for the near-static excitation component

Use PR4 T R_h T=S_0 B_h S_0, ||B_h||<=c_h, with B_h self-adjoint, and spectral eigenvalues lambda_i>0 (injective physical transfer), E_i=-log(lambda_i)/a. For fixed physical nu>=0 let N_nu be the HS orthogonal entry projection onto |E_i-E_j|<=nu, INCLUDING equal-energy pairs since the excitation term individually need not vanish there. Put v=exp(-a nu), delta(E)=1-exp(-2aE), and omega_i=lambda_i^(2L)/Z, the single original full-period occupation. Order each pair by E_i<=E_j, breaking ties consistently by index. Let m_i(nu)=sum_(j: i precedes or equals j, E_i<=E_j<=E_i+nu) |(B_h)_ij|² <=c_h². This keeps the actual row norm and no spectral multiplicity estimate. On the ordered band,

    lambda_i^(2l) lambda_j^(2r) <=lambda_i^(2(l+r)),
    delta(E_j)<=delta(E_i+nu).

The same bound applies to reversed orientations even if pads differ. Counting diagonal entries at most twice is harmless. Therefore

    ||N_nu(T^l S_0 B_h S_0 T^r)||_HS²/Z
       <=2 sum_i omega_i exp(4a E_i) delta(E_i) delta(E_i+nu) m_i(nu)
       <=2 c_h² E_omega[exp(4a E) delta(E) delta(E+nu)].  (RO6)

This extends the original TI3 single-copy occupation estimate to the mixed excitation-gradient insertion, rather than using an unweighted spectral dimension or the product of two shorter trace factors. The factor exp(4aE) MUST be retained: PR4 uses two powers of T, whereas the full period has L=l+r+2. For any E0>=0,

    RHS <=2 c_h² [
         exp(4a E0) delta(E0) delta(E0+nu) Pr_omega(E<=E0)
         + E_omega[exp(4a E) 1_(E>E0)] ].                 (RO7)

All sums finite at fixed cutoff since the original relevant positive shorter trace power 2L-4 is trace class on the compact finite spatial system. This is an original weighted occupation, not normalization by that shorter partition. The low absolute band has explicit O(a² E0(E0+nu)) before multiplication by c_h². The high weighted occupation is not bounded uniformly. No unweighted thermal-tail substitution allowed. If c_h is calibrated or extensive it must be paid in the actual mark synthesis, and after multiplying by b^4 the bound need not be small relative to D. RO6 is not an estimate of the entire signed acceleration.

For comparison the complete acceleration operator A_h^bare=[T,[T,M_h]] where M_h is the unchanged multiplication by h in the Perron representation. On the same band its entry is (lambda_i-lambda_j)² h_ij. The same ordered-row argument, now with TWO extra eigenvalue powers in A_h^bare, proves

    ||N_nu(T^l A_h^bare T^r)||_HS²/Z
       <=2 (1-v)^4 sum_i omega_i
          sum_(ordered j within band) |h_ij|²
       <=2 (1-v)^4 ||h||_infinity².                        (RO8)

This is the acceleration version of TI3's scalar contrast counting, not a gap lower bound. It applies to the COMPLETE combined force. In particular at exact equal energies the full combined acceleration vanishes but RO6's excitation piece may be nonzero and must cancel with the other pieces. Write F_h for the sum of all other unpadded MV1 terms, so A_h^bare=F_h-T R_h T. RO8 bounds their difference on the near band, not either term individually; no sign of their cross Gram is supplied. Do not impose vanishing of R_h on equal-energy excited pairs. The exact relative contrast vs V is already LA1/TB2; keep the original late normalized denominator and avoid substituting RO8's absolute cap for it.

## RO4. Remaining physical payment

RO1–5 evaluate the entire mixed virial term on the actual local hyperfabric row, with inherited fixed-stencil moments, and identify its ground-state conditional force and excitation innovation without requiring separate Perron derivatives. RO6–8 sharpen the original periodic occupation accounting and expose the near-static cancellation of complete signed terms. They do not bound the common physical acceleration from below relative to the original velocity. The next genuine forward task is the signed separated covariance of the complete local row/other force/correction sources after the actual physical separator projection, with relative late normalization, or directly prove original P.408. No new compulsory row, occupation or stationary gap criterion. A0.1, A0.2/C1, conditional B1/B3, G1, H04–06, V01–04 and TG141's 60-row whole-proof crosswalk unchanged. Both Clay flags false.

## Verification

Locally executed OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 timeout 90s python /mnt/data/check_ym_perron_row_occupation.py: 20,988 exact rational assertions PASS. Executed Git blob 8343a821f40334eff17f26c3f19c3700b01576bd matches remote checker. 160 positive finite incoming log-derivative jet fixtures, 24 reversible four-state row identities with indefinite divergence-like forms, conditional covariance/Cauchy, adjoint orientation, and 450 six-state unequal/equal pad and near-band occupation fixtures including equal-energy cancellations and high-tail split. These test finite algebra, not actual continuous Wilson field derivatives/integration, inherited UV theorem admission, or the uniform physical estimate. No Lean/Agda executable on local PATH, no kernel replay, independent acceptance, manual CI, subagents or master mutation.
