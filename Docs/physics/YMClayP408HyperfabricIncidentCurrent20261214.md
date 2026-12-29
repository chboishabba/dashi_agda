# TG151 — incident-link signed currents and exact paired conditional means

14 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry #1589 2d140c41b13f80dae13e35f4f593e50d3623056e (769 commits, mergeable at inspection). Reuse [TG150 HS1–4](YMClayP408HyperfabricLocalSwap20261214.md), [TG146 EO1–3](YMClayP408TemporalEndpointOrbit20261214.md), [TG147 GP1–4](YMClayP408GELUProductParity20261214.md), [TG149](YMClayP408MarkedSwapQuotient20261214.md), [TG97–99 and TG71](YMClayP408RetainedBridgeAmplification20261210.md), [BA24–29](YMClayP408FullSpatialBidi20261210.md), [CTW1–2](YMClayP408GeneratedCollectiveTransport20261214.md), [TG101 EG11–12](YMClayP408EndpointSwapPurity20261213.md), [UV §§3,9 and rectangular extension](YMClayTerminalAllGroupUniformMarkedUV20261204.md), and the original RecursiveRadixHypervoxel, CoarseObservableFactorisationBidiExact and indexed residual cube #1291 owners. Wilson DOI 10.1103/PhysRevD.10.2445; Lüscher DOI 10.1007/BF01614090. Classical Walsh characters, product differentiation, compact Haar conditional means/log-partition Hessian, Bessel asymptotics (DLMF 10.40), conditional expectation and bounded-incidence covariance estimates. Existing geometric GELU parity is an analogy/donor for product-of-odd-response bookkeeping, not an inserted activation. The new DASHI specialization is incident-degree allocation of the actual EO2 loop parity, its common local action-ratio current, exact two-link conditional integration and contact-localized coherent transport. No new hyperfabric carrier or independent generic gap criterion. Preserve JMD, donor, meta-introspector and reviewer attribution.

## IC1. Pay the coherent mark without swapping its full support

Use TG145's original l,r>=1, L=l+r+2 and period 2L. Work on raw Wilson history with temporal frames retained and x,z,y as in HS1. For any finite real signed linear combination of simple spatial loops (distinct links in each loop) on a common slice, use EO2's exact multilinear expansion h(x_sigma)=sum_I h_I chi_I(sigma), h(y_sigma)=sum_I (-1)^|I| h_I chi_I(sigma). The total coefficient h_I is the signed sum of contributions from all constituent loops. It is invariant under the corresponding change of reference orientation once multiplied by chi_I; no choice of ordering of noncommuting factors is changed. Define

    r^o_e = sum_(I contains e, |I| odd) h_I chi_I / |I|,
    r^a_e = 2 sum_(I contains e, |I| positive even) h_I chi_I / |I|.

These are the literal incident allocations of the uniform-bit number operator inverse on nonconstant characters. Each term is counted exactly |I| times. Equivalently compute locally from the ordered loop products; a simple four-loop has odd degrees 1,3 and a six-loop has odd degrees 1,3,5. Include shared links from ALL loops before squaring. No 2^(full volume) enumeration is used by this formula. The exact raw velocity and acceleration are

    v_h = (h(x)-h(y))/2 = sum_e r^o_e,
    a_h = h(x)+h(y)-2h(z) = a_0 + sum_e r^a_e,
    a_0 = 2(h_empty-h(z)).                                  (IC1)

Here a_0 is invariant under every central swap. Unlike a conditional mean in EO2, h(z) is still the actual raw mark. Both formulations agree after outer prediction. A bounded repeated-link loop still has a Walsh expansion modulo two but need not have the linear single-link dual used below, so do not promote IC2–4 to arbitrary path marks by analogy.

## IC2. Actual signed local response, no absolute macroscopic cut cost

For the single aligned swap S_e of HS1, each r_e is odd; R=(p,q) is fixed. On the common original periodic law mu, pairing an involution orbit under its true action weights gives for any such r_e

    E_mu[r_e | R] = E_mu[r_e tau_e | R],
    tau_e = tanh(Delta_e/2), Delta_e=S(S_e U)-S(U).

Proof: on the symmetric mixture of mu and S_e mu the even part of r_e vanishes, r_e tau_e is invariant, and both measures give that invariant product the same integral, also after conditioning on R. No assumption of Gibbs invariance. Thus both physical conditional readouts are

    V_h=E_mu[sum_e J^o_e | R],
    A_h=E_mu[a_0+sum_e J^a_e | R], J_e=r_e tau_e.             (IC2)

Their entire cross Gram at the original late pins is preserved exactly, with no comparison to unpadded ell. Signed terms are added before squaring. The identity is not a bound obtained by multiplying separate HS3 losses.

For a simple-loop inventory use d_e=(rho(x_e)-rho(y_e))/2 in the common middle frame and the normalized real matrix inner product. Each incident r_e has the form <d_e,F_e> with F_e independent of the two chosen link variables, computed by the remaining mean/difference factors in the ordered loop (use adjoints for inverse traversal). Let S_x,S_y be the two full sums of six oriented staples in that frame, excluding no spatial or exterior temporal term. Their common central-middle link z_e contribution cancels in S_x-S_y. At fixed complement the two single-link terms in the original log weight are beta<x_e,S_x>+beta<y_e,S_y>. The exact action difference is

    Delta_e/2 = beta<d_e,S_x-S_y>.

Writing k(t)=tanh(t)/t with k(0)=1 yields

    J_e = beta k(beta<d_e,S_x-S_y>)
              <d_e,F_e><d_e,S_x-S_y>.                       (IC3)

This is a genuine local product of two odd geometric responses, even under the specified individual swap; 0<k<=1. The susceptibility/force product is SIGNED; no positivity of the sum is inferred. Separate even and odd duals F^a,F^o use the SAME actual action and local likelihood.

## IC3. Integrate the local nonlinearity exactly on the original history

Let Y_e denote the complete complement of the two spatial links x_e,y_e in the raw history, including temporal frames, z and R. No original plaquette contains both selected links: their central times are separated by two and nonaliased. Hence the two actual conditional laws factor at fixed Y_e. They have their own Haar-normalized weights exp(<B_x,rho(g)>), exp(<B_y,rho(g)>), B_x=beta S_x, B_y=beta S_y. This does NOT say the link fields or different exteriors are independent. Let f(B)=log int_G exp(<B,rho(g)>) dg and M(B)=grad f(B). Then E_mu[d_e|Y_e]=(M(B_x)-M(B_y))/2. Since F_e is Y_e-measurable, and Y_e is fixed by the selected swap, pairing at fixed complement gives

    E_mu[J_e|Y_e] = E_mu[r_e|Y_e] = j_e
       = <F_e,M(B_x)-M(B_y)>/2
       = (beta/2) <F_e, H_e (S_x-S_y)>,
    H_e = int_0^1 Hess f(B_y+t(B_x-B_y)) dt.                 (IC4)

This is the same actual one-link log-partition Hessian already owned by TG71/BA26–29, not a new thermodynamic susceptibility. It is positive semidefinite and bounded above by I in the normalized real matrix metric (rho(g) has norm one, so Var <u,rho(g)> <= ||u||²). The bilinear form with two different duals is not necessarily positive. Full even acceleration retains a_0. By the tower property IC2 holds with j in place of J; every original outer prediction and signed Gram at every admitted padding is identical, because conditioning Y_e includes the actual pins. No diagonal counterfactual source, inverse partition, or removal of a moving suffix is presumed. For a simple plaquette sum one can simultaneously compute selected link responses on one nonincident colour; for six-loop or wider marks check the literal coefficient dependencies first. The single-link identity needs no colour grouping.

In defining SU(2) use unit quaternions. The old exact Bessel mean M(B)=m(||B||) B/||B||, m=I_2/I_1, has Hessian eigenvalues m(t)/t and m'(t), with continuous t=0 limit. Both are <= C/(1+t), by their fixed compact range bounds and large-t expansions already used by BA28. On the actual complete original history, if S_x has staples q_i, then ||S_x-6z_e||² <= 168 sum_(p incident to x_e) s_p: each ||q_i-z_e||² <= 4(s_i+s_c), with s_c the actual central electric deficit to z_e. The same holds at y_e. Thus the event (which is Y_e-measurable) ||S_x-6z_e||,||S_y-6z_e|| <= 3 forces every field on the segment in IC4 to have norm >=3 beta. The original all-set moment yields probability <= C exp(-c beta) for its complement by the displayed deterministic estimate and fixed incident count. On the good event ||H_e|| <= C/beta, so |j_e| <= C ||F_e|| ||S_x-S_y||; on the complement use ||M(B_x)-M(B_y)||<=2. Also E||S_x-S_y||^p <= C_p beta^(-p/2) by the same original incident deficits (beta>=1, p fixed). These are local estimates in the actual periodic law, not a moment premise on independently sampled diagonal or interpolated Wilson exteriors. They do not supply the late physical denominator or a sign for the coherent response.

## IC4. Coherent synthesis: pay the contact correction without a volume-square cost

For a fixed simple loop with a bounded original plaquette filling (the two squares and their enclosing six-loop are examples), take the original beta-rescaled real trace; constants do not change incident currents. For a Walsh coefficient with >=2 d factors, normalized trace Cauchy and the operator norm bound <=1 on all remaining m,d factors bound its magnitude by the product of the normalized Frobenius norms of two d's. This is <= a fixed sum of their squared relative chords. For exactly one d at e, replace all other m factors by the corresponding actual x factors, telescoping the product. The error is bounded by a fixed sum of products ||d_e|| ||d_f||. The remaining literal one-replacement trace is <d_e,S_loop,x>, with ||S_loop,x-x_e||²=2s_loop,x and <d_e,x_e>=||d_e||² (both endpoints unit). Hence it is bounded by C(s_loop,x+sum ||d_f||²). The same reasoning for inverse traversal uses adjoints and the same real normalized metric. A bounded filling bounds s_loop,x by C times the sum of its original fine plaquette deficits via transported product telescoping; central chord ||d_f||² is bounded by the two central temporal deficits. Thus for each incident response on a fixed stencil

    |r_e| <= C sum_(p in fixed original dependency blanket) X_p.

For a signed loop sum, apply this to each constituent with its actual absolute coefficient only when bounding LOCAL moments; do not separate the full squared signed current. UV all-set moments give uniform fixed-order Lp bounds for r_e and j_e by conditional Jensen. For the invariant part a_0 the hybrid loop trace deficit is bounded by the original x loop deficit plus the same relative-chord sum, and the middle mark uses its literal filling; the trace constants cancel. This gives the analogous local Lp bound there. General G holds for the admitted faithful normalized representation and bounded fillings; no statement about a physically renormalized extensive word follows from a fixed stencil.

Write J_h=sum_e j^o_e (integrated local current) and residual zeta_h=v_h-J_h=sum_e(r^o_e-E[r^o_e|Y_e]). Each summand is conditionally centered on the complement of its two actual links. J_h is a local function of the full original history, including temporal frames and the adjacent exterior rows, not a function of an independently drawn exterior. For two original local marks h,k,

    Cov(v_h,v_k)-Cov(J_h,J_k)
       = E[zeta_h v_k]+E[J_h zeta_k].                       (IC5)

The equality uses equal means of each original/generated mark. The first term is zero if v_k avoids every selected pair of h, and the second if J_h avoids every selected pair of k. For translated fixed local loops both hold outside a bounded original space-time stencil; in particular center time separation >=4 in both cyclic directions suffices since swapped links are at t+-1 and integrated currents use at most t+-2. The same proof covers the acceleration current including a_0, and mixed entries. Each surviving matrix entry is bounded by a constant on the inherited normalized local moment admission. Bounded incidence and the row/column sum bound therefore give an O(1) operator norm for the DIFFERENCE of the complete raw/generated contact covariance matrices, independently of space-time volume. For deterministic signed coefficients alpha the contact difference costs at most C ||alpha||_2²; at separated time slices it is exactly zero, even for extensive sums of these stencils. This is the application of CTW's contact principle to the actual incident velocity/acceleration current, not a newly invented hyperfabric theorem. No sign of the contact difference for overlapping stencils is asserted, and no bound for either complete covariance matrix by itself. Calibration of continuum composite words remains separate.

## IC5. Backward scale guard and remaining physical work

The physical BC5/LA1 denominator and both actual outer-projected norms are unchanged by IC4. Consequently on a hypothetical slow witness the exact signed projected current for V must carry (1-epsilon/12)D/b² while the combined projected a_0 plus even current has square at most epsilon D/b⁴. This is a joint statement in the original late reflected measure pi. IC4 evaluates the actual local forward response, without union-support action cost, and IC5 identifies only the contact difference, not the long-range retained interaction. The signed off-site projected current Gram including the invariant a_0 and moving exterior is the remaining physical payment on this route, or use direct original P.408.

Do not use a uniform positive fraction of raw ell as the missing physical result. For the positive two-state transfer with eigenvalues 1, lambda in (0,1), symmetric eigenvectors, sign mark h and equal pads l=r, L=2l+2, write Z=1+lambda^(2L). Direct trace algebra gives ell=(1-lambda²)(1-lambda^(2L-2))/(2Z) and ||V||²=(1-lambda²)² 2lambda^(2l)/(4Z). Their ratio tends to infinity for fixed lambda even though the transfer is gapped. This is a scale obstruction for a proof using an unpadded upper bound, not a Wilson counterexample. The earlier TG97 signed noncommuting control, TG145 mixed-mark counterexample and TB2 slow-band guard remain. Do not multiply local contractions or infer a gap from the positive Hessian. No new mandatory local, quotient or composite-field gap theorem. B2/L5, A0.1, A0.2/C1, conditional B1/B3, G1, H04–06 and V01–04 unchanged at TG141 scope. Both Clay flags false.

## Verification

Actual local container execution OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 timeout 90s python /mnt/data/check_ym_hyperfabric_incident_current.py: 18,554 new exact rational/group assertions PASS, plus 11,837 TG150 assertions via its existing geometry helper. Executed Git blob 2735f1d689ec77b7f628ffb6b01e0443188cae37 matches remote readback; TG150 helper blob d3b80bc91f492c12b2120c2226c927ab87c177f8. Eight seeded Q8 histories, 128 central orientations each, signed two-square and enclosing six-loop synthesis, actual arbitrary temporal frames, complete weighted incident odd/even current and two-endpoint-link conditional sums over 64 configurations per chosen link, field difference sign and binary raw/padded guard. Finite exact conditional/group algebra only; no continuous Haar integration, proof of inherited UV moment hypotheses or uniform late physical estimate. Analytical IC3–4 continuous estimates not independently numerically certified. No Lean/Agda executable on local PATH, no CI, subagents, master mutation or kernel acceptance.
