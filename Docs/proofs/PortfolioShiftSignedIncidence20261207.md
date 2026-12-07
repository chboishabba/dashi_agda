# Portfolio original-source shift and signed-incidence refinement

7 December 2026 — Johl Brown / DASHI, agent-assisted. Classical Schur alternants, interpolation, zero counting, conditional variance, Haar integration by parts, Bochner and Cauchy–Schwarz retain their original attribution. This is ordinary proof text plus exact finite controls, not kernel or Clay acceptance.

## 1. RH: shift-dependent sparse dimension on the literal reciprocal moments

Recover the actual [119-node source](https://github.com/chboishabba/dashi_agda/blob/4a13daf23b6cb3f75e3f8f20a0239d99d3ef3868/Docs/roadmaps/ClaySixAngularHankel119DenseVariance20261207.md), including its Platt–Trudgian verification height T=3e12, HSW count estimate, Schur alternant comparison and high atom bounds r=T^-2, e=5/T. Keep the same zero multiset, multiplicities, and low form L_j. For ANY d disjoint admitted positive ordinate intervals below T, let A_i,B_i bound the inverse-square atoms, A=min A_i>r, M_i=prod_(k!=i)(B_k+r)/dist([A_i,B_i],[A_k,B_k]). For every nonzero real polynomial P with at most d monomials, generalized interpolation and weighted Cauchy give

    |Q_j(P)-L_j(P)| <= e r^(j-1) sum_i M_i²/A_i^j * L_j(P)
                      <= C_d (r/A)^(j-1) L_j(P),
    C_d=e sum_i M_i²/A_i.

The original interpolation determinant is nonzero on the distinct positive atoms; L_j(P)>0. Thus strict positivity holds for ALL exponent sets of size <=d once C_d(r/A)^(j-1)<1. This is a dimension/shift trade-off, NOT an unshifted arbitrary-dimensional result. d is limited by the available distinct admitted positive intervals; do not quantify d beyond finite verification. The existing 119 certificate covers all j>=1 with c<5/8.

### Explicit 1000-dimensional certificate for j>=934

Take intervals (1000+64i,1048+64i] for i=0,...,999, within [1000,65000]. Each contains an actual zero: the exact HSW argument in the 119 source applies uniformly for t>=1000, width48. Gap between consecutive ordinate intervals is16. Each is below the verified height, hence atom positive. A_i>=65000^-2, B_i<=10^-6, and by derivative 2/x^3 and the ordinate gap, every pair of inverse-square intervals has distance >=32/65000^3. Consequently B_k+r<11/10^7, each interpolation factor <10^7, M_i<10^(7*999), e<10^-11, and 1/A_i<10^10. Thus C_1000<10^13988 and r/A<10^-15. At j>=934 the relative error is <10^(13988-15*933)=10^-7. Therefore the literal shifted reciprocal Hankel matrix is strictly positive on every principal set of <=1000 nonnegative exponents, without restricting their spacing, for j>=934. In particular Q_j(P)>(1-10^-7)L_j(P). The threshold is deliberately conservative, not claimed optimal. Published inputs are not independently recomputed; an actual off-axis atom can still evade this restricted family. The unshifted/all-shift arbitrary dimension and independent high-zero exclusion remain open.

## 2. YM: signed dense marks, conditional variance on the incidence-visible subspace

Use the SAME actual compact-group weak-coupling, faithful normalized trace representation, bounded nonaliased stencil and original colour conditional product law of [six-lane §6](https://github.com/chboishabba/dashi_agda/blob/4a13daf23b6cb3f75e3f8f20a0239d99d3ef3868/Docs/roadmaps/ClaySixAngularHankel119DenseVariance20261207.md). No new actor or independent-mark assumption. For deterministic real weights w_p (marks with eliminated legs), define unsigned incidence B_ep=1 if e touches p, W_e=(Bw)_e and A_e=(B|w|)_e. At a selected colour, condition on all other links W. Mark f_e is the actual sum of signed deficits touching e. By faithful bi-invariant trace normalization the Laplacian at the identity plaquette is the SAME positive scalar k_G for either orientation; actual chord error yields |E Delta_e f_e-k_G W_e|<=C beta^-1/2 A_e. Conditional Haar integration by parts and original E||grad S||²<=C beta give E||grad f_e||² >= c beta^-1 (|W_e|-C' beta^-1/2 A_e)_+². The actual gradient upper <=C A_e²/beta, Hessian upper <=C A_e and conditional integrated Bochner give E|L_e f_e|²<=C A_e². Apply the existing divergence-variance comparison and the conditional product law at this colour, then choose the maximal deterministic colour lower bound (at most eight colours). With d_e=(|W_e|-C' beta^-1/2 A_e)_+ and zero term when A_e=0:

    beta² E Var(sum w_p f_p | q) >= c sum_e d_e^4/A_e²
      >= c (sum_e d_e²)^2 / sum_e A_e².

The second inequality is weighted Cauchy, with the zero vector handled separately. Since |W_e|<=d_e+C' beta^-1/2 A_e, ||d||>= (||Bw||-C' beta^-1/2||B|w|||)_+. B has uniformly bounded row and column degree, hence ||B|w|||<=C_stencil ||w||. Therefore

    beta² E Var(sum w_p f_p |q)
      >= c (||Bw||-C'' beta^-1/2 ||w||)_+^4 / ||w||²

for nonzero w. If a specified family or subspace obeys ||Bw||>=s||w|| with s>0 uniform in volume, then for sufficiently large beta it has conditional Gram lower bound c_s||w||², including SIGNED dense windows. The coarser same-sign theorem follows from ||Bw||²>=||w||². This is not a lower bound on ker B; e.g. two columns identical and w=(1,-1) have zero incidence despite a nonzero coefficient vector. The original distinct plaquette observables may still have nonzero variance, requiring finer signed chord/score geometry. Neither the unconditional full-variance upper bound, P35 ultrasoft inverse coupling, full physical margin, nor actor visibility follows. No continuous integration executed.

## 3. NS, BSD, Hodge and resource source recovery

The same six-lane source proves literal opposite-helicity near-antipodal gain |M_pq|<=C|k|/max(|p|,|q|)||u_p||||u_q||, leading to actual distant cutoff L h^(5/4) and J_mask<=C E0²/(nu L^4), by reversing the dyadic sum before the energy/dissipation payment. Keep coherent fold cross terms, actual R568 normalization, narrow/strongly-separated masks; remaining core has min>h^sigma, max<=Lh^(5/4), |p dot q|>h^delta. Not a continuation proof. BSD original selected 234446.a1 cusp source has V_lambda<=4e6 exp(450lambda²), hence explicit convergent missing-moment enclosure, not exact arithmetic central cancellation. Hodge original omega tensor square det(A^T q B)/det q is orientation-even; no orientation-bearing Chow producer is obtained. Physical GR Hessian/accessible constraints, Hilbert GNS/OS/Stone, localized DHR sectors and physical matter masses remain separate.

Latest [PNP extremal-bit owner](https://github.com/chboishabba/dashi_agda/commit/9ba1e71a33f2804a5f079335b8712c14326d1336) routes a factor on the actual masked support to the least live bit for increasing pivot order and greatest live bit for decreasing order, otherwise uses the previous full rank scan. Earliest pivot is exact by monotonicity; empty live support stays retained. Independent reverse, original source and witness/negative replay are preserved. Local exact routing control is not a full policy replay, bit-time theorem or C/H/S closure. Default policy and original budget refusal remain owner responsibilities.

## 4. Other original owners and next cut

#1547 4733536e corrects a weighted forward/adjoint mismatch and same-clock native receiver capture; full original GR receiver/stability acceptance remains. #1579 99659349, #1580 07cda3bb: original Chevalley chart and joint phase action, not an authentic Monster VOA or physical intertwiners. #1582 d2e46d0c and #1581 d1e7ad3f: moving-input/pointed residuals and weighted refinement, not physical PDE realization. #1560 c0639c85 and #1576 723c632e retain typed history and conductor operators; no general cost, physical spectrum or native Fourier acceptance. #1546 a5fd020c original fast GMP and Bishop source acceptance distinct. #1536 a6c7d9b1/#1444 ae7fc107 already own conditional published UV producers; original same-source W3 and IR rate remain.

Exact integer reference: scripts/check_portfolio_shift_signed_incidence_20261207.js, {"intervals":1000,"shiftExponentUpper":-7,"signed":7203,"nulls":54,"routing":125248}. Controls certify the displayed coarse arithmetic, signed weighted Cauchy and finite routing only. No independent zero census, continuous Wilson measure, PDE trajectory, formal kernel, CI, GPU, universal Clay endpoint or publication rendering.