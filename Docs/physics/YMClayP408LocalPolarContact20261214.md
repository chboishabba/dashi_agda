# TG166 — Local electric commutator and bounded padded contacts

14 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry [#1589 at e8d10b5b8](https://github.com/chboishabba/dashi_agda/commit/e8d10b5b83fbcdc75cbcfc8cd750d1b5cdcf3223). Continue [TG165 MC1–7](YMClayP408ModularScore20261214.md), [TG164 §7](YMClayP408WallFrequency20261214.md), [TG155 RF1–4](YMClayP408MixedRowThermalFold20261214.md) and [TG143 TB2](YMClayP408TerminalBandCut20261214.md). [Roadmap](../roadmaps/YMClayTerminalWholeSystemReverseSolve20261208.md#tg166--local-polar-contact).

**Result.** For the defining SU(2) action the electric part of TG165's skew contact generator is bounded by a sum of local commutator norms, independently of the absolute energy cutoff. Both parts of the actual padded mark contact admit a same-period estimate with no absolute-energy moment, earlier-period trace, or eigenvalue multiplicity. Its cost can still grow with volume and coupling and is absolute in the mark norm. A fixed-mark test shows why the relative normalization matters.

![Electric and magnetic filters, and a positive four-state transfer with a growing derivative](figures/YMLocalPolarContact.svg)

## 1. Compute the electric commutator before estimating the energy

Keep the original TG165 nonaliased finite lattice and its physical invariant Haar space, K=M C M, M=exp(−β B/2), B the sum of spatial deficits, D₀=C^(1/2)M=U K^(1/2), L=−log K, J=β ∂β log C and P=U* J U. Here D₀ is a polar factor, distinct from the contrast mass D. Put

    A = M⁻¹ [J,M²] M⁻¹ = M⁻¹ J M − M J M⁻¹.

This is skew. Its bounded extension is established below. Since J commutes with C, conjugating [J,D₀D₀*] by U gives

    [P,K] = √K A √K.                                               (1)

This calculation only needs entries on eigenvectors of K. Indeed U maps any positive eigenvector to the range of C^(1/2), where J is defined by factorial decay at finite volume. The same argument applies to finite linear combinations. The operators M and M⁻¹ are bounded at fixed cutoff. No bounded inverse of K or C is used.

For h_i=−log λ_i, ω=h_i−h_j, (λ_j−λ_i)/√(λ_i λ_j)=2 sinh(ω/2). With G and e from MC2 this yields

    ω P_ij = G(ω) A_ij,      (Q_el)_ij = e(ω) G(ω) A_ij.           (2)

At ω=0 equation (1) forces A_ij=0 even inside a degenerate block. The formula therefore holds without dividing at resonance. Both filters are positive Fourier averages of modular conjugations by MC2, of masses 1 and 1/24. In particular

    ||[L,P]|| ≤ ||A||,         ||Q_el|| ≤ ||A||/24.                (3)

The first statement means bounded extension of the commutator form on the finite spectral span. The second gives a bounded skew operator. P itself can still be unbounded. Equation (2) removes the absolute energy cost only from the indicated commutators.

## 2. Local Wilson bound in the untruncated character expansion

Write J as the sum of link multipliers J_l. In the spin j/2 sector of one link the eigenvalue is

    p_j = j + β(r_(j+1)−r_1),    r_n=I_(n+1)(β)/I_n(β).

This follows by [the Bessel recurrence](https://dlmf.nist.gov/10.29). By [TG55](YMClayP408RetainedBridgeAmplification20261210.md) the multiplier is increasing in j(j+2). The decreasing tilt in [BA20](YMClayP408FullSpatialBidi20261210.md) gives r_(n+1)≤r_n. Hence 0≤p_(j+1)−p_j≤1, uniformly in β.

For link l let X_l be the sum of the four incident normalized spatial real traces, so ||X_l||≤4. Each plaquette uses l once. With the remaining links fixed the SU(2) fundamental tensor rule takes spin j/2 only to (j±1)/2, also for reversed links. Thus [J_l,X_l] on finite link harmonics is the sum of a raising and a lowering block shift, each of norm ≤4 by orthogonality of the outputs and the unit multiplier increment. It extends with norm ≤8. Multiplication by X_l preserves the generator domain by closure on this core. The exponential series has the same property by the bounded first commutator and its power rule.

All factors independent of l commute through J_l and cancel in A_l. Exactly

    A_l = exp(−β X_l/2) J_l exp(β X_l/2)
        − exp(β X_l/2) J_l exp(−β X_l/2).

For n≥1 the n-fold commutator has norm ≤8^n by the first bound and ||ad X_l||≤8. The odd terms alone survive, giving ||A_l||≤2 sinh(4β). This estimate uses the original incident faces, with no full-volume inverse density. Gauge invariance of the link Casimir and the plaquette traces allows restriction to the physical subspace. For m spatial links, ||A||≤2m sinh(4β). The exponential dependence on β is a real limitation of this bound. The operator A_l is local; modular filtering need not preserve that support.

For the marked density X of MC5, (3) and the product rule give directly

    |Tr(XX* [L,Q_el])|/D ≤ 2 ||Q_el|| √r/b ≤ ||A|| √r/(12b),     (4)

where r=E/D and the trace means pairing Q_el with the transferred trace-class commutator as in MC6. This alternative to the weighted MC8 estimate requires no absolute energy input. It wins one inverse power of b, compared with two for the energy-weighted estimate. It does not pay the bulk S.

## 3. Order the original energy pair before summing the contact

Use an original bounded Hermitian slice mark H independent of the differentiated parameter. Use the literal positive integer pads u,v, even b and N=2(u+v+2b). For the magnetic contact put T=β B, or T=B_w in the spatial-only derivative with Q_el=0. One can subtract a scalar from T and from H, since q(0)=0 and the identity commutes with Q. Use the centered norms below. The magnetic multiplier is

    q(t) = ½ coth(t/2) − 1/t,   q(0)=0,   Q_mag,ij=q(h_i−h_j) T_ij.

We have |q|≤1/2 and |q'|≤1/12. For the latter differentiate the MC2 series 2 Σ_(n≥1) t/(t²+4π²n²), whose derivative terms are bounded by 2/(4π²n²). No bounded Schur multiplier is inferred from bounded scalar entries.

Fix a row i and restrict output columns to h_j≥h_i. For t=h_j−h_i define

    w_X(t)=exp(−(p+b/2)t)(1−exp(−bt)),
    w_Y(t)=exp(−pt)(1−exp(−bt))²,

where p=v in this orientation and p=u after transposition. These are the exact magnitudes left in the first and second BC5 contrasts after extracting λ_i^(N/2)/√Z. Let W_i denote either diagonal weight, zero elsewhere. Set α=p+b/2 for X and α=p for Y. In Q_mag W_i freeze the right energy at h_i. The frozen matrix is q(L−h_i) T W_i. The difference is exactly

    −∫₀^∞ q'(L−h_i−s) T 1_{L≥h_i+s} W_i ds.                      (5)

Entrywise this is the fundamental theorem of calculus. The integrand is bounded by ||T|| exp(−αs)/12, giving an operator bound ||T||/(12α) for the remainder, first on finite compressions and then by the same dominated integral on the full space. For the other product the i-th row of Q_mag has norm at most ||T||/2. Hence for C_H=[Q,H] the weighted row obeys

    ||(C_H)_(i,·) W_i||₂ ≤ ||H|| [(1+1/(12α)) ||T|| + ||A||/12].

Indeed the two electric products use (3), the first magnetic product uses the single row, and the second uses (5). This also identifies the leading magnetic row as the negative i-th row of

    [T q(L−h_i) H + H q(L−h_i) T] W_i,

up to ||H|| ||T||/(12α). The plus sign comes from oddness of q. Do not subtract the two ordered products as though their high intermediate energies canceled.

Define τ_i=λ_i^N/Z and c(α)=(1+1/(12α)) ||T|| + ||A||/12. Summing the two orientations with precisely τ_i and using Hermiticity gives

    ||X_c||² ≤ ||H||² [c(u+b/2)²+c(v+b/2)²],
    ||Y_c||² ≤ ||H||² [c(u)²+c(v)²].                              (6)

Equal energies contribute zero. The same inequalities on any pair set with min(h_i,h_j)≥h_* gain the factor Σ_{h_i≥h_*} τ_i. This follows before the row sum, not from a changed period. The proof supplies the actual padded products by the MC3 limit, without asserting a bounded naked Q_mag. For complex H use the adjoint on the reversed orientation. No assertion about changing paths or mark calibration.

For X_c or Y_c an additional upper bound follows on |ω|≤ν by retaining the factor (1−exp(−bν)) or its square throughout the row estimate, including under the integral. In particular the squared near-band costs have the corresponding second and fourth powers. These bounds are independent of absolute energy even for thermally occupied pairs. They do not require the TG164 tails for this contact calculation.

## 4. Test the actual ratio, including the opposite direction

The contact contribution alone satisfies

    |dot r_c| ≤ 2 (√r ||Y_c|| + r ||X_c||)/√D.                   (7)

This uses the complete signed contrasts and works without MC7's earlier-reference assumption. Take the minimum with MC6 when its variance bound is available. The remaining denominator is essential to this route.

Consider four site states with orthonormal columns
v₀=(1,1,1,1)/2, v₁=(1,1,−1,−1)/2, v₂=(0,0,1,−1)/√2, v₃=(1,−1,0,0)/√2 in V. Fix H=diag(1,−1,0,0), B=I+H. In column coordinates put a=(e₀+e₁)/√2, w=a/2+e₂ and R₀=e₃wᵀ−w e₃ᵀ. For even b tending to infinity set

    δ=b⁻², ε=b⁻⁴, h=(0,δ,2δ,1), W=V exp(ε R₀),
    K=W diag(exp(−h)) Wᵀ,   K_s=exp(−s B/2) K exp(−s B/2).

K is positive definite and strictly positive entrywise for large b. Before rotation the cross-pair entries are (1−exp(−δ))/4, the last pair entry is (1+exp(−δ)−2exp(−2δ))/4 and the first pair entry tends to (1−exp(−1))/2. The rotation perturbs entries by O(ε). Take u=v=b. This is a fixed-mark positive transfer control, not a four-dimensional Wilson sequence.

At ε=0 the mark in column coordinates is a e₃ᵀ+e₃ aᵀ. Its first variation on the three low coordinates is a wᵀ+w aᵀ, so H₀₁,H₀₂,H₁₂ have leading coefficients ε times (1/2,1/√2,1/√2). Fast pairs are exponentially suppressed. In the order 01,02,12, after removing 2 ε²/(Z b²) the three unordered D weights tend to (1/4,2,1/2), and b² f tends to (1,4,1). Since Z tends to 3,

    b¹⁰ D → 11/6,      b² r → 35/11.

For the contact alone [Q_mag,H]₀₁ tends to −q(1) and its 02 and 12 entries tend to zero. Therefore by differentiating the three squared amplitudes

    b⁻² ∂_s r_contact → (96/121) q(1).

For the **full** derivative, simple-eigenvalue differentiation of K_s gives h_i'=B_ii and a moving-basis mark derivative [Q_full,H], with off-diagonal Q_full,ij=(q(ω)+1/ω) B_ij and zero diagonal. This follows from K'_{ij}=−(λ_i+λ_j) B_ij/2 divided by λ_j−λ_i for the eigenvector motion, with the opposite sign for transport of the mark. The low-low block of Q_full is O(ε/δ), so its product with the low mark block is o(1). The fast intermediate state replaces q(1) by q(1)+1 in the 01 result. Low energy derivatives differ by O(ε), hence f' is O(ε) there and the log-weight derivatives after common normalization are O(ε/δ+bε). Fast contributions remain exponentially small even after differentiation. Thus

    b⁻² ∂_s r → (96/121) [q(1)+1].

The bulk reinforces the contact in this example. Bounded source and mark, even [B,H]=0 and small r with positive pads, cannot alone pay a uniform ratio derivative. This family varies K with b, and supplies neither a slow witness in one fixed theory nor evidence against a Yang–Mills gap.

## 5. Pay the intermediate-state filter by an original one-step increment

The high intermediate state in §4 suggests keeping q(L−h_i) in the row estimate. For any real bounded multiplication O=o with the actual N-step periodic law define

    Δ_O = ½ E[(o(x₁)−o(x₀))²]
        = Tr(K^N O²−K^(N−1) O K O)/Z.

No average with respect to a Perron-only law is used. Group each unordered pair with h_i<h_k and t=h_k−h_i. Its contribution to Δ_O is τ_i(1−exp(−t))(1−exp(−(N−1)t)) |O_ik|². The weighted sum of squared filtered rows

    J_O = Σ_i τ_i ||〈i| O q(L−h_i)||²

has corresponding contribution τ_i(1+exp(−Nt)) q(t)² |O_ik|². Equal-energy pairs contribute zero to both. Since |q(t)|≤min(t/12,1/2)≤(1−exp(−t)) for t≥0 (split at 1), we obtain J_O≤2Δ_O for N≥2. In particular, for any cutoff d>0 the total weighted unfiltered upward mass at h_k≥h_i+d is bounded by Δ_O/[(1−exp(−d))(1−exp(−(N−1)d))]. The comparison uses reverse transitions even when estimating just the upward part.

Apply the triangle inequality in the weighted row space to the two **ordered** leading products from (5). Their cost for either orientation is bounded together by

    Γ = ||H|| √(2Δ_T) + ||T|| √(2Δ_H).

Thus each oriented magnetic cost c(α)||H|| in (6) can instead use

    Γ + ||H|| ||T||/(12α)                                     (8)

before adding the electric term. More precisely retain the lesser of this and the original magnetic bound. For |ω|≤ν multiply (8) by the same first or second power of 1−exp(−bν) as in §3. This calculation is for the whole contact on the original law. A restricted initial occupation does not automatically multiply Γ. The two Δ costs involve all intermediate pairs; no assumption that spectral projections commute with local multiplication was made.

For instance on the admitted [all-set UV calendar](YMClayTerminalAllGroupUniformMarkedUV20261204.md), O=Σ_p c_p(1−Re Tr P_p/2) for spatial plaquettes has √Δ_O≤√2 Σ_p |c_p| ||1−Re Tr P_p/2||₂≤C Σ_p |c_p|/β by the fixed plaquette exponential moment and stationarity. Its supremum is at most 2 Σ_p |c_p|. For two such marks with bounded absolute coefficient sums this gives O(1/β+1/b) for the spatial-only X contact, independently of thermal energy multiplicity. A β-scaled score, growing coefficient sums, a general calibrated mark or a division by √D must be accounted for explicitly. The four-state test evades this small increment regime: H has order-one transitions from the low to the fast state.

## 6. A matching Wilson order and the cost of a collective estimate

For O=Σ c_p s(P_p) on distinct spatial faces at one slice, take the same sum at the next slice. Apply the signed [P.205 Ward probes](YMClayTerminalSignedPlaquetteSusceptibility20261207.md) to their difference, with probe coefficients c and −c on the two slices. Their diagonal pairing with β times the difference is at least 2c₀ ||c||₂² at sufficiently large β, while (205.1) bounds the squared probe norm by 2C₀ ||c||₂². Cauchy therefore gives Δ_O≥c₁ ||c||₂²/β². The upper bound in §5 gives Var(O)≤C₁ ||c||₁²/β² by the same moment argument. These are estimates on the original periodic calendar, with no assumption of independent faces.

For any d>0, the part of Δ_O with 0<t<d is ≤d Var(O), by the pair formula with the scalar mean removed. Thus for nonzero c, choosing d=c₁ ||c||₂²/(2C₁ ||c||₁²) forces

    Σ_{h_k−h_i≥d} τ_i |O_ik|² ≥ c₁ ||c||₂²/(2β²),
    J_O ≥ q(d)² c₁ ||c||₂²/(2β²).

Here q increases strictly on t>0 by sinh(t/2)>t/2. Together with §5 this proves the sharp β⁻² order of the squared magnetic filter on any fixed nonzero plaquette stencil. For a full unweighted spatial inventory of m_p faces the one-step increment is at least c₁ m_p/β², so an absolute small-increment argument for the extensive score already fails at this stage. The forced threshold deteriorates with the inventory. Even for a single plaquette this is microscopic weight: a pair of fixed positive dimensionless difference carries an exponentially small first-contrast padding factor as b grows. It cannot be substituted for a share of the padded BC5 denominator. The result pinpoints a real source of high intermediate transitions without asserting any sign for the final signed pairing.

## 7. Remaining calculation and attribution

The next calculation is the signed correlation of the two ordered products in (5) with the actual BC5 row weighted by f−r. Retain the common one-step increment before summing the spatial score, since separate suprema in (8) still charge the full coefficient inventory. A high intermediate state can mediate a low-low contact even when both external energies are small. The extensive signed bulk, calibrated contacts and B2/L5 remain open.

[Python/SymPy and diagram](../../scripts/check_ym_local_polar_contact.py) passed 12,248 combined symbolic, exact and numerical checks, including finite Jacobi controls, noncommuting rows, ties, actual stencils, finite differences and the one-step estimate. TG165, TG164, TG163 and TG154 checkers also passed locally under 90-second per-script limits. [Lean](../../Artifacts/ym-terminal-frontier/ScalarScoreTimeBudget.lean) and [Agda](../../DASHI/Physics/YMCollectiveColumnWeld.agda) cover scalar and associative algebra only. These are not kernel checks or continuous Wilson integration.

Original physical conventions [Wilson](https://doi.org/10.1103/PhysRevD.10.2445), [Lüscher](https://doi.org/10.1007/BF01614090). The spin rule is the classical Clebsch–Gordan decomposition, e.g. Fulton and Harris, *Representation Theory*, Graduate Texts in Mathematics 129, §11. [TG165](YMClayP408ModularScore20261214.md) supplies the hyperbolic filters and divided differences. The local polar identity, padded bounds and control family are DASHI extensions under the [attribution policy](../SourceAttributionPolicy.md).
