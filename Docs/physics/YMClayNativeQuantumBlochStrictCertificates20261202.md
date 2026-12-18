# P0 quantum coefficient: native Bloch, exact SU(2) sign and full remainder frontier

2 December 2026. Whole-system source weld to PR #1557 at `f009bc6f`. Written alongside source scripts, not a Clay promotion. No GitHub CI. The numerical finite-torus computation is not substituted for the infinite-volume continuum theorem.

## 1. Existing consumers and the mathematical starting point

Compared the active physical PR, master, original Wilson PR #1536, analytic source PR #1444 and the four-programme rollup #1551. Reopened `BalabanClayT4LocalizedPlaquetteCoefficientProducerExact`, `BalabanYM4SU2GaussianBetaLowerExact`, `BalabanYM4SourceNormalizedCouplingRecurrenceExact` and the exact earlier native determinant source. The producer's `OneLoopVacuumPolarizationData` assumes the source identity and normalization; the Gaussian lower theorem consumes this. The running-coupling theorem telescopes a supplied actual step enclosure. None is an unconditional source-derived first quantum coefficient or higher-loop uniform remainder. Retain their valid algebra; do not introduce another producer record.

## 2. Exact native 45 × 45 Bloch operator

Use the original 2×2×2×2 fine-cell parity chart, with 64 positive links per coarse root, 15 within-block tree-gauge links, four selected crossing links (actual native coarse holonomies) and 45 remaining fine fluctuations. There are 96 oriented positive plaquette faces per coarse root. Each actual oriented fine face contributes a sparse signed row with a free label `a∈[0,45)`, root shift `r∈Z⁴`, and coefficient `σ=±1`; analogous selected rows have four physical coarse labels. Denote the matrices of Laurent polynomials for the two incidence maps by `D_F(z)` and `D_S(z)`. The actual constrained scalar vacuum Hessian and mixed saddle coefficient are

[
H(z)=D_F(z)^*D_F(z),qquad B(z)=D_F(z)^*D_S(z).
]

The full coarse quadratic operator is `C(z)=D_S(z)^*D_S(z)`. Every coefficient is a finite exact integer. `H` has 673 nonzero indexed Laurent monomials and `B` has 42. This is a literal native operator, NOT the printed nonlinear Q or an independent assumed Laplacian.

For a finite periodic root torus of side M the full `45M⁴` free-link Hessian is block-diagonalized by a Fourier transform into the 45×45 Hermitian matrices `H(exp(2πik/M))`. The actual linear response to a selected coarse mode is

[
z_*(p)=-H(p)^{-1}B(p)u(p).
]

The scripts verify direct fine-real-space vs Bloch action, the mixed action, the stationary equation, and the physical `Schur(p)·gradient(p)=0` on the actually indexed selected bond axes. Coarse link slots are ordered lexicographically by parity and are not in physical Cartesian axis order; this indexing matters for the Ward test. Finite coarse sides 2 and 3 pass, with largest direct/FFT discrepancies around 10⁻¹⁴.

The 16 phase points at M=2 have an additional **exact integer Bareiss/Sylvester** certificate `9H−I ≻ 0`, hence `H > I/9` there. This sharper constant is FINITE SIDE 2 ONLY and must not be used at other momenta. The established uniform analytic bound remains `I/48 ≤H≤24I`.

## 3. Exact uniform inverse polynomial error

Put `a=1/48`, `b=24`, `t(H)=(H−(a+b)I/2)/((b−a)/2)`, and

[
q=rac{sqrt{b/a}-1}{sqrt{b/a}+1},quad
P_n(H)=rac{1}{sqrt{ab}}left[I+
  2sum_{k=1}^{n}(-q)^kT_k(t(H))ight].
]

The Chebyshev expansion of `1/x` gives

[
|H^{-1}-P_n(H)|_{m op}
lerac2{sqrt{ab}}rac{q^{n+1}}{1-q}.
]

Using only rational arithmetic: `a b=1/2`, `q<943/1000` because `1152·57²<1943²`, and `1/√(ab)<10/7`. Therefore the following exact rational, volume- and momentum-uniform certificate applies to the genuine constrained inverse:

[
oxed{delta_n=
rac{20000}{399}left(rac{943}{1000}ight)^{n+1}.}
]

For `n=64,128,256,512`, the computed rational upper bounds are respectively approximately `1.104885128, 0.025826495, 1.41112×10⁻⁵, 4.21266×10⁻¹²`. This bounds the inverse approximation itself, **not yet the polarization or its spatial second moment**. For any extensive normalized trace, bounded derivative insertions must be included to turn this into a correct loop error.

For fixed exact derivative operators `H₁,H₂` and exact saddle-response source `b`, let `D=45V`, `||H₁||≤C₁`, `||H₂||≤C₂`, `||b||²/V≤C_b`. Replacing *only the inverse lines* in the one-loop directional Hessian by `P_n` changes its value per root cell by at most

[
45delta_n left(	frac12 C_2+
 	frac12(96+delta_n)C_1^2ight)
+delta_n(96+delta_n)C_b.
]

Proof: use `|Tr A|≤D||A||`, telescope the two-inverse loop, `||G||≤48`, `||P_n||≤48+δ_n`, and the polarized square difference of the Haar saddle norm. **If the source vertices are evaluated at an approximate rather than exact saddle**, include additional Lipschitz-error terms from `H₁,H₂`; this bound must not silently be applied to such a computation. For a spatial-moment coefficient use derivative-weighted tails or differentiate the Bloch inverse; plain operator-norm convergence is insufficient to infer a strict sign of the second moment.

## 4. Exact rational independent tree-level calibration

The actual finite gauge Schur complement is

[
Q_{mathrm{eff}}(p)=C(p)-B(p)^*H(p)^{-1}B(p).
]

For a transverse coarse mode with momentum `p=(t,0,0,0)`, expanding the exact 45×45 rational Laurent coefficient matrices at zero, differentiating `H x=B u` recursively, and retaining the actual physical coarse axis indexing yields

[
oxed{Q_{mathrm{eff}}(t)=t^2-rac{31}{96}t^4+O(t^6).}
]

The ordinary coarse Wilson quadratic action for the same mode is `4sin²(t/2)=t²−t⁴/12+O(t⁶)`. Therefore

[
Q_c-Q_{mathrm{eff}}=rac{23}{96}t^4+O(t^6).
]

The exact rational coefficient checks give `[0,0,1,0,-31/96]` through fourth order. This establishes the tree-level marginal normalization one, nontrivially verifies Ward zero/odd terms, and identifies the first irrelevant derivative correction in this transverse direction. It is not the quantum coefficient.

## 5. Actual first quantum Hessian: strict finite-volume negative sign

Build the 144 local SU(2) quaternion Hessian jets directly from the four **ordered** signed plaquette factors. In vector-part chart each factor has scalar `1−|y|²/2−|y|⁴/8+⋯`, vector `±y`, and Haar density `j(y)∝(1−|y|²)^{-1/2}`. Differentiating twice in fluctuation link/color slots and through second order in the background yields 48 nonzero linear and 252 nonzero quadratic indexed jet monomials, all exact rationals. The tensors are symmetric under exchange of the two differentiated slots and their zero-background constant terms reproduce the actual signed plaquette curl.

For one selected transverse color-3 coarse wave `p=(π,0,0,0)` on coarse side M=2, obtain the exact rational saddle response `z=-H(p)^{-1}B(p)u`. At each of the 16 Brillouin modes `q∈{0,π}⁴`, assemble the two nonzero color-crossed cubic insertion matrices `J_{01}(q,p),J_{10}(q,p)`, and the three quadratic insertion matrices `K_c(q,p)`, from these same jets. With `G(q)=H(q)^{-1}`, the per-cell Hessian is

[
rac1{16}sum_qleft[
 sum_c Tr(G(q)K_c(q,p))
 -rac12sum_{cd=01,10}Tr(G(q+p)J_{cd}(q,p)G(q)J_{cd}(q,p)^*)
 ight]-|z|^2.
]

All matrices here have exact rational entries because each Fourier phase is ±1. The complete independent SymPy rational computation returns

[
egin{array}{ll}
	ext{direct determinant} &=30473389/1756160,\
	ext{connected loop} &=427459553/27659520,\
	ext{Haar Jacobian} &=-365/98,\
	extbf{total} &=-40417021/22127616<0.
end{array}
]

There is **no floating sign test** in this result. Multiplying by 16 gives the full finite coarse-side-2 transverse quantum Hessian and matches the previous floating source `−29.224672735`. This is a strict negative at **one finite high lattice momentum**, not the `p→0`, `M→∞` quantum marginal sign. Do not promote this value as a running beta step.

## 6. Independent zero-momentum diagnostic and finite winding subtraction

A second floating implementation evaluates the full same-source Hessian by 45×45 Brillouin matrices for arbitrary external `p`, rather than full `45M⁴` inversion. At exactly periodic `p=2π/M` on the coarse torus, transverse values per root cell are approximately `−1.82654` (M2), `−1.58549` (M3), `−1.28777` (M4), `−1.02952` (M5), `−0.82457` (M6). These are not values of the zero-momentum coefficient. For a non-grid external `p`, finite Brillouin sampling defines a quadrature to the infinite-volume integrand, not a physical periodic-torus background.

A crucial control: `Q_M(0)` generally does NOT vanish for finite M because periodic constant winding holonomies are not pure periodic gauge. E.g. the sampled zero-mode quantum Hessian per coarse cell is approximately `0.035056` (M3), `0.004238` (M4), `0.000585` (M5). Therefore `Q_M(p)/4sin²(p/2)` gives a spurious sign at tiny fixed p. Subtract `Q_M(0)` first and then take `M→∞` and `p→0` in a justified order. Illustrative *uncertified* subtracted coefficients at p=0.03 are about `−1.15438` (M3), `−1.13862` (M4), `−1.13729` (M5). These suggest, but do not prove, negative `c_native`. Likewise the ordered-tree gauge makes individual direct/loop/Haar parts anisotropic at finite quadrature, while the total at physical grid momentum is symmetric; preserve the cancellations.

## 7. Full all-sector cumulants and actual remaining physical payment

For the literal effective density, `Γ=-log∫exp(-S)`, repeated differentiation admits the finite set-partition identity

[
D_{1cdots n}Gamma
=sum_{piinPi([n])}(-1)^{|pi|-1}
kappaig(S_B:Binpiig).
]

This exactly generalizes the source mean, covariance and third cumulant formulas. For a marked observable F, the derivative partition includes one distinguished (possibly empty) marked block B0 and the remaining nonempty source blocks, with sign `(-1)^k`. This fixes combinatorial signs, preserves the source-local supports and allows all orders without separate abstraction-per-order records. It does NOT yield a uniform bound on the cumulants; those require the actual interacting source and a localized all-sector expansion.

The actual P0 outstanding cut is therefore: (i) derive an interval-enclosed zero-momentum second moment from the convergent exact Bloch source including the finite-volume/winding subtraction, with certified quadrature/locality and derivative-tail error; (ii) prove the uniform source-local `C²` (plus required higher marked derivatives) full interacting remainder, including exceptional collars and cross-sector means, under actual repeated effective actions; (iii) weld a strictly signed coupling step and history-dependent remainder to the existing `BalabanYM4SourceNormalizedCouplingRecurrenceExact`, then pay A summable refinement and B terminal coarse-law mixing. Full OS/same-H/nontriviality and group scope remain downstream. The conditional compilers are not proofs of these physical estimates.

## 8. Verification and attribution

Executed locally in the current model container: finite direct/FFT Bloch checks at M2/M3, exact integer M2 Sylvester at all 16 phases, exact rational Chebyshev bounds, exact SymPy 45×45 fourth-order Schur Taylor, and exact rational M2 quantum direct/loop/Haar trace. Results match the repository-committed scripts. No GitHub CI and no actual Agda kernel execution in this cut. The analytic general claims beyond the exact finite certificates require independent review and formalization. The original source, earlier scripts and P0 roadmap retain attribution and accepted receipt boundaries. Both Clay flags remain false; actual quantum marginal sign and uniform physical remainder remain open.


## 9. Complete finite-volume all-order marked-source identity and a useful uniform local bound

The preceding cumulant formula is an actual algebraic theorem, not a proposed new coupling input. Here is a direct proof: introduce independent square-zero formal variables `t_1,...,t_n` for mixed derivatives and, for the marked case, a scalar source `λ`. For finite-volume compact Haar, the derivative polynomial of the integrand can be expanded to order n at the background; no convergence of an infinite formal series is required. Expand `Z(t,λ)=∫exp(-S(t,T)+λF(t,T))dH(T)` in this truncated commutative polynomial algebra. The coefficient of `t_1...t_n` in `-log Z(t,0)` is obtained by distributing derivative labels into nonempty blocks: each source block contributes its actual derivative `S_B`, and the logarithm of normalized expectation gives the joint cumulant with sign `(-1)^(|π|-1)`. Taking `∂_λ log Z(t,λ)|_(λ=0)` distinguishes one (possibly empty) marked derivative block and gives `(-1)^k κ(F_B0,S_B1,...,S_Bk)`. The sign and multiplicities are forced by mixed-variable differentiation, with no separate per-order axioms.

For the actual finite Wilson source every fixed finite set of coarse external link directions `h_i` has local derivatives `S_B` supported on plaquettes meeting all participating coarse links. In a one-parameter exponential link chart with unit anti-Hermitian direction each one-link k-th derivative of the normalized unitary plaquette trace has magnitude at most one; hence a single external coarse link contributes a uniform bound `M_B≤6β` to every fixed derivative block, independent of the total volume. More general bounded marked directions have explicit sums of such local bounds. For bounded variables `|X_j|≤M_j`, finite moment–cumulant inversion gives
[
|kappa(X_1,...,X_k)|le
igg[sum_{piinPi([k])}(|pi|-1)!igg]prod_j M_j.
]
For k=1,2,3 the combinatorial constants are 1,2,6. Consequently, for three derivatives at a single unit coarse link (and likewise mixed local directions whose derivative blocks meet a uniformly bounded plaquette set),
[
|D^3Gamma_eta|
le 6eta+216eta^2+1296eta^3.
]
This is a **genuine volume-independent, all-sector, pointwise local-derivative bound**, requiring no good/bad restriction. It is weak in beta and contains no decay in physical separation, so it does not by itself bound the interaction-remainder norm that the RG recursion needs.

`scripts/check_ym_native_all_order_cumulants_20261202.py` constructs full square-zero multivariate partition functions on positive rational finite measures, with independently moving marked sources. It compares the exact `-log Z` and normalized `N/Z` coefficient jets against the all-block cumulant formulas for n=1,2,3,4 across 12 rational fixtures each: 48/48 exact paired checks PASS locally. This regression tests the combinatorial identity, not a SU(N) strong-field localization or Agda kernel.
