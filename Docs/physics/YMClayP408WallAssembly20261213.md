# TG103 — physical wall assembly and sharp retained compression

13 December 2026. DASHI, ChatGPT-assisted. Entry [TG102 HR1–4](YMClayP408HyperfabricRepairReturn20261213.md) at 02c3ffb7c934fc408f49671bd3ce912d778ce576. Use its stationary Wilson lift, attribution and cross-project provenance. K. G. Wilson, *Confinement of quarks*, DOI 10.1103/PhysRevD.10.2445. The arguments below are repository deductions using conditional expectation, bounded likelihood ratios and Schur complements. No external gap result is assumed.

## WA1. Assemble on the physical cell

Use HR2's finite-volume stationary open history, centered gauge-invariant slice space H, b≥1, A=I−T^(2b). Regard f as f(X₀) on the history. Keep central spatial coordinates B (including the seam), delete m spatial links, and use P=E[·|B] on H, Q=I−P. On the history take nested fields

    J = σ(X_{−b}) ⊂ O = J ∨ σ(B) ⊂ R.

R fixes both end slices and all links outside disjoint spacetime interiors, including B. Choose interiors meeting the central slice in precisely the deleted links, with no face touching two interiors. A single interior always works. Write E_F for history conditioning. The exact loss splits as

    <f,Af> = ||f−E_R f||² + ||(E_R−E_O)f||² + ||(E_O−E_J)f||².

Indeed E_J f=T^b f(X_{−b}); use orthogonal increments. Conditional on R, the endpoint Perron factors are fixed and the Wilson density factors over interiors. With L_i integration over interior i at fixed R, expand the first term as the sum over nonempty subsets I of

    || ∏_{i∈I}(1−L_i) ∏_{i∉I}L_i f ||².

This follows by expanding the commuting product of identity resolutions and using orthogonality, including all mixed subsets. HR1 gives the single-link angular and radial split on a fully exposed link. Further nested walls telescope by the same orthogonal increment identity. Distinct nonnested tilings may be averaged with weights summing to one. Dropping the second square loses the information returned by the common wall.

## WA2. One temporal face per deleted link

Put V=(I−E_O)|QH. Then, at every b,

    V*V ≥ ρ I_Q,     ρ = sech²(mβ).

Proof. Fix B and write q for the m deleted links. In the one-step joint density with the previous slice and intervening temporal holonomies h, the only mixed factors between q and this past are the m temporal plaquettes. Spatial factors on slice zero and the entire forward Perron factor depend on q,B alone. Thus with B fixed the density is a product of two base measures times exp F(q,h), |F|≤mβ, where h includes the previous slice. This uses the original SU(2) convention exp(β Re plaquette), nonaliased faces and β≥0. No independence of q coordinates is required.

In either conditional direction, any two rows have likelihood ratio with maximum/minimum at most exp(4mβ), since normalization is constant along a row. For a mean-one ratio in [l,u], its total variation from one is at most (u−1)(1−l)/(u−l) by the chord bound for the positive part. At fixed u/l=k this is maximized at l=1/√k, giving (√k−1)/(√k+1); identical rows cost zero. Hence each conditional expectation contracts oscillation by at most t=tanh(mβ).

Let K map functions of q to their conditional expectations given h. K* K is positive self-adjoint on the conditional q space and contracts oscillation by t². For bounded centered v, ||(K*K)^n v||₂ ≤ t^(2n) osc(v). The spectral theorem excludes spectral mass above t² for each such v, and density extends the bound to centered L². Thus the residual variance given h pays at least 1−t² of the variance given B. Replacing h by X_{−b} can only increase the averaged residual by the Markov property, since the earlier past is independent of X₀ given X_{−1} and the last temporal holonomies, also after fixing B. Integrate in B. This proves WA2 including arbitrary normalized exceptional witnesses at finite cutoff. For one link the coefficient is sech² β instead of exp(−8β). It still tends to zero.

## WA3. Exact shifted wall form

Let U=(E_O−E_J)|H and U_P,U_Q its restrictions. Both first squares in WA1 vanish on PH. Their combined Gram on QH is V*V. Consequently

    C=U_P* U_P,   B_off=U_P* U_Q,   D=V*V+U_Q* U_Q.
    S_η=U_P* [I+U_Q (V*V−ηI)⁻¹ U_Q*]⁻¹ U_P − ηI,    0≤η<ρ.

Multiply the bracket by I−U_Q(D−ηI)⁻¹U_Q* to check the inverse. Thus the retained response is measured in the metric determined by the two interior payments, with the full signed cross term. HR4's reconstructed physical metric is unchanged. For any trial interior lift Z:PH→QH let Lx=x+Zx and e=B_off*+(D−ηI)Z. Square completion gives the computable enclosure

    L*(A−ηI)L − e*e/(ρ−η) ≤ S_η ≤ L*(A−ηI)L.

The lower bound allows local approximate solves with their actual global residual, including cross terms. An upper bound alone cannot certify a positive shift.

## WA4. Sharp assembly without an inverse

Whenever ρQ ≤ A ≤ I and PAP ≥ γP, 0≤ρ,γ≤1, one has

    A ≥ ργ I.

Compress to the two unit directions of Pf and Qf for any f with both components present. Write the matrix as [c,z;conj z,d]. Then c≥γ and |z|²≤min(c(d−ρ),(1−c)(1−d)). For the determinant at shift cρ, subtracting the first upper bound gives cρ(1−c+cρ−d); subtracting the second gives (1−cρ)(d−1+c−cρ). One is nonnegative and both shifted diagonals are nonnegative. Pure components follow directly. Equality occurs at d=1−c+cρ, |z|²=c(1−c)(1−ρ), with eigenvalues cρ and 1. This also covers the singular endpoint where a shifted inverse need not exist.

For nested retained slice fields H₀=H ⊃ H₁ ⊃ … ⊃ H_n, write P_j for their projections and A_j for the compression of the original A. At step j use

    ρ_j = 1 − || E[·|X_{−b}, H_{j+1} field] | (H_j ⊖ H_{j+1}) ||².

The conditional norm is taken in history L². For f in H_j the residual after this conditioning depends only on its detail component. Hence A_j ≥ ρ_j (P_j−P_{j+1}) on H_j. Iterating WA4 gives A ≥ γ_n ∏ρ_j if A_n ≥ γ_n I. This uses compressions of the original loss throughout. WA2 applies with the cumulative deleted set by restriction, never automatically with only the newly deleted links. A sufficient uniform target is a positive terminal margin and bounded sum of −log ρ_j. Alternatively use WA3 directly. Neither condition is necessary for P.408.

The cumulative estimate deteriorates even at one link as β grows. A sharper route must bound the actual past prediction on each detail space at physical time, or certify the shifted trial residual and pivot there. HR3's exceptional norm issue remains for a cutoff-independent cap argument. This calculation supplies no uniform mass gap, continuum reconstruction or change to either Clay flag.

## Local checks

[Exact checker](../../scripts/check_ym_wall_assembly.py) uses two Q8 conjugacy classes as slice coordinates with a product central convolution weighted by 2^Re and a coupled positive endpoint weight u. The reversible kernel is L(x,y)u(y)/(Lu)(x), with stationary weights proportional to class multiplicities times u Lu. This finite control has one temporal factor per coordinate and a nonzero return. It is separate from 4D Wilson equilibrium. Tests cover b=1,2, one- and two-sided conditioning, nonorthonormal physical metrics, trial enclosures, sharpness and a collapsing retained mode. Scalar Lean identities are source only.

### TG104 — coupled compatible completions and one physical detail clock

[Analytical owner](YMClayP408CoupledDetailClock20261213.md). CD1–6 full-space rational amplification of original A1, arbitrary exact-marginal coupled completions, harmonic overlap and conditional inverse-cost / witness-relative detail bound, P.88 chord guard including exact tree-gauge matching, one additive physical clock B=2 sum M_j with terminal retained loss. On stated SU2 calendar single-link detail coefficient tends to one. Actual extensive physical completion coupling, terminal neutral margin, and same-source A/C/group/trust remain OPEN. 4,121 exact controls PASS; Lean source only; both Clay flags false.
