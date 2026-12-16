# TG159 — What survives a local rotation and two energy cuts?

14 December 2026 · Johl Brown / DASHI, ChatGPT-assisted. New analytical development on [TG156](YMClayP408RelativePhaseOccupation20261214.md), [TG157](YMClayP408RelativeTwistLeakage20261214.md) and [TG158](YMClayP408JointPhasePinching20261214.md) at 7a902b23. See the [roadmap](../roadmaps/YMClayTerminalWholeSystemReverseSolve20261208.md#tg159--local-rotation-and-two-energy-cuts).

The observable compares three small loops pointing in different directions. Rotating just those loops can reveal a preferred phase even when a rotation of the whole box hides it. A second question is harder. Does that preference survive the long time intervals used to measure a physical mass? Section 5 gives a counterexample to that inference from the uncut estimates alone.

## 1. A local operation on the original gauge fields

Use TG156's even period N, transfer K, Z = Tr K^N, τ = Na/2, S = K^(N/2)/√Z and cyclic spatial rotation U. Write X_p = β s(P_p) with s(g) = 1 − Re Tr ρ(g)/dim ρ for the admitted faithful unitary representation. Use the original periodic, reflection-compatible [uniform moment calendar, §§1–5](YMClayTerminalAllGroupUniformMarkedUV20261204.md), with N and spatial sides chosen within that result. No extrapolation to other aspect ratios is needed here.

At the origin take the oriented faces (1,2), (2,3), (3,1). Let H multiply by h = X₀ + ζX₁ + ζ²X₂, ζ a primitive cube root. Its charge c is nonzero. Each loop Lᵢ = Aᵢ xᵢ Bᵢ contains its own second edge xᵢ. None of Aᵢ,Bᵢ uses any of the three selected edges. Define W by replacing just those edges with

    xᵢ' = Aᵢ⁻¹ Lᵢ₊₁ Bᵢ⁻¹.

Use the same cyclic direction as U on functions. Conditional on all other links, the three loop variables are independent Haar coordinates of the reference measure by left and right invariance. They are merely permuted. Each loop transforms by conjugation at the same origin, so the replacement intertwines every vertex gauge change. Cyclic relabeling commutes with it. Hence W³ = I, WU = UW and V = U⁻¹W is a physical unitary with V³ = I and [V,H] = 0. The Gibbs density need not be invariant. A boundary loop may change.

For the larger radius-two example choose an inward tree equivariantly on each noncentral vertex orbit in the periodic graph ball. No such vertex is fixed under the cubic cycle. If P_a is the path from a to the root, permute the chord variables P_a⁻¹ x_ab P_b by the cycle and reconstruct each chord. Tree, cut and exterior links stay fixed. These variables again conjugate at the root, and all inner closed loops undergo the common rotation up to gauge. This extends the admission to inner gauge-invariant marks. The following uniform constants concern the three private edges.

## 2. A uniform uncut joint character on the Wilson law

Set M = ||SH||²_HS. The cited UV owner gives E exp(θ X_p) ≤ exp(J*) with θ = 1/192 and J* = J/24. It also gives L > 0 with L ≤ M. Indeed condition on everything except one private link and use the annealed conditional lower variance from §5. The other two terms are fixed. This also follows from [P.206](YMClayTerminalSignedPlaquetteSusceptibility20261207.md). We have E|h|⁴ ≤ 81·24 exp(J*)/θ⁴ = C₄ by convexity. All constants refer to this fixed group and calendar.

Move one endpoint of one half-period kernel. The three selected spatial terms permute. Nine remaining spatial faces and three temporal faces of its first row can change. Include the three selected faces in the good event that all 15 old X values are ≤ R. Every affected face hits just one moved edge. In normalized matrix chord distance the displacement of that edge is at most the sum of the two original loop distances to identity. Thus the new face chord is at most three times √(2R/β), giving X' ≤ 9R. The temporal action has weight one and the spatial boundary action has weight one half. On good histories the changed integrand is at least q = exp(−9R(3+9/2)) times the old one, for either direction of W.

Take R fixed large enough that T = E[|h|² 1_bad] ≤ √(15 C₄ exp(J*−θR)) ≤ L/2. The expectation is under the original two joined halves. Replace the endpoint only inside one half, leaving the other half and the mark weight unchanged. Integrating the good histories proves

    Tr(W S² HH*) ≥ q (M − T).

Here the twisted trace integrates S(Wx,y) S(x,y) |h(x)|² with a possible inverse rotation. Pointwise positivity applies before a spectral cut. The same argument at both ends of one half changes at most 30 tested faces because N/2 ≥ 2. Increase R so 30 exp(J*−θR) ≤ 1/2. Since U commutes with S, conjugation by V gives the W overlap up to global rotation. Thus Aff(J,J_T) ≥ q²/2 for the TG158 endpoint density J. This gives a uniform positive overlap, which can still be far from one.

Now A is the average of S under conjugation by V. Let M' = ||AH||²_HS and z = Tr(W A² HH*). All nine kernel products in this last trace are nonnegative. The three diagonal products have identical trace by commutation with V of W and H. Therefore

    z ≥ q(M − T)/3 ≥ qM/6.

In TG158 notation z = Σ_v ζ^v z_v. Weighted Cauchy gives Σ_v |z_v|²/M_v ≥ |z|²/M'. Since [V,H] = 0, orthogonal averaging gives M = M' + ||(S−A)H||²_HS. Combining the **quadratic** residual with the conditional character deficit yields

    G(S) ≤ M − |z|²/(2M') ≤ (1 − q²/72) M.

This proves uniform uncut phase loss for this microscopic charged mark. Direct conditional variance also gives M−G(S) = E|h(x)−h(y)|²/2 ≥ L/2 by refreshing one endpoint link. The twist calculation additionally locates the loss in the joint characters.

For Q a spectral cut let ℓ = ||(1−Q)SH||²_HS. Pinching QS instead changes z by at most 2√(Mℓ), by telescoping the weighted inner products of AH and using [W,HH*] = 0 and weighted pinching contraction. Thus ℓ ≤ (q/24)² M ensures Re z_Q ≥ qM/12. No such smallness is assumed on the physical sequence. This is a total Q statement. Further energy subdivision has its own cost.

For fundamental SU(2) the [one-link calculation](YMClayOriginalSU2ConditionalVarianceNoncollapse20261109.md) can be sharpened. The axial coordinate Y on the quaternion sphere has density proportional to √(1−y²) exp(ty), t ≤ 6β. Integration by parts gives E[(3Y−t(1−Y²))f] = E[(1−Y²)f']. Taking f=Y gives E(1−Y²) ≥ 3/(4+t). Taking f=Y−EY and using the Lipschitz constant 3+2t of the score gives Var Y ≥ 3/((4+t)(3+2t)). Transverse variance is E(1−Y²)/3. Condition on all but the six selected links at the two separated endpoints. No face contains two, so the conditional law factors. For β ≥ 2 this yields M−G(S) ≥ 9β²/((3+12β)(4+6β)) ≥ 1/12 for the β-scaled mark.

## 3. What a moving boundary costs

![A boundary splits a pair one quarter of the time and raises its mean squared cost from 0.04 to 0.28.](YMClayP408PacketAffinity.svg)

Write sᵢ = exp(−τEᵢ)/√Z, d = |Eᵢ−Eⱼ|, h₀ = 1−Aff(J,J_T). For each ordered pair weight by |Vᵢⱼ|². The uncut squared commutator has pair cost (sᵢ−sⱼ)² and total 2h₀. Random bins of width Δ add exactly 2sᵢsⱼ min(1,d/Δ) on pairs passing Q at both ends. When exactly one passes, the cost is the surviving squared amplitude. A cycle on levels with energies (0,0,d) retaining only the last level has pinching loss tending to 2/9 while h₀ tends to zero. This rules out a vanishing bound based on h₀ alone at a fixed sharp edge, translating all energies together to straddle the edge if needed.

For full bins the weights ρᵢⱼ = |Vᵢⱼ|²(sᵢ²+sⱼ²)/2 sum to one. Put x = τd and y = 1−sech x. The mean y is h₀. The average sum of squared pinching residuals is 2/3 times the mean of

    f(y) = y + (1−y) min(1,x/(τΔ)).

Before saturation its slope is 1 + (coth x − x)/(τΔ), positive and decreasing. Afterwards the slope is zero. Hence the loss is at most 2 f(h₀)/3. Keeping whole bins intersecting the high band only decreases this cost and retains the original near-pair coverage. The added low-energy collar must be counted in marked capacities.

A smoother choice removes the first-order error. Center windows at E₀+kΔ with amplitudes cos(π(E−E₀−kΔ)/(2Δ)) for distance ≤ Δ, zero elsewhere. The vector w(E) has norm one and speed π/(2Δ). Keep k ≥ 0. This is a contraction of the full vector and preserves it above E₀. For d ≤ ν < Δ there the overlap is ≥ cos(πν/(2Δ)) by spherical path length. Each full pair cost is bounded by

    ||sᵢ w(Eᵢ) − sⱼ w(Eⱼ)||²
    ≤ (sᵢ−sⱼ)² + sᵢsⱼ (πd/(2Δ))²
    ≤ (1 + (π/(2τΔ))²)(sᵢ−sⱼ)².

The second step uses 2(cosh x−1) ≥ x². Sum and divide by three for the TG158 residual bound. The leading factor is sharp for the three-cycle above without clipping, as d tends to zero within one cell. These positive spectral multipliers need no pointwise-positive cut kernel.

## 4. Count the transitions seen by the time contrast

![Two independently shifted grids accept a half-width gap with probability one quarter. Equal energies always fail.](YMClayP408DoubleCrossing.svg)

There is a direct way to keep the sharp Q and avoid estimating a cut commutator. Let R,T be original energy projections inside Q. Use X = R S H T and Y = R H S T. Their Hilbert–Schmidt inner product equals the geometric transition weight on the ordered rectangle R × T. Only now project both products on the left and right by Dₐ = P_q T_v, the joint U,V phases. Write rₐᵦ = ||Dₐ X Dᵦ||² and tₐᵦ = ||Dₐ Y Dᵦ||². Then

    Re ⟨X,Y⟩ ≤ C(R,T) = Σₐᵦ √(rₐᵦ tₐᵦ)
    = (||X||² + ||Y||² − Σₐᵦ(√rₐᵦ − √tₐᵦ)²)/2.

Only q_out−q_in = c survives, leaving 27 cells. The two V labels may differ. This retains all terms even when V mixes energies and H changes V phase. Individual inner products may be negative. Dropping the off-diagonal phase cells would invalidate the bound. For R=T, the two squared norms also subtract the actual exits from the full row and column capacities.

Shift two width-ν grids independently and uniformly. Intersect their bins with Q. Keep ordered pairs of resulting intervals adjacent in both grids. For d ≤ ν the chance is (d/ν)². For ν < d < 2ν it is (2−d/ν)². Remove the excess exactly by ordering the pair and comparing E_high with E_low+ν. In each bounded rectangle bisect a common containing interval until these two coordinates first differ in child. Retain left/right and discard right/left. Recurse on shared children. Add equality separately by complete spectral levels. This gives disjoint spectral rectangles in the original finite-volume discrete spectrum. Countable sums are justified by positivity of the original geometric weights and bounded total squared norms. Reapply C on each rectangle after trimming. There is no monotonicity claim across a noncommuting projection.

Let B_ν be the mean sum of these trimmed C values. For each grid pair, summing the squared norms over disjoint energy rectangles costs at most M_Q in each orientation by normality. Thus B_ν ≤ M_Q. With z = baν/2, c_ν = 4 sinh² z and A_ν = c_ν exp(aν|u−v|), convexity gives sinh(z d/ν) ≤ (d/ν) sinh z. Apply [PO1](YMClayP408RelativePhaseOccupation20261214.md) entry by entry to the original BC5 contrast D and acceleration E. For the high-high contribution D_Q,

    D_Q ≤ A_ν B_ν + E/c_ν.

Indeed all d > ν cost at most E/c_ν in total. Equal levels contribute zero even at positive marked mass. A witness with D_Q ≥ ξD and E ≤ εD must satisfy B_ν ≥ [ξ−ε/c_ν]₊ D/A_ν. There is no reopening denominator, no denominator change and no lost thermal commutator. Evaluating B_ν still requires the two original products. This does not turn their computation into a fixed-cost trace oracle.

### How much information can the observer actually add?

There is also a reverse estimate. Let X₀ be the sum of x²gᵢⱼ over both endpoints in Q with d ≤ ν, where x = b a d and gᵢⱼ = sᵢsⱼ |Hᵢⱼ|². Put s = baν > 0, n = N/(2b), m = |u−v|/b, y = 2(cosh x−1) and t = (λᵢ/λⱼ)^(u−v). Then each ordered D entry is tyg and each E entry is ty²g. On every trimmed rectangle the arithmetic mean upper bound on C replaces g by cosh(nx)g, **regardless of V**. Averaging the exact square probability therefore gives

    X₀ ≤ s² B_ν ≤ X₀ + C E,    C = exp(ms) n² cosh(ns)/2.

Indeed cosh(nx)−1 ≤ n²x² cosh(ns)/2 and x² ≤ y. On the near band, |1−t| ≤ t m exp(ms) x and 0 ≤ y−x² ≤ x⁴ cosh(s)/12 by Taylor's theorem. Splitting x²−ty = (1−t)x² + t(x²−y), summing and using Cauchy on Σ t y^(3/2)g yields

    |X₀ − D_Q| ≤ m exp(ms) √(DE) + (cosh(s)/12 + 1/c_ν) E.

The last term includes the entire far tail. Consequently on calendars with s bounded above and away from zero and bounded n,m,

    s² B_ν / D − D_Q / D → 0 whenever D > 0 and E/D → 0.

For equal pads the error is O(E/D). This holds uniformly over every phase observer in §4 and every disjoint trimming used there. In particular, at Q = I the best such normalized bound tends to one on a slow sequence. Repeatedly refining the observer alone cannot create a strict margin. Any improvement must come from the actual Wilson weights, or an independent signed estimate excluding that sequence. This is a limit on the method, independent of the example below.

## 5. A strict obstruction to using the uncut result alone

Write J_m for the all-ones matrix. For 0 < r ≤ 1/4 use two three-state clocks with K_t = tI+(1−t)J₃/3 and

    K = (K_r ⊕ K_(1−r)) + r²⁰ J₆/6.

K is positive definite and strictly positive entrywise. Divide by its Perron eigenvalue if desired. Take the same unit-modulus clock mark diag(1,ζ,ζ²) in both sectors. U cycles both, V = I, W = U. Thus both commutators vanish, M=1 and the marked twist is ≥ 1/4. Indeed its numerator is (1+r²⁰)¹⁶+1−r¹⁶−(1−r)¹⁶ and Z is (1+r²⁰)¹⁶+1+2(r¹⁶+(1−r)¹⁶).

Even local conditional variance survives. The probability of three successive fast-sector sites is ≥ 27/448 since each of the two fast entries and the 14-step return is ≥ 1/4 and Z < 7. After also conditioning on the central sector, each of the three fast conditional atoms has probability ≥ 1/12 by a factor-two bound on single-step entries. Their uniform mixture component gives conditional variance ≥ 1/4. Averaged variance before this extra conditioning is ≥ 27/1792.

Set b=2, u=v=2, N=16. At zero intersector coupling a clock with parameter t contributes unnormalized D and E of 2t⁶(1−t²)² and 2t⁴(1−t²)⁴. The stencil uses powers 4,6,8,10,12, so the added coupling changes these polynomial traces by O(r²⁰). As r decreases,

    G(S)/M → 3/4,   D/r² → 2,   E/r⁴ → 17/2,   E/D ∼ 17r²/4 → 0.

The fast sector pays for the visible character and local variance. Time padding suppresses its contribution to D. The slow sector then controls the ratio. This refutes the abstract inference even with an exact relative symmetry. It is a finite transfer example, with no claim that these are Wilson spectra.

## Verification and attribution

The [Q8 donor](../../scripts/check_ym_original_c3_weighted_wilson_q8.py) lacked j·k = i. The repaired table is checked on all 512 triples. [Actor tests](../../scripts/check_ym_relative_actor.py) check gauge covariance, action changes, chords, orbit bounds and symbolic SU(2) arithmetic. [Packet tests](../../scripts/check_ym_packet_affinity.py) cover hard and smooth windows. [Phase tests](../../scripts/check_ym_phase_obstruction.py) cover signed cells, exact clipping and both clock constructions. [Diagram generator](../../scripts/visualize_ym_packet_affinity.py) reproduces both figures. [Agda](../../DASHI/Physics/YMRandomPacketCut.agda) treats discrete counts and costs. [Lean](../../Artifacts/ym-terminal-frontier/YMRandomPacketCost.lean) treats scalar estimates and finite sums. These source files await kernel checks. Neither formalizes the full Wilson measure.

Physical conventions follow Kenneth G. Wilson, [Confinement of quarks](https://doi.org/10.1103/PhysRevD.10.2445) and Martin Lüscher, [Construction of a selfadjoint, strictly positive transfer matrix for Euclidean lattice gauge theories](https://doi.org/10.1007/BF01614090). The cited UV owner carries the pressure and chessboard credits. The [collective-history donor](https://github.com/chboishabba/dashi_agda/pull/1597) and TG158 supplied the idea of observing joint phases. Local actors, estimates and countermodels here are DASHI extensions. Both Clay flags remain false.
