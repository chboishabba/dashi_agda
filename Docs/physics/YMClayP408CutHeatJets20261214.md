# TG132 — a square-root volume bound for normalized cut dissipation

14 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry #1589 c607c3926. Use [TG68 BC5](YMClayP408RetainedBridgeAmplification20261210.md), [TG130 CH2, CH3, CH6](YMClayP408CutHeat20261214.md) and [TG131 SP7](YMClayP408CutPressure20261214.md). Wilson DOI 10.1103/PhysRevD.10.2445. Classical Markov polynomial inequality (see [DOI 10.1007/s00208-015-1294-9](https://doi.org/10.1007/s00208-015-1294-9)). The countercontrol uses the finite blocklength threshold method of Polyanskiy, Poor and Verdú [DOI 10.1109/TIT.2010.2043769](https://doi.org/10.1109/TIT.2010.2043769). Proofs below are local deductions. Preserve reviewed donor and JMD provenance.

SP7 already removes the high-noise crossover. Improving the power of beta there moves the heat boundary only logarithmically in beta. Here we attack the opposite end and remove a power of the spatial volume. We use no extra curvature assumption, spectral gap, stationary replacement or independence of the retained links.

## HJ1. Work before marginalization

At fixed cutoff let W be the positive normalized density of the **complete** periodic Wilson history against product Haar. Let X comprise n raw spatial links of the two cuts. F is a centered real interior mark with |F|<=M, including the actual U or V with the blank pads of BC5. In particular F is constant when varying X with all remaining raw coordinates fixed. Keep its entire signed sum. Work for a fixed compact connected group in the finite-dimensional Wilson representation with a bi-invariant metric. Put B=1+beta.

Write Delta_e as the sum of squares of invariant orthonormal derivatives, and L=sum_e w_e Delta_e, for deterministic nonnegative weights. Join cut links when equal or in a common plaquette. The number of choices adjacent to a fixed link is bounded by a constant D, including itself. For j>=1 put

    S_j = (L^j W)/W.

For every integer r>=1 we claim

    ||S_j||_(2r,W) <= [C (B+j)^2 (2rj) ||w||_2]^j.             (HJ1)

First fix an ordered list of j links. The corresponding normalized derivative of W is bounded by [C(B+j)^2]^j. Indeed expand each Laplacian into squares. Every nonempty ordered derivative of log W of length l is bounded by beta C^l because only faces containing its first link contribute, and the remaining derivatives insert bounded representation generators. In the exponential derivative expansion each partition of the 2j positions contributes one product of such log derivatives with the inherited order within each block. The weighted count with factor B per block is <=(B+2j)^(2j) by adjoining positions to existing blocks or creating new ones. This handles repeats and noncommuting invariant derivatives.

Expand the even moment into m=2rj labelled occurrences. A term vanishes if one occurrence is isolated in the occurrence graph. Indeed all other differentiated links avoid all incident faces of that edge. In its own normalized factor the isolated derivative thus splits off as Delta_e W/W. The remaining normalized factors depend only on faces touched by their derivatives and are independent of the coordinate e as functions. Integration with W cancels the isolated denominator and the integral of the Haar Laplacian is zero. This argument need not hold for the already marginalized cut density.

For each surviving assignment choose a rooted spanning forest of its occurrence graph with no singleton components. There are at most (m+1)^m such labelled forests by parent coding. For a tree of size l>=2, sum the two weights on a chosen root edge over adjacent labels at cost <=D ||w||_2² using 2ab<=a²+b². Sum the other labels outward at cost <=D ||w||_infty each, ignoring extra constraints. Thus the entire weighted sum is <=[C m ||w||_2]^m. Taking absolute values only after the isolated integrals vanish proves HJ1.

## HJ2. Keep all quotient derivatives

Use arbitrary starting observation times t_e>=0 and increase them along t+u w, u>=0. Denote the corresponding independent heat channel by P. Let p and h be P applied to the cut marginals of W and FW. For the observed cut Y the normalized derivatives in u are

    p^(j)/p = E[S_j | Y],    h^(j)/p = E[F S_j | Y].             (HJ2)

Commutation moves L back through the heat, and the raw mark guard permits it to hit only W. Conditional Jensen gives HJ1 for both ratios in observed L^(2r), with the factor M for the second. No lower bound on p and no independence under the posterior is used.

Let N(u)=int h²/p. The CH2 calculation gives N'(u)=-2 sum w_e J_e(u), with J_e=int p |grad_e(h/p)|². To estimate the jth normalized Taylor coefficient of N at any u use the coefficient of v^j in

    int p [sum_(i=0)^j h^(i) v^i/(p i!)]²
      sum_(l=0)^j (-sum_(i=1)^j p^(i) v^i/(p i!))^l.

This is a finite jet identity only. Each product has at most j+2 factors and two marked slots. Take r=j+2 in HJ2 and apply Hölder. For i>=1 the bound after dividing by i! is at most [C (B+j)^2 (j+2) ||w||_2]^i by i! >= (i/e)^i, times M for a marked slot. The terms of degree zero cost at most M per marked slot. Counting the two initial indices and ordered compositions of the remaining degree costs <=C^j. Therefore

    |N^(j)(u)|/j! <= M² [C (B+j)^2 (j+2) ||w||_2]^j.           (HJ3)

All statements concern the physical numerator and denominator together. A formal inverse of the unobserved Wilson likelihood would not justify HJ3.

## HJ3. Turn the raw cap into a relative estimate

Fix k>=2 and nonzero w. On [0,R] with

    R = 1/[2 C (B+k)^2 (k+2) ||w||_2]

the degree k-1 Taylor polynomial at zero differs from N by at most 2^(-k) M² by HJ3 at order k and the real Taylor remainder. Since 0<=N(u)<=N(0), Markov's inequality after affine rescaling bounds the polynomial derivative at zero by 2(k-1)² (N(0)+2^(-k) M²)/R. Its derivative there is exactly N'(0). Dualize over nonnegative unit vectors w since the J_e are nonnegative. At EVERY starting observation vector t,

    ||(J_e(t))||_2 <= C (B+k)^2 k³ [N(t)+2^(-k) M²].           (HJ4)

Here N(t) denotes the norm at that observation vector. Apply separately to real components and sum by triangle for complex or finite direct-sum marks with the sum of squared component caps. The left side includes the full CH6 mixed term inside each square. It controls arbitrary deterministic masks including dense collections, with no 369 or spatial sector multiplicity assumption.

Integrating on any nonnegative increment d gives

    0 <= N(t)-N(t+d)
       <= [1-exp(-2 C (B+k)^2 k³ ||d||_2)] [N(t)+2^(-k) M²].    (HJ5)

Indeed the shifted norm satisfies a lower differential inequality along the segment. At a fixed positive inner witness choose k=ceil(log²(1/a)) for mesh a, beta=O(log(1/a)). The absolute remainder is smaller than any mesh power for polynomial raw caps. With all d_e=t_low,

    t_low = 1/(sqrt(n) k^6),

the loss is O(1/k) times the shifted norm. This improves CH3's 1/(n k³) by sqrt(n)/k³. For U,V respectively N(0)=E_j,D_j. On the late slow witnesses E_j=O(D_j), taking the mesh limit first gives, in the defining SU(2) scope of SP7,

    E_j-delta D_j = 2 int_[t_low,t_high] (J_U(t)-delta J_V(t)) dt + o(D_j),
    t_high = [log n-(2+1/25) log beta]/24.                      (HJ6)

Here J sums the edge energies on the equal-time observation diagonal. HJ4–5 themselves do not require the SU(2) orbit estimate. The auxiliary heat parameter has no role in the physical clock. This removes an interval of the actual response, without asserting a sign for its remainder.

## HJ4. Test the volume exponent with gauge-invariant inputs

The following control uses a latent code, not Wilson dynamics. It shows that bounded local derivatives, isolated-insertion cancellation, raw gauge symmetry and bounded marks alone cannot replace sqrt(n) by n^(1/2-epsilon) up to logarithms in HJ5.

Use m disjoint SU(2) squares with n=4m links. Given a uniform hidden index i in a book of K sign words sigma_i, use independent square densities 1+c sigma_(i,j) chi(P_j)/2 relative to product Haar, with fixed 0<c<1. The ordered density derivative bound needed in HJ1 follows directly by the product rule across squares, since each square factor stays above 1-c and its derivatives have geometric bounds. For clarity, arbitrary orders of the log itself may have factorial growth here, so use the direct density derivative bound. Occurrences isolated in different square factors still vanish. Every observed factor has c replaced by b=c exp(-12t) by CH5.

For a fair input sign the output is Haar. Put x=chi(P)/2 and I(t)=int (1+b x) log(1+b x) dHaar. The one-symbol log likelihood relative to Haar has the same law for either input sign by central sign reversal, bounded variance and mean I(t). The mean decreases at a strictly positive speed near zero, since the derivative in b of I is int x log(1+b x)>0. Take t_1=A/sqrt(m), log K midway between m I(0) and m I(t_1), rounding to an even book size. For fixed large A the half separation exceeds c_0 A sqrt(m) at large m.

At zero noise choose independent fair sign words. Decode by accepting a unique likelihood above K exp(m^(1/4)). For the true word the average miss probability is O(A^(-2)) by Chebyshev; for the others conditional mean likelihood at a given output is one by random coding, so the false acceptance probability is <=exp(-m^(1/4)). Fix a book with that average error or better. At t_1 every decoder has success <=O(A^(-2))+exp(-m^(1/4)): split each decision region at likelihood K exp(-m^(1/4)), bound the high part by Chebyshev and sum the low parts using disjoint Haar volumes.

Choose a balanced sign mark of the hidden index. At zero its prediction norm is >=1-4 times the decoding error by testing the decoded sign in mean square. At t_1, averaging over balanced marks gives conditional mean square (K sum pi_i²-1)/(K-1) for posterior masses pi_i, at most max pi_i. Its expectation is bounded by optimal decoding success. Hence one balanced mark loses a constant fraction at noise A/sqrt(m). Both its raw cap and starting norm are order one. This example has a global latent constraint. It supplies no counterexample to BC5.

The next estimate must use more than the incidence of differentiated faces. Test the anchored interior conditional mark against the connected high-order edge insertions surviving HJ1, keeping the two physical temporal neighbours in the posterior. In particular a pair of equal edges survives the moment count even when its connected pairing with a distant mark is small. The signed HJ6 integral, BC5 and B2/L5 remain open. A0.1, A0.2/C1, B1/B3 same-H scope, G1 and V1/V2 unchanged. Both Clay flags false.

[Checker](../../scripts/check_ym_cut_heat_jets.py) and [scalar source](../../Artifacts/ym-terminal-frontier/ScalarScoreTimeBudget.lean). Analytical work only pending independent review.

## HJ5. Conditional calculation on an entire retained fibre

There is a stronger version than applying HJ4 to a deterministic mask. Fix a subset A of the cuts, and let R be any observation of the other cut links made with independent auxiliary randomness. This can retain them exactly, observe them with different heat times, or forget a subset. Keep the observed outside coordinates fixed. Put

    f_R = E[F|R],   g = E[F|R,Y_A] - f_R,
    I_R = E[|g|²|R],    J_(e,R) = E[|grad_e g|²|R],    e in A.

Then, almost surely for each fixed heat vector on A,

    ||(J_(e,R))||_2 <= C(B+k)^2 k³ (I_R + 4 M² 2^(-k)).       (HJ7)

To check the isolated-link step, include the outside observation in the joint law before performing any integration by parts. For fixed complement and all interior variables the density in the links of A is exactly the Wilson conditional density, unaffected by R. The complement law given R need not have any Haar density. The HJ1 cancellation is conditional on it, since for an isolated edge every other differentiated factor is constant in that edge. The mark F-f_R is still constant in the free coordinates as a function and bounded by 2M. Thus HJ2–4 apply on this fibre with centering fixed through the whole heat segment. A countable dense set of directions and continuity suffice for simultaneous dualization. In particular the noise direction can be chosen after R is known, without a union bound.

Order disjoint cut batches A_i. Observe the prefix of batches at a common fixed time vector t and forget the suffix. Write R_i for the earlier observations. Let g_i be the new prediction minus the old one. These are actual orthogonal innovations even for the correlated cut law. Summing HJ7 gives

    sum_i E ||(J_(e,R_i))_(e in A_i)||_2
        <= C(B+k)^2 k³ (N(t)+4 number_of_batches M² 2^(-k))      (HJ8)

for a complete partition. These derivatives are of the prefix predictions, not of the final predictor repeated at every step. For U and V use the same R_i and the same chosen nonnegative directions before subtraction. By HJ5, perturbing only the newest batch inside each of these separate readouts by an R_i-dependent increment of Euclidean norm <=k^(-6) costs o(D_j) in the aggregate signed innovation sum on the witness calendar. The earlier observations in each experiment stay at t. One cannot iterate this conclusion as a claim about a fully perturbed prefix.

For clarity, calculate exactly the term missed by such an iteration. Fix a new batch A and prefix R (heat observations), and vary an earlier heat coordinate e. Write m=E[F|R], g=E[F|R,Y_A]-m, and s_e=grad_e log p(Y_A|R). Differentiating E[g|R]=0 gives E[grad_e g|R]=-E[g s_e|R]. Subtract the two CH2 derivatives of the prefix norms to obtain

    d_(t_e) E|g|² = -2 E|grad_e g|² + 4 E[g <grad_e m,s_e>].       (HJ9)

This is a signed interaction with the conditional likelihood of the next batch. In terms of the actual six-face score T_e in CH6,

    s_e = E[T_e | R,Y_A] - E[T_e | R].

For a fixed earlier e these are martingale differences as successive batches are revealed. Their squared norms sum to at most E|T_e|², in fact <=C_G beta by Haar integration of Delta_e W=0 and the bounded second log derivatives of the incident faces. This pays the entire suffix score variance per earlier link with no factor for the length of the reveal order. It does not decouple g from grad_e m. We next estimate that predictable factor without replacing a prefix gradient by its final value.

## HJ6. Bound the mixed term through the terminal predictor

For one earlier e, index the reveals after its batch by i, and write m_i for the prediction after batch i, g_i=m_i-m_(i-1), D_i=grad_e m_i, S_i=E[T_e|through i]. Let h denote the terminal prediction and J_e its terminal squared gradient norm. With B_e=sup |T_e|<=C beta, differentiating the marginal of the terminal observation law gives exactly

    D_i = E[grad_e h | through i] + E[(h-m_i) S_last | through i].

In particular E max_i |D_i|² <= 8 J_e+32 B_e² E h² by the L² martingale maximal inequality applied to the conditional expectations of |grad_e h| and |h|. For any stopping index j after e is revealed, the conditional expectation of the sum of future |S_i-S_(i-1)|² is <=B_e² by orthogonality. Stop on first crossing of |D_j|² above a threshold and integrate over thresholds. This proves

    sum_i E |D_(i-1)|² |S_i-S_(i-1)|² <= B_e² (8 J_e+32 B_e² E h²).

Cauchy now bounds the absolute sum of the mixed expectations in HJ9, before its factor 4, by B_e sqrt((sum_i E g_i²)(8 J_e+32 B_e² E h²)). This estimate has no raw cap or reveal length, and applies separately to the two physical marks. For many earlier links it still pays a sum of scalar bounds. The next improvement needs the off-diagonal covariances of the vector score increments against the predictable gradients. Squaring each component separately loses their gauge cancellation.
