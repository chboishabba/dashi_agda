# TG100 — actual endpoint swap affinity and the retained physical margin

13 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry PR #1589 head 9209762bcedde1f420bb8b197d6963adbf152f9d. Consume TG68 BC5, TG88 and TG99 OS3/OS8–9, in particular the last endpoint-likelihood guard in TG99 §8. Wilson, Confinement of quarks, Phys. Rev. D 10 (1974) 2445, DOI 10.1103/PhysRevD.10.2445; original joint plaquette moment and its reviewed donor provenance inherited at their stated scope. The tensor swap trace identity is ordinary reduced-density-matrix algebra; the endpoint application and estimates below are DASHI deductions, not Wilson's theorem. No new compulsory producer.

## EP1 — exact marginal affinity

Use the raw link Haar lift of the gauge-invariant finite-cutoff transfer (gauge projection included in the kernel); the nonnegative symmetric kernel k=K^L is the complete padded bridge, with Z=Tr K^(2L). Let pi(x,y)=k(x,y)^2/Z relative to raw slice Haar, and w=pi(x1,y1)pi(x2,y2). Swap a deterministic subset A of raw links between x1 and x2, at this one endpoint only; call the involution s_A. Leave y1,y2 alone. On the raw tensor product Hilbert space put rho=K^(2L)/Z, extending the physical operator by zero outside its gauge-invariant subspace if necessary. Integration over the two unchanged endpoints, with the full common normalization, gives

    affinity(w,w o s_A)
      = integral k(x1,y1) k(x2,y2) k(x1',y1) k(x2',y2) / Z^2
      = Tr[(rho tensor rho) S_A]
      = Tr[(Tr_(A^c) rho)^2].                           (EP1)

The second equality uses symmetry of the original kernel and the last uses the partial-swap trace identity on the raw link factorization. For the entire endpoint slice this is Z_(4L)/Z_(2L)^2. For a subset it is the purity of the raw reduced state, not the thermal purity of the physical Hamiltonian. No replacement by the full-history swap likelihood, no independence across links, and no derivative of a frozen projection.

## EP2 — direct original endpoint overlap bound

Choose m separated raw endpoint links in A, with disjoint endpoints, and a distinct spatial plaquette for each containing exactly one A-link, the selected link. This is possible for any subset of a deterministic separated inventory, e.g. one central link per spaced microscopic box with an internal face. The two endpoint histories are independent. The selected links in copy two have exactly product Haar marginal: independent gauge transformations at one endpoint of each disjoint selected link rotate them independently; the full original periodic law is invariant, including the temporal seam. This uses the RAW lift and is false for general tree-aligned free links. It need not hold after conditioning on the other links of copy two.

For the faithful normalized trace deficit d=1-Re tr, let p=Haar{d<=d0}. Under the original law, for every fixed distinct set of r chosen faces the probability all are bad (d>d0) is <=q^r, q=min(1,exp(C_G-theta beta d0)), by the admitted original joint moment. Under the pushed-forward law w o s_A, the corresponding first-history face products are formed from unchanged first-history links and one independent Haar second-history link each. Conditional on the first history these products are independent Haar, including reversed orientations and arbitrary surrounding holonomies. The event T that at least ceil(m/2) of the selected first-history faces are good thus obeys

    P_original(T^c) <= 2^m q^(floor(m/2)+1),
    P_swapped(T) <= 2^m p^ceil(m/2).

Splitting the affinity integral on T and applying Cauchy gives

    affinity(w,w o s_A)
      <= min(1,2^(m/2)[q^((floor(m/2)+1)/2)+p^(ceil(m/2)/2)]).   (EP2)

For a fixed compact connected positive-dimensional group and faithful finite-dimensional representation, d has a nondegenerate quadratic minimum at identity (injective Lie-algebra representation), and identity is its only zero. Haar smoothness in normal coordinates gives p<=C_G d0^(dim G/2) for small d0. Set d0=beta^(-1/2); q decays exponentially in sqrt(beta). Consequently for sufficiently large beta the RHS is <=2 exp(-c_G m log beta) with c_G>0. All plaquettes used are original spatial faces of the actual endpoint slice, with no bound on the differentiated bridge kernel. The comparison needs no spatial weak-coupling interval. This is stronger than a constant-rate raw overlap estimate but is partly a gauge-redundancy effect; it does not contradict TG99 §8 in a tree chart.

## EP3 — signed endpoint predictions under the same quotient

For a fixed finite swap group C on the separated endpoint inventory write P for conditional expectation on its invariant sigma field under w and W(x)=sum_(g in C) w(gx). Define R(x)=1-w(x)/W(x), the posterior probability of selecting another orientation given x. For any real F on the paired endpoints, the exact two-draw conditional variance identity and symmetry under (x,g)->(gx,g^-1) give

    ||(I-P)F||²
      = (1/2) integral w(x) sum_g [w(gx)/W(x)] [F(x)-F(gx)]²
      <= 2 E_w[F² R].                                  (EP3)

Also E_w R <= (1/2) sum_(g!=1) affinity(w,w o g) by W>=w+w(gx). For p0>1 and conjugate q0,

    ||(I-P)F||² <= 2 ||F||_(2p0)^2
      [min(1,(1/2)sum_(g!=1) affinity(w,w o g))]^(1/q0).  (EP4)

Thus an actual normalized marked moment can replace a supremum if available; do not assume it uniform in late j. Apply to F=u(x1,y1)-u(x2,y2), H=v(x1,y1)-v(x2,y2) with u,v the TG68 endpoint predictions of the literal U,V. Time translation gives zero means of U,V; hence E_j=||F||²/2 and D_j=||H||²/2. Orthogonality gives exactly

    E_j-delta D_j =
      (||PF||²-delta ||PH||²)/2
      + (||(I-P)F||²-delta ||(I-P)H||²)/2.                (EP5)

With the OS9 deterministic block code of length l>=log²(1/a) and rate R_code, each active block has at least l/4 swapped links and EP2 bounds its overlap by 2 exp(-c_G l log(beta)/4). The same direct-sum sum as OS9 yields <=2[(1+exp(-(c_G log(beta)/4-R_code log 2)l))^B-1] for the sum of nonidentity affinities. At fixed physical geometry with polynomially many blocks and polynomial mark caps, projection errors are superpolynomial along beta->infinity; for fixed j with nonzero inner limiting D_j they are o(D_j) in that ordered inner limit. This pays the removed endpoint orientation component on the ACTUAL padded endpoint law. It leaves the retained signed difference in EP5 untouched. It cannot be iterated by assuming angles of different projections. A physical bound uniform in j on the retained difference is not supplied.

## EP4 — why the purity estimate is not the terminal producer

There is an elementary independent-factor diagnostic. Take a strictly positive finite transfer K_fast on two d-state registers with dominant normalized vector close to d^(-1/2) sum_i |i,i> (add positive off-diagonal amplitudes to the vector and a small positive identity term to its rank-one outer product). The reduced state of the first register has purity arbitrarily close to 1/d for fixed positive bridge length by continuity. Tensor with a two-state positive symmetric transfer K_slow with eigenvalues 1 and lambda in (0,1), and take the diagonal mark h=diag(1,-1) on the slow register. The exact BC5 spectral ratio is (1-lambda^b)^2/lambda^b, independent of K_fast or the outer pads. It tends to zero as lambda->1. The partial endpoint purity on the first fast register can be arbitrarily small simultaneously. This is a finite transfer diagnostic, not a four-dimensional Wilson counterexample. It illustrates that raw endpoint overlap does not control the neutral slow spectral weight.

The next decisive step remains the actual retained signed physical response in EP5, or any existing direct sufficient L5/P.408 producer. Do not add a new mandatory purity or code theorem. Both Clay flags remain false; A/C, source/group correspondence and independent acceptance retain their separate scope.

Validation: scripts/check_ym_endpoint_swap.py ran locally: 28,360 exact assertions PASS (non-Abelian S3 plaquette gauge marginals and single-link replacements, binomial tails, exact posterior variance algebra, finite reduced-purity trace). These are exact controls of the displayed finite identities, not equilibrium Wilson integration, inherited moment verification, continuum proof, Lean/Agda kernel replay or independent acceptance.
