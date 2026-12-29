# Native full-Haar adaptive collars, stationary fluctuation moments and connected local quantum expansion

2 December 2026. Continues #1557 at 700a1f72df7af27d483b8ec17a803c99bfa2c6b0. This is ordinary mathematical proof, not an Agda receipt or a proof of physical A/B. All conditional laws below are the actual one-step original Wilson Haar fibre with native coarse holonomies fixed; no good-domain truncation, no independence of interacting links, no assumed unconditional chessboard estimate on a conditional measure.

## 1. A general collar estimate on the actual native fibre

Use normalized matrix Frobenius norm |A|²=ReTr(A* A)/N and deficit d(g)=|I-g|²/2, with faithful unitary representation of a fixed compact connected simple group G. The root-tree chart fixes 15 tree and four selected crossing links per coarse cell. There are 45 independent free Haar variables per cell, and 96 positive plaquettes anchored per cell. Every free link belongs to six plaquettes. The short-path filling from YMClayNativeDyadicGoodFibreCoercivity20261202.md uses at most six plaquette occurrences per link, at most eight links per plaquette occurrence column, with every anchor in the starting root cell. Reuse the actual native path, not an assumed Laplacian.

For arbitrary fixed W let J(W) be its piecewise crossing-link section. Let V_e=U_e J_e^-1, with V_e=I on fixed links; all free V_e have product Haar reference. Write eta=max_P d(W_P), so d(J_p)<=eta. The telescoping relative plaquette product is a product of four signed conjugated V_e, followed by J_p. Unitary triangle and Cauchy-Schwarz yield d(U_p)<=5(sum_{e in p}d(V_e)+d(J_p)).

For a marked root cell take B_r to be its periodic l-infinity ball of radius r, v_r=|B_r|<=(2r+1)^4, D_r=sum free e rooted in B_r d(V_e), and T_r=D_{r+1}-D_r. All affected plaquettes (those containing at least one free variable from B_r) have their other free variables in B_{r+1}; there are at most 270 v_r of them. Denote their unscaled action by A_r. The local native path inequality gives D_r<=48 sum of d(U_p) for plaquettes anchored in B_r. The anchored plaquettes not affected have only exterior free variables in the shell. Subtract their action using the five-factor bound, six plaquettes per link and at most 96 v_r anchored faces. Thus on the entire compact domain

  D_r/48-30 T_r-480 eta v_r <= A_r <=30(D_r+T_r)+1350 eta v_r.

The upper inequality also bounds the action after replacing all interior variables by arbitrary new variables; T_r stays fixed. These are deterministic local inequalities and hold even at large W.

Condition on the exterior (the conditional density of the interior is proportional to exp(-beta A_r)). Write I_G(b)=int exp(-b d(g)) dH(g). The lower bound on the interior partition denominator is exp[-beta(30 T_r+1350 eta v_r)] I_G(30 beta)^(45 v_r). On the event beta D_r>=u and T_r<=delta D_r, delta=1/5760, use the other inequality for the numerator. After dividing, the exponential involving D_r and T_r is bounded by exp(-beta D_r/96) since 1/48-60 delta=1/96. Split this into exp(-u/192) exp(-beta D_r/192) and integrate the latter on the whole interior product Haar. This proves the conditional probability bound, uniform in the given exterior,

  P(beta D_r>=u, T_r<=delta D_r | exterior)
    <= exp[-u/192+1830 beta eta v_r] (I_G(beta/192)/I_G(30 beta))^(45 v_r).

The ratio is bounded uniformly for beta>=1: d has a unique identity zero and nondegenerate Hessian in the Lie algebra, so one-link compact Laplace gives I_G(c beta)~constant*(c beta)^(-dim G/2) for every fixed c>0. On the remaining compact beta interval the ratio is continuous and finite. No many-link partition ratio is assumed.

Put K0=1+beta eta. There is therefore a group-dependent A>0 such that the unconditional bound is exp(-u/192+A K0 v_r). A configuration with beta d(V_e)>t K0 has beta D_0>t K0. Take the FIRST radius with T_r<=delta D_r. It exists by the time the ball fills the periodic torus, and every preceding step gives D_{j+1}>(1+delta) D_j. On that event beta D_r>t K0(1+delta)^r. Union over the first radius, using v_r<=(2r+1)^4, gives

  P(beta d(V_e)>t K0)
    <= sum_{r>=0} exp[-t K0(1+delta)^r/192+A K0(2r+1)^4].

The supremum of (2r+1)^4/(1+delta)^r is finite. For t at least 384 A times this supremum and at least 1, the sum is bounded by sum exp[-t K0(1+delta)^r/384], which is at most exp(-t/384)/(1-exp(-t delta/384)) using (1+delta)^r>=1+r delta and K0>=1. Enlarge the prefactor to cover smaller t. Thus for all beta>=1, all M>=2, all W and every free link,

  P(beta d(U_e J_e^-1)/(1+beta eta)>t) <= C exp(-c t).

In particular when beta eta is bounded, every fixed rescaled local polynomial moment is bounded uniformly in volume. At rough W the estimate is only relative to scale beta^-1+eta and can be trivial. This is not a uniform bound around a minimizing field at arbitrary rough W.

## 2. Relative path filling about a general reference field

Now let U^0 be ANY root-fixed fine reference with the same selected coarse holonomies W. Let V_e=U_e (U^0_e)^-1 and R_p=U_p (U^0_p)^-1. Put zeta=max_p ||I-U^0_p||_op. The same exact ordered path filling expresses both U_e J_e^-1 and U^0_e J_e^-1 using the same list of signed fine plaquettes conjugated by their own prefix paths. Subtract the two products by telescoping; each factor difference is bounded in normalized Frobenius norm by

  |U_p-U^0_p| + 2 zeta |H_prefix-H^0_prefix|
  <= |R_p-I| + 2 zeta sum_prefix |V_f-I|.

For inverse plaquettes, the difference has the same unitary norm. Prefix paths are positive and reach the swap anchor within the original root cell, so all their starting edge roots lie in that cell; this follows from the parity stencil and remains true at periodic wrap. Each row has at most 30 prefix occurrences (six swaps, at most five steps), and each prefix column has at most 64*30=1920 occurrences (64 edge rows in its unique root cell). The Schur row/column bound gives operator norm at most 240 for prefix incidence. For any root cell set B, summing only rows rooted in B therefore gives

  (sum_{e rooted B}|V_e-I|²)^1/2
    <= sqrt(48) (sum_{p anchored B}|R_p-I|²)^1/2
       +480 zeta (sum_{e rooted B}|V_e-I|²)^1/2.

All fixed-edge deviations vanish. If zeta<=1/960, absorb the last term to obtain the deterministic LOCAL comparison

  D_B<=192 sum_{p anchored B} d(R_p).

This controls differences between two arbitrary fields with the same native W when the reference has small curvature. It is not obtained by comparing independently chosen gauges. The 48 and 240 bounds use the previously source-written exact stencil and its prefix estimate.

## 3. Construct the actual uniformly small-curvature saddle

At the piecewise section J(W) use local free variables exp(a_e) J_e with a_e in the real Lie algebra, and take the gradient in these coordinates. Let zeta_J=max_p ||I-J_p||_op. The local gradient at a=0 has sup norm <=C zeta_J (trace of a Lie-algebra insertion at identity is zero). The reference Hessian H_J has a uniform positive lower bound for sufficiently small zeta_J: differentiate the relative path estimate in section 2 at U=J; the resulting squared plaquette differential controls the squared free tangent norm with factor 192. In D²s the other term is a trace pairing of J_p-I with the second derivative of a unitary four-factor plaquette, bounded in sum by C zeta_J times the tangent norm squared, by the six-link incidence and local bounded derivatives. Thus H_J>=a I and H_J<=b I for group-dependent a>0,b<infty independent of W,M on a sufficiently small curvature domain. This is the earlier explicit constrained Hessian argument in normalized coordinates; it applies to the Lie subalgebra of a faithful representation.

The actual inverse H_J^-1 has uniformly bounded absolute row sums: use H_J^-1=(1/b)sum_{n>=0}(I-H_J/b)^n with norm contraction rho=1-a/b; H_J is range-one on the free-edge plaquette graph, and that graph has uniformly polynomial growth of degree four. The same proof gives a weighted row sum with a sufficiently small positive exponential weight. Uniformity does not require a translation-invariant background.

Write the local gradient as g+H_J a+N(a) with ||N(a)-N(b)||_infty<=C r||a-b||_infty on a sup ball of radius r; this follows from bounded local third derivatives and bounded plaquette incidence, independent of volume, and from N'(0)=0. If K bounds the inverse sup norm, take r small enough that KC r<1/2 and then zeta_J small enough that K||g||_infty<=r/2. The actual map a -> -H_J^-1(g+N(a)) is a contraction of that complete finite-dimensional ball. It constructs a stationary field U_*(W) with ||a_*||_infty<=2K||g||_infty. Its fine plaquette curvature zeta_* is <=C' zeta_J by local unitary telescoping. Shrink the coarse curvature threshold to ensure any subsequent smallness condition on zeta_*. All thresholds are group-dependent and independent of M. No requirement that W links are near identity, and no beta-dependent background threshold. This is an actual saddle for each W on that domain, not just a formal stationary point.

## 4. Stationarity cancels the linear terms globally and locally

Use the reference U^0=U_*(W). Let w_e=Pi_g(V_e-I), the orthogonal real projection onto the Lie algebra in the normalized matrix metric. The exact relative plaquette R_p is the ordered product of four signed V_e conjugated by the REFERENCE prefixes (not the U-dependent prefixes of section 2). For an inverse edge the conjugation prefix includes the inverse reference factor. Write L_p(w) for the sum of those signed conjugated Lie projections. Then

  |R_p-I-L_p(w)| <= C_G sum_{e in p} d(V_e).

Proof: near identity the normal component of V-I beyond its tangent projection is O(|V-I|²) by the smooth embedded group chart; V^-1-I has first derivative -w and the same second-order bound. Away from that neighbourhood the ratio to d(V) is bounded by compactness and faithfulness. In the four-factor product the remainder after its sum of linear factor differences is a sum of pairwise bounded products, using telescoping and Cauchy-Schwarz. Reference conjugations are isometries. The constant is uniform over all reference links and all relative variables. For SU2 in the quaternion vector chart it is explicitly 4 with this normalized norm.

Define the local real linear subtraction ell_p(w)=-ReTr(L_p(w) U^0_p)/N. It is exactly the plaquette first derivative along free left tangent w. Stationarity of the entire actual action gives sum_p ell_p(w)=0 for every w, including w formed by projections of arbitrary group configurations. Define

  a_p(V)=d(U_p)-d(U^0_p)-ell_p(w).

Since ReTr L_p(w)=0, the exact identity is

  a_p(V)=d(R_p)-ReTr((R_p-I-L_p(w))(U^0_p-I))/N.

Hence |a_p-d(R_p)|<=C_G zeta_* sum_{e in p} d(V_e). Moreover d(R_p)<=4 sum_{e in p} d(V_e) by four-factor unitary telescoping. Choose zeta_* small enough that 6 C_G zeta_*<=1/384, in addition to <=1/960. The local relative path bound yields

  s(U)-s(U_*)=sum_p a_p(V)>=D/192-6 C_G zeta_* D>=D/384.

In particular U_* is the UNIQUE global minimum of the full compact fixed-W fibre, not just the good chart. This proof also gives the uniform positive saddle Hessian by taking an infinitesimal free tangent. The finite-volume implicit function theorem gives smooth dependence of the saddle on W locally, using the positive constrained Hessian. This is on the fixed small-curvature domain with constants uniform in volume.

Now repeat section 1 using sum of a_p on the affected faces as the conditional action (all other terms are constants in the interior integration). The sum of the relative plaquette deficits on these faces is at least D_r/192-24 T_r, by section 2 and the outside-only anchored-face count. Subtract the error 6 C_G zeta_* (D_r+T_r) on all affected faces. The upper bound is (24+6 C_G zeta_*)(D_r+T_r). Therefore, on every interior configuration and arbitrary exterior,

  D_r/384-25 T_r <= sum_affected a_p <=25(D_r+T_r).

This is the decisive improvement: there is NO background-volume term and no assumed exterior good chart. The conditional action is allowed to have negative individual a_p; only these inequalities are used. Apply the collar proof with a=1/384, b=25, delta=a/(4b)=1/38400. After conditional normalization, a D_r-2b T_r>=a D_r/2 on the small-shell event, and splitting gives the ratio I_G(a beta/4)/I_G(b beta), bounded uniformly. The same union estimate proves

  P_{beta,W}(beta d(U_e U_*(W)_e^-1)>t)<=C_G' exp(-c_G' t)

for every beta>=1, every M and every W satisfying the FIXED sufficiently small coarse curvature bound. All sector integration is included. In particular each bad relative link outside a fixed chart has probability <=C exp(-c beta); all polynomial moments of rescaled local deviations are uniformly bounded. No small-probability claim for the event that an entire arbitrary volume is good is made.

## 5. All-order local polynomial moment expansion by exact Haar IBP

At fixed W in this domain translate the actual free Haar variables by the actual saddle U_*. Let tau=beta^(-1/2) and y_e=Pi_g(V_e-I). This is a smooth bounded global function and an invertible coordinate chart near V_e=I. X=y/tau. Use any orthonormal real Lie basis and index i by link and color. At the saddle, let H be the actual positive constrained Hessian of s in these coordinates, G=H^-1. It has the uniform inverse row sums established above, using the saddle coercivity and bounded local Hessian upper norm.

The uniform exponential tail implies that for each fixed p, all single-coordinate L^p norms of X are bounded uniformly; Hölder bounds arbitrary fixed finite products, regardless of their relative positions. For any fixed finite set of local links the probability of leaving the local chart is exponentially small in beta. Smooth local Taylor expansions at V=I have uniform coefficients and remainders for all W,U_* because the plaquette expression, group chart and its derivatives are fixed finite-dimensional smooth functions on compact parameters. At each individual link i, the left-invariant derivative L_i s has zero constant term by stationarity, and its first derivative in y equals H_{ij} because the left-vector-field coordinate matrix at identity is I. For any fixed expansion order m,

  tau^-1 L_i s = sum_j H_ij X_j + sum_{l=1}^m tau^l B_il(X) + O_{L^p}(tau^(m+1)),
  L_i y_j = delta_ij + sum_{l=1}^m tau^l A_jil(X) + O_{L^p}(tau^(m+1)).

Here the B terms are homogeneous polynomials of degree l+1 in the finite plaquette neighbourhood, the A terms of degree l in the same-link variables (zero for distinct links). All coefficients and their l1 sums per row are uniform. Taylor remainders in the chart follow from bounded higher local derivatives and the proven moments; outside the chart the compact derivatives are bounded, |X|<=C/tau, and the finite-neighbourhood exponentially small probability absorbs every fixed inverse power of tau. This justifies the stated L^p errors WITHOUT a global chart event.

For any polynomial P(X) of fixed degree and bounded sum of absolute coefficients, exact full-Haar integration by parts is

  E[(tau^-1 L_i s) P]=E[tau L_i P]
    =sum_j E[(L_i y_j) partial_j P].

For a marked coordinate i multiply by the i-th row of G and sum over the free indices. Uniform inverse row sums permit summing the local errors by Hölder and the triangle inequality. This gives the exact asymptotic recurrence with quantitative remainder

  E[X_i P]=sum_j G_ij E[partial_j P]
    +sum_{l=1}^m tau^l E[Q_il P]+O(tau^(m+1)),

where Q_il P=sum_{k,j} G_ik A_jkl partial_j P -sum_k G_ik B_kl P. For fixed l and bounded degree these map to polynomials of bounded degree and bounded coefficient l1 norm, with constants independent of volume and W. The free index sum may be large but its coefficient l1 norm is bounded. For a monomial P the derivative sum has at most its degree many nonzero marked indices. No combinatorial growth with the total free dimension enters this estimate.

This constructs ALL fixed-order moment coefficients by induction. Define M_0 to be Gaussian expectation with covariance G. For higher order set M_l(1)=0, l>0, and on a nonconstant monomial choose one factor X_i and let P be its remaining product. Define

  M_l(X_i P)=sum_j G_ij M_l(partial_j P)
             +sum_{q=1}^l M_{l-q}(Q_iq P).

At l=0 this is the usual Wick recurrence. At l>0 the first term lowers degree by two and the other terms lower perturbation order, so the recursion terminates with no unresolved moment at the same order and degree. Extend linearly using a canonical monomial ordering. Induct on perturbation order, and within it on degree, in the exact IBP recurrence. In the q-term use the induction through order l-q for the polynomial Q_iq P, whose degree is fixed though larger; summing its coefficient l1 norm preserves the uniform error. The first term uses lower degree at the same order. Consequently for every fixed m and degree d,

  E[P(X)]=sum_{l=0}^m tau^l M_l(P)+O(tau^(m+1)),

uniformly in volume, small-curvature W, and positions of the finitely many factors, with constant proportional to the coefficient l1 norm and depending on m,d,G. This is an all-order ASYMPTOTIC expansion of fixed moments, not a convergent perturbation series. In particular local linear-coordinate cumulants have Gaussian leading covariance G and all orders >=3 have O(tau) leading errors, uniformly for each fixed number of coordinates. Products of local smooth functions can also be expanded by Taylor with the same moment estimates.

## 6. Actual order-one integrated-action quantum Hessian, uniform pointwise error

At each fixed W in the small-curvature domain use independent coarse-link exponential coordinates and the original raw fine Haar domain. In the derivative of s with respect to a coarse direction h, hold the raw fine free links fixed; the saddle is used only for evaluating/expanding the conditional expectation at this background. For any h,k with bounded fixed support size and bounded coefficients, the local derivatives s_h,s_hk have uniformly bounded Taylor expansions about the saddle (even if the two supports move apart). Subtract the constant s_h(W,U_*) before taking covariance, and put Y_h=(s_h-s_h(W,U_*))/tau. Expand Y_h and s_hk through order three in tau, using the same finite-neighbourhood moment and exceptional estimates. The exact actual integrated-action identity gives

  beta^-1 D_hk Gamma_beta(W) = E s_hk - Cov(Y_h,Y_k)
     = a_0 + tau a_1 + tau² a_2 + tau³ a_3 + O(tau^4).

The error is uniform over M and this W domain for the fixed support-size and direction caps. The leading Gaussian term a_0 is the actual classical saddle Schur Hessian H_WW-H_WT H^-1 H_TW.

Identify the other coefficients by the ordinary finite-dimensional parameter-dependent Laplace expansion of the SAME compact integral at each fixed M,W: section 4 proves the unique global minimum and positive Hessian, persisting in a neighbourhood. The full integral has the expansion in C² (with a possibly volume-dependent error constant)

  Gamma_beta=beta s_*+(dim/2)log(beta/(2pi))+L(W)+O(beta^-1),
  L(W)= (1/2)log det H(W) - log j_W(0).

Here H is evaluated in smoothly translated orthonormal Lie charts at the saddle, with the local Haar density j_W(0) constant under translation; in fixed raw charts this is the earlier moving-saddle determinant PLUS the chart Haar correction. The two coordinate expressions agree by the Jacobian transformation rule. No independent gauge-ghost factor is introduced. The dimension and vacuum constants disappear under derivatives. At fixed M,W uniqueness of coefficients in the two expansions implies a_1=a_3=0 and a_2=D_hk L(W), including the actual full saddle response and Haar correction. The uniform error comes from the IBP argument, not from assuming the fixed-volume Laplace error is uniform.

Multiplying the displayed expansion by beta=tau^-2 yields the actual one-step quantitative local theorem

  |D_hk Gamma_beta(W)-beta D_hk s_*(W)-D_hk L(W)| <= C beta^-1.

Uniform in volume and fixed sufficiently small coarse plaquette curvature, for directions with bounded support size and coefficients. In particular the former vacuum local o(beta) result is upgraded to the full order-one quantum term with an O(beta^-1) POINTWISE remainder. This is not yet a bound in a spatially weighted Hessian row norm, nor a theorem for arbitrary rough W or for all actions along an RG history.

## 7. Connected coefficient localization and its exact limitation

For fixed finite volume the moment expansion coefficients just constructed are also the coefficients of the ordinary formal Gaussian Laplace expansion at the saddle (uniqueness of asymptotic coefficients, using the same local chart). The action beyond its quadratic term contributes local polynomial vertices of tau-degree at least one, and the log Haar density contributes one-link local vertices, with constant terms absorbed in normalization. At each fixed perturbation order there are finitely many orders/degrees and at most that many nonconstant interaction vertices. The coefficient of the joint cumulant of local polynomial marks is obtained by introducing a source per mark and taking the logarithm of the Gaussian generating integral, formally to the finite orders in question. Wick pairings factor over connected components; the exponential formula (partition of the labeled vertices into components, with factorials for indistinguishable interaction insertions) cancels disconnected vacuum pieces and all pieces failing to connect the marks. Thus only connected contractions remain.

Every free inverse line has bounded exponential weighted row and column sums, uniformly in W,M by the finite-range coercive Hessian. Local vertices have bounded coefficients and uniformly finite incidence, and external marks have fixed local support. Choose a spanning tree of each finite connected contraction and eliminate its interior vertex leaves using these row sums; bound unused inverse lines by their weighted sup norm. The triangle inequality transfers the exponential weight to a tree joining the marked supports, with a possibly smaller exponent depending on graph-distance convention and fixed vertex diameter. This proves exponential spatial localization of each FIXED perturbative connected coefficient, including the one-loop Hessian on the small-curvature domain, with uniform coefficient bounds. It is the actual finite-order Gaussian contraction, not a conjectural nonperturbative expansion.

The all-sector expansion error established in sections 5-6 is uniform in positions, but NO decaying bound in their separation was proved for that error. Summing a uniform O(beta^-1) error over an arbitrary lattice volume is invalid. Thus this cut supplies all fixed local moments, all fixed-order connected coefficient estimates and a local order-one quantum Hessian, but not the uniform weighted norm of the full interacting connected remainder. Also not paid: rough coarse backgrounds under the actual effective law, repeated non-Wilson effective actions and their stability, actual low-momentum quantum coefficient enclosure, physical running coupling, terminal coarse-law mixing and all continuum OS/same-H/nontriviality requirements. A and B remain open. No inference of physical mass gap from massive constrained Gaussian propagators.

## 8. Executed verification and source boundary

- scripts/check_ym_native_adaptive_collar_moments_20261202.py at 313ab1d031cd286d8b92ecff0cd6161822f8c74f: executed locally, 135748 exact integer/rational nonabelian S3 checks on native periodic sides M=2,3,4, four seeded arbitrary W and relative configurations each; 9217 exact adaptive-growth checks. Verifies both conditional-action brackets on the actual native stencil, not the continuous analytic integral estimates.
- scripts/check_ym_native_stationary_relative_plaquette_20261202.py at efde6d500823c1fc4319332cb148efbd4d4bb700: executed locally, 21695 exact rational SU2 quaternion assertions over 4096 seeded reference/relative pairs and antipodal controls. Verifies the relative product, linear subtraction identity and explicit global SU2 remainder bound. Does not numerically prove existence of the stationary field or verify the interacting asymptotic expansion.

Ordinary mathematical proof written above pending independent review and formalization. No new postulates, no Agda kernel receipt, no GitHub CI, no Clay promotion. The native path-filling certificates and earlier exact Haar chart are reused; a separate analytic Agda formalization must bind their actual physical group/Haar meanings. Group-parametric one-step estimate is not an all-group continuum result.
