# TG146 — literal three-slice temporal endpoint orientation orbit

14 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry #1589 785f8db153d72a2d2be52a7ead174a2ef57d4a4f. Reuse [TG145 LA1–3](YMClayP408LocalAcceleration20261214.md), [TG143 TB2](YMClayP408TerminalBandCut20261214.md), [TG144](YMClayP408ReflectionParity20261214.md), [TG100–101](YMClayP408EndpointSwapPurity20261213.md), TG68 and GS1. Wilson DOI 10.1103/PhysRevD.10.2445; Lüscher DOI 10.1007/BF01614090; Brown–Woch DOI 10.1103/PhysRevLett.58.2394 (related overrelaxation, not a mixing theorem). Classical Walsh parity and conditional expectation. New DASHI specialization is the linkwise temporal endpoint orbit of the original three-slice insertion, with a common middle conditional law and exact outer likelihood parity. Distinct from a replica swap of independent histories. Retain JMD, donor, meta-introspector and reviewer attribution.

## EO1. Forward: remove the middle orientation dependence exactly

Use LA1's l=u+b-1,r=v+b-1, L=l+r+2, common original Z=Tr K^(2L). Work with real invariant slice marks on the admitted gauge-invariant Wilson carrier, positive transfer and original faithful unitary plaquette representation. Denote the outer pins p,q, central triple x,z,y. On the two central temporal steps, condition on the actual temporal frame choices and express x,y in the z frame. The positive spatial half factor is M, and electric link weight c(g) is inversion-even and central. The conditional middle density has unnormalized factor

    M(z)^2 prod_e c(x_e^-1 z_e)c(z_e^-1 y_e).

For each spatial link, interchange x_e and y_e independently. Inversion symmetry makes the two factors exchange; their product is unchanged. Therefore the entire middle partition B and conditional middle mark m_h are invariant under every such interchange, at arbitrary spatial coupling and for the full interacting M(z)^2. No independence of the middle spatial links, no approximation of the magnetic force, no integration of an isolated loop instead of the full mark. For the literal Wilson exponential this factor depends on the endpoint matrices through their sum in the representation. The actual unordered pair, not just that sum, is retained for the exterior weights.

The gauge-integrated formulation follows by Haar change of variables transporting both endpoint arrays into the middle frame on the two steps, with the separately gauge-invariant outer kernels K^l(p,x),K^r(y,q) (l,r>=1 here). Retain the temporal frames if using an unaveraged raw representative. The rest of the original period is untouched. This local aligned statement is not a global temporal-gauge choice on the periodic circle.

Given the per-link unordered pair O and the two outer pins, let sigma be an orientation in its product orbit (omit identical-pair stabilizer bits), with x_sigma,y_sigma the assigned endpoints. Product Haar reference is invariant under the swaps. Thus the actual conditional orientation weight is proportional to

    W(sigma)=K^l(p,x_sigma) M(x_sigma) M(y_sigma) K^r(y_sigma,q).

B cancels from this conditional normalization because it is constant on the orbit; B must still be kept in the O marginal. For fixed O only one interacting middle integration is needed for all orientations. This does not make the outer orientation sum inexpensive or independent.

## EO2. Separate all even and odd spatial loop terms before estimating

For a literal loop with distinct links, put m_e=(rho(x_e)+rho(y_e))/2 and d_e=(rho(x_e)-rho(y_e))/2 in traversal order, taking adjoints on inverse traversal. Its endpoint marks have exact Walsh expansions

    h(x_sigma)=sum_I h_I(O) chi_I(sigma),
    h(y_sigma)=sum_I (-1)^|I| h_I(O) chi_I(sigma).

Here h_I is the original ordered normalized real trace of the product with d factors on I and m factors elsewhere. Repeated links also allow this expansion with repeated sign powers reduced mod 2. This is a multilinear identity, not a small-curvature expansion. Spatial plaquettes have degrees 0,2,4 in the sum and 1,3 in the difference; enclosing six-edge loops preserve their respective higher degrees. General real invariant h still has even and odd parts by global orientation reversal, without a finite local Walsh bound.

At fixed O, define the actual central acceleration and velocity readouts

    a_h(sigma)=h(x_sigma)+h(y_sigma)-2 m_h(O),
    v_h(sigma)=(h(x_sigma)-h(y_sigma))/2.

Then a_h=2(sum_even h_I chi_I-m_h), v_h=sum_odd h_I chi_I. This evaluates LA2's combined U+F before squaring. There is no need to form or bound its separate electric and magnetic cross Gram on this realization.

## EO3. Exact paired outer likelihood and bidi receiver

Pair each orientation sigma with its global reversal -sigma, which exchanges x,y. Let mu_plus be the conditional distribution of the unoriented pair [sigma] with mass proportional to W(sigma)+W(-sigma). Choose one representative and set

    tau=(W(sigma)-W(-sigma))/(W(sigma)+W(-sigma)).
    tau=tanh((log K^l(p,x)+log K^r(y,q)
              -log K^l(p,y)-log K^r(x,q))/2).

The spatial endpoint product cancels EXACTLY in the log ratio; it still enters mu_plus. The interacting middle density was already paid in EO1. Consequently on the same O and pins,

    E[a_h | O,p,q] = E_mu_plus a_h,
    E[v_h | O,p,q] = E_mu_plus (tau v_h).

The latter is independent of the representative. When the orbit is trivial take tau=v_h=0. Pairing at equal pads and equal pins gives tau=0, but it need not vanish on general outer pins. With pi the original TG68 outer endpoint square-kernel law, integrate over the actual O posterior and write bar a(p,q), bar v(p,q) for these two conditional means. Their norms are exactly ||A|| and ||V|| in LA1, respectively, in the common period normalization. The entire reflected velocity and acceleration Grams for a family of marks are therefore Gram(bar v_i,bar v_j) and Gram(bar a_i,bar a_j), not local equal-time moment Grams.

One additional necessary slow-witness estimate follows by Jensen:

    ||V||² <= E_period [tau² v_h²].

The expectation uses the actual O and paired-orientation posterior and outer pins; tau depends on those pins. Since 1-sqrt(1-tau²) is between tau²/2 and tau², the right side is at most twice the actual v_h²-weighted outer swap-affinity deficit (NOT an unweighted purity deficit). On a backward witness with E/D<=epsilon, LA1 gives

    b² E_period[tau² v_h²] >= (1-epsilon/12) D,
    b⁴ || E_period[a_h | p,q] ||² <= epsilon D.

The first inequality is a surviving weighted odd response requirement, the second an almost-cancelled even response requirement. They hold together for the same mark and same posterior. On sufficiently soft admitted bands epsilon may be made small by TB2, with the stated ordered limits. The forward attack is now on the actual paired outer orientation law and the common middle conditional mean: exclude that combination with a common per-G constant, or bypass by direct P.408. A sufficient inequality is b²||bar a||²>=c_G||bar v||² on the actual witnesses. No independent bound on tau, individual Walsh coefficients, auxiliary redraw gap, or electric/magnetic angle is required. In particular the local even and odd Walsh spaces alone cannot give that inequality: a constant or weak outer bias changes the velocity, and even acceleration still has its genuine conditional subtraction. The earlier TG145 finite mixed-mark countercontrol remains. Do not substitute raw v_h² for the squared conditional mean as an equality.

Scope: this is a literal local orientation weld for slice marks at finite cutoff, not a uniform collective Wilson estimate, general temporally extended mark theorem, or proof of mass gap. General path marks retain LA1 only unless a literal orientation construction is supplied. The TG141 60-row completion crosswalk and all flags remain unchanged.

## Verification

Executed locally with OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 timeout 90s python scripts/check_ym_temporal_endpoint_orbit.py: 1800 exact rational assertions PASS. Executed Git blob d754dfe05696b99474c4305301314da6286785f0 matches remote readback. Twelve fixed outer-pin/orbit fixtures of the seven-link two-square Z2 Wilson-weight model, all 128 middle configurations per orientation, shared-edge and six-loop signs, outer likelihood ratios, paired means and conditional Cauchy controls. This is a fixed-frame finite group diagnostic, not continuous 4D Wilson integration. Independently reran TG144 locally: 28665 exact rational assertions PASS, blob db91c68df4c20ec1710507e151583c8eaa07b1c5. No Lean/Agda executables available; no kernel acceptance, CI, subagents or master mutation. Both Clay flags false.
