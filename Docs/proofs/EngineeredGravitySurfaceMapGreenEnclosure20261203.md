# W64 — Exact exterior surface map: Green enclosure

## Scope and dependencies

Continuation of W62 and W63 at PR #1547, W63 head 26fed64560bbfcfca623f29395c760abbef02b51. This is a mathematical boundary-map enclosure for the conditional static neutral background. It does not certify the interior matching root, complete radial coercivity, or physical admission. W63 source blobs 08b233a5321ce2832710059a7a927ade21081a14 and 23b4de06ee4d80677532bebd0d2662c67541ca35 retained.

## Exact Green identity and interval invariant

Use W62's existing exterior solution on x=r-1 >=0, y=r q, y(0)=.001, mu=.2, and its global boxes 0<=y<=Y exp(-kx), |y'|<=Z exp(-kx), m_s<=m<=M, where Y=.0014, Z=.0004, k=.1, M=.0001. W62 proves existence and uniqueness in this box for admissible surface mass. Set F=1-2m/r, B=(2m/r²-rV)/F, and t=y'-q. Then y''-mu² y=H, with
H=y[(V'(q)/q-mu²)+mu²(1-F)]/F-B t.
The quotient at q=0 is its continuous limit. W63's tuned numerator Taylor enclosure gives this quotient without division by q, using d/q=(alpha/f) times the enclosed Taylor series for expm1(alpha q)/(alpha q). The exact potential also satisfies .0357 q²/2 <= V(q) <= .0403 q²/2 by W62. This avoids an artificial negative lower endpoint of d near q=0. The global H bound H0 exp(-kx) is the W62 bound.

Write L(x)=int_0^x exp(-mu(x-s)) H(s) ds and R(x)=int_x^infty exp(-mu(s-x)) H(s) ds. The reflected Green kernel gives
y=.001 exp(-mu x)-(L+R-exp(-mu x)R(0))/(2mu),
y'=-.001 mu exp(-mu x)+(L-R-exp(-mu x)R(0))/2.
In particular D_s(m_s)=-.001(1+mu)-R(0).

On uniform cells of width h, set e=exp(-mu h), c=(1-e)/mu. If H_j is a whole-cell enclosure, L_{j+1} belongs to e L_j+c H_j and R_j belongs to e R_{j+1}+c H_j. At the final point x=50 enclose R by the symmetric interval of radius H0 exp(-50k)/(mu+k); no infinite tail is omitted. For intermediate points within a cell use e_interval=[e,1], c_interval=[0,c]. The Green identities then give whole-cell bounds for y,y'. Enclose m' = F t²/4+r² V/2 by interval arithmetic and propagate the corresponding integral enclosure of m across the cell. Nonnegative m' allows the hull of the endpoint boxes to enclose intermediate mass. Intersect each new whole-cell box with the old one. Induction from W62's exact solution box proves every intersection contains the same exact solution uniformly over the surface-mass parameter interval. No unvalidated fixed-point convergence assumption is needed to justify a finite number of enclosure passes. The analytic global tail bound remains unchanged.

## Executed bounds

Local script scripts/check_engineered_gravity_w64_surface_map.py, exact Git blob bde592e213bf61e2eb9a0fadb7fea2ccb6204281, fetched from commit 56f40803d6d181b5fba0227c18bed29f1203e3f9 and SHA matched. The first local attempt failed at the q=0 potential interval guard; corrected using W62's analytic potential enclosure. Runs reached PASS markers for 500 cells / 8 passes on mass [.000074,.000075], 2000 cells / 8 passes on [.000073,.000076], and 8000 cells / 8 passes on the latter wider interval. The 8000 run was repeated and produced identical printed bounds and final PASS markers. Container interface returned timeout rather than process exit receipt on the latter invocations; do not claim observed zero exit for them. The outputs were read directly from local logs. All cell and bound decisions use exact outward-rounded integer arithmetic; printed decimals below are conservatively rounded outward.

500: Robin correction [1.0252723430e-6,1.2477877004e-6].
2000: Robin correction [1.1058201505e-6,1.1645854005e-6].
8000: Robin correction [1.1265215205e-6,1.1437784072e-6].
Thus on [.000073,.000076], D_s belongs to [-.001198873478480,-.001198856221592]. Width <=1.7256888e-8, about 2470 times smaller than W62's diameter 4.2617e-5. Both W63 mode-3 and mode-4 1600-cell mass endpoint boxes are strictly inside this parameter range.

## Matching diagnostic and remaining certificate

For surface-matched data A_s=exp(nu_s) sqrt(1-2m_s), and q'_s=zflux_s/A_s. Scale residuals by (.001,.0001,.001). Using outward-decimal hulls of the W63 printed endpoint boxes and the 8000-cell surface enclosure, exact interval operations give the following conservative residual boxes:
mode 3: [-.000158947,.000155755], [-.000093512,.000095566], [-.000161473,.000161086].
mode 4: [-.000158935,.000155745], [-.000093194,.000095239], [-.000161180,.000161345].
These are a compatibility diagnostic conditional on W63's prior enclosures, not a simultaneous zero, not a proof of a root within the W63 parameter boxes, and not a validated Jacobian.

The next proof should use parameter-correlated transport of the three residuals. In scaled parameter coordinates p, let B be an approximate inverse of the residual map. For a cube ||p-p*||_infty<=h, it suffices to enclose the center residual and an incremental remainder uniformly so that
||B R(p*)||_infty + sup_{p in cube} ||(p-p*)-B(R(p)-R(p*))||_infty < h.
This is the W61 Brouwer self-map criterion in centered form. An interior interval variational enclosure plus a Lipschitz bound for the exterior surface map suffices; the exterior map need not be differentiated. Freeze the exact parameter cube before applying coefficient bounds; W63's kinetic a0 certificate is conditional on its selected parameter boxes and must not be silently transferred to another cube. No such incremental inequality is yet certified. Following a matched root, re-enclose kinetic coefficients, freeze invariant fits and certify residual matrix and scalar complement bounds for W58, then address nonspherical Hamiltonian and dynamical stability. W54 prepared family, W42 equilibrium, actual spectrum/rates and receiver/work remain independent open gates. No CI, formal kernel run or physical promotion.
