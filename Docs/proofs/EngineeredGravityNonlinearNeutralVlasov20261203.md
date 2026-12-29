# W48 — Neutral nonlinear Einstein–scalar–Vlasov numerical continuation (3 Dec 2026)

Scope: finite-domain spherical static numerical equilibrium of the conditional W41 four-dimensional effective theory. Neutral paired opposite KK charges; geometric gauge field identically zero. Not the W42 current-bearing torus, a globally certified solution, an induced-gravity compactification, or a physical device. W47 head 6428a8288a293940b89e38da78ea203d13283f96 and checker b1868c22c1a25e3a8a0ba2d75fc0eff3f930250b inspected; existing KKCasimirMinkowskiPhotonSourceMaxCut20261024.md blob 145c132fcee147ce2e119a0d97da86d1e21a24c4 recovered. Prior art: static Einstein–Vlasov energy ansatz and spherical equations, Andréasson, https://doi.org/10.12942/lrr-2011-4; radion vacuum donor attribution retained. This is a targeted source audit, not exhaustive cross-PR search.

## Common equations and finite matching

Use dimensionless length R, q=phi/M4, energy density normalized by M4²/R², 8pi G4=1 in these units. Einstein metric -exp(2nu) dt²+dr²/F+r²dOmega², F=1-2m/r. Local particle energy e=sqrt(m_KK(q)²+p²), conserved energy E=exp(nu)e, each species distribution C/2*(Ecut-E)_+. Opposite charges and equal distributions cancel the geometric gauge current exactly. Local moments rho=int f e, pmat=int f p²/(3e), S=int f m_KK m_KK'/e. The worldline mass law is W46 with w=1/2. Stationary Vlasov follows from conservation of E; the matter pressure identity is dp_mat/dr=-(rho+pmat)nu'-S q', by differentiating the momentum primitive. The scalar equation then cancels the exchange in the total stress divergence. With spherical symmetry, the remaining angular Einstein equation follows analytically from the radial Einstein equations and total conservation on a regular smooth domain; no independent numerical angular residual check was performed.

m'=r²(rho+F q'^2/2+V)/2;
nu'=(m/r²+r(pmat+F q'^2/2-V)/2)/F;
q''=(V'+S)/F-(2/r+nu'+F'/(2F))q'.
These equations are nonlinear in the metric. Integrate interior and exterior as two coupled collocation domains. Set matter edge r=1, q(1)=qe=.01 f, nu(1)=0 (time gauge), Ecut=m_KK(qe), solve for positive C. Match all four unknowns q,q',m,nu at the edge. At epsilon use leading regular central expansions q'=epsilon*(V'+S)/3, m=epsilon³*(rho+V)/6; at outer radius L use the approximate flat Yukawa Robin condition q'+(mu+1/L)q=0. Numerical matter-support checks inside/outside, F>0 on sampled grids. The center and infinity are truncated, not certified. The asymptotic lapse normalization remains a constant time rescaling; m(L) is a finite-radius mass parameter, not certified ADM mass.

## Recovered nonlinear vacuum

Original donor J(b)=ell*b+[-9+12 W(z0 b)]/b^4, W(z)=sum_{n>=1} exp(-nz)(1+nz+(nz)^2/3)/(n^5 zeta(5)). Use 64 winding terms, root W(z0)-z0 W'(z0)/5=.75. Recovered z0=1.697521711116508, ell=1.142668253670263, J''(1)=23.619407162951674. Use W41 b=1+expm1(sqrt(2/3)q)/f and conformal prefactor exp(-2 sqrt(2/3)q). The dimensionless potential is mu² f²/( (2/3) J''(1)) times this prefactor times J(b); thus V''(0)=mu². This is the original donor vacuum shape transplanted into the selected 4D augmentation, not a new computation of the induced theory's quantum spectrum. Use degree-18 Taylor series for J with tuned zero constant and linear coefficients. Sampled comparison to direct sum at 51 points |b-1|<=.07: max absolute value discrepancy 3.582e-15, derivative 1.155e-14. No analytic truncation bound. Actual model parameters remain conditional, and mu=.2 or 1 means range comparable to source radius, not the earlier long-range Earth scalar model.

## Executed results

Local OPENBLAS_NUM_THREADS=1 timeout 90 python /mnt/data/w48.py printed PASS for three nonlinear configurations, six BVP solves. Coarse epsilon=1e-5,L=35,tolerance=1e-6,32-point momentum quadrature; fine epsilon=5e-6,L=50,tolerance=1e-8,64-point quadrature. Compared qcenter, amplitude C, m(L), sampled max compactness 2m/r, and edge scalar/tensor lapse-gradient ratio; maximum relative difference 2.755e-9 across these quantities and cases. These are simultaneous refinement diagnostics, not separately isolated error bounds. Maximum fine collocation RMS residual 9.999e-9. Fine values (f,mu,qcenter,m(L),max compactness,edge scalar/tensor ratio):
.1,.2,.0038488195518331485,.0001423437495343739,.0004343956470715646,3.436430279862737
.1,1,.006786253957315878,.00031108198746604497,.000977204294184167,2.6090742842926766
.3,.2,.01161559299723346,.001078138105181592,.0032968530501904054,1.3595324977980865
Outer q values respectively 1.11152e-9,1.05360e-26,3.33026e-9. The exact checker Git blob 7b51dd717ae5ee5a9f32473c8baaa1d379da56bc matches the remote file scripts/check_engineered_gravity_w48_einstein_vlasov.py. No CI or formal kernel acceptance.

The neutral p5=0 receiver uses the Jordan metric A²gE. Its initial local inward release acceleration relative to a static Jordan observer is c² sqrt(F)/(R A) times (nu'-q'/sqrt(6)), with positive sign interpreted inward. At the matter edge, both terms are positive in the three numerical fixtures. The reported ratios split the two lapse-gradient terms, not independent exact gravitational forces or changes to Earth's gravity. No physical radius, measured G, or spectrum fitted. The W47 positive dilation curvature is not automatically inherited by a metric-constrained perturbation.

## Remaining P0

Neutral numerical nonlinear metric gate inhabited at finite domain, not a certified globally regular asymptotically flat solution. Next: asymptotic and central enclosure with separate convergence tests, full constrained energy-Casimir stability (including charge-antisymmetric perturbations), actual spectrum and same-action source/receiver normalization. Nonzero meridional-current equilibrium remains independent and open; neutral matter has zero gauge stiffness mechanism and is not W42 source closure. Physical operation and work remain open. Keep all 12 programmes and 36 terminal gates; no physical promotion.
