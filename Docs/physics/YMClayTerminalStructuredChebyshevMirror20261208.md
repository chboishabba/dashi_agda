# P.56 — structured periodic Chebyshev mirror and spectral edge

8 December 2026. Johl Brown/DASHI research direction and source-specific synthesis; distinct JMD, meta-introspector, Wilson/Luscher/Balaban and reviewed donor provenance retained. Classical Chebyshev and positive spectral calculus credited separately. Entry #1557 2092b5853322ab7fab7e9e24d2a81d188be2e1b1. Preserve [P.55](YMClayTerminalChebyshevWindow20261208.md), P.54, P.51 and P.18.3 selected ordered actor. This is not an interacting gap proof.

## P.240 — exact paired polynomial defect
Let b=W/4, h=W/(2n), rho=exp(-ell*m), p_n(E)=exp(-b E) T_n(2 exp(h(m-E))-1). At actual mesh use rounded b,h,ell and W=2nh (the bounds below allow arbitrary positive b). Set P=a(L-2t0-d). The actual direct pair measure nu_a^+ has weight A q^t0 (1-q^d) and mass <=K(t0), E=-log(q)/a. P.231 direct and mirror outer products give
 D_a = int (F_n(E)-R_n(E)) dnu_a^+(E),
 F_n=(exp(-ell E)-rho)|p_n(E)|²,
 R_n=exp(-P E)(exp(ell E)-rho)|p_n(-E)|².
The negative polynomial argument is the complementary periodic arc, not an inverse physical transfer. Maintain full midpoint/blank-arc admission. Unequal positive transfer pairs only.

## P.241 — protected compact soft band
Fix 0<alpha<=delta<u<m. For x>0, A(x)=arcosh(2 exp(hx)-1), A'(x)=h/sqrt(1-exp(-hx))<=h(1+1/sqrt(hx)), using exp(y)>=1+y. Since log cosh(n A) has derivative <=n A', integrate over [m-E,m+E] for E<=u. Including base time, the log squared polynomial ratio is <=[4b+4nh(1+1/sqrt(h(m-u)))] E. The derivative of log((exp(ell E)-rho)/(exp(-ell E)-rho)) is bounded above on [0,u] by ell exp(ell u)/(1-rho)+ell/(exp(-ell u)-rho), and the log ratio is zero at E=0. Thus R_n(E)<=F_n(E) exp(-(P-C_n)E) for E<=u, with
 C_n=4b+4nh(1+1/sqrt(h(m-u)))+ell exp(ell u)/(1-rho)+ell/(exp(-ell u)-rho).
If P>=C_n+log(2)/alpha then F_n-R_n>=0 throughout [0,u] and >=F_n/2 on [alpha,delta]. C_n=O(sqrt(n)) with fixed physical W,b,m,u,ell.

## P.242 — complete remaining-sector bound
Integrating A'(x) gives arcosh(2 exp(y)-1)<=y+2sqrt(y), y>=0. Therefore R_n(E)<=exp(Wm-(P-ell-2b-W)E+4sqrt(n W(m+E)/2)). For E>=u, use m+E<=(1+m/u)E and sqrt(E)<=E/sqrt(u). Put
 B_n=ell+2b+W+4sqrt(n W(1+m/u)/(2u)).
For 0<eps<=1, P>=B_n+(Wm+log(1/eps))/u ensures R_n<=eps for E>=u. The direct defect there is >=-rho, by P.55 hard amplitude and soft sign. With both period conditions and the original midpoint admission,
 A_n(delta) nu_a^+([alpha,delta])/2 <= D_a+(rho+eps)K(t0).
Here A_n(delta)=(exp(-ell delta)-rho) exp(-2b delta) T_n(2exp(h(m-delta))-1)^2. This uses original actual finite period, no coefficient-norm estimate. At fixed compact band and eps the sufficient complementary physical period is O(sqrt(n)); equivalently n=O(P²) with suitably small constant and sufficient period. No uniform all-band claim at alpha=0 or u=m. This improves the sufficient mirror-only schedule, not raw coefficients or generic localization errors. Ordered limits remain unchanged; no joint source convergence follows from this estimate.

## P.243 — exact continuum edge exponent
For a finite nonzero actual positive decrement measure nu without a zero atom, let E_*=inf supp nu (ignore any endpoint at infinity). If E_*<m, P.237 yields a lower exponent >=4 sqrt(W(m-delta)/2) for each delta in (E_*,m) with positive mass on (0,delta]. For the upper bound discard nonpositive hard contribution and bound the soft factor by its value at E_*, dropping the base exponential if desired. Use cosh(x)<=exp(x) and arcosh(2exp(y)-1)/sqrt(y)->2 as y->0. Let delta decrease to E_*. If E_*>=m, D_n<=0 identically. Hence
 lim_(n->infty) log(1+max(D_n,0))/sqrt(n)=4 sqrt((W/2) max(m-E_*,0)).
Zero measure or only infinity endpoint is vacuous (exponent zero), not noncollapse. A finite positive exponent thus bounds the bottom of actual support, not just a binary witness. A common exponent upper bound gamma gives E_*>=m-gamma²/(8W) provided the latter is positive. No actual interacting gamma derived. P.53 free comparator remains a countercontrol.

## P.244 — terminal cut and acceptance
P.42/P.171–174 already remove auxiliary gauge redundancy and identify invariant quotient pair angles; P.79–85 already identify exact separator refresh and physical retained margin. Neither supplies the actual invariant retained interaction estimate. P.52 fixed-depth localization is not a physical mixing bound. Next producer remains the actual signed Chebyshev defect on original retained law or the existing physical invariant-cycle/retained BP alternative, with common physical mass, selected-actor attachment, noncollapse and independent acceptance. Do not introduce another synthetic physical actor. This tranche pays only structured mirror and exact edge-exponent receivers. [Local checker](../../scripts/check_ym_structured_mirror.py): 624 controls PASS (144 exact rational identities, 480 70-digit numerical probes), executed blob 3d2a145d9f70faa63f9be2736a317cfcdf27a6a3. No Agda kernel, continuous Wilson integration, CI, master change or merge; both Clay completion flags remain false.
