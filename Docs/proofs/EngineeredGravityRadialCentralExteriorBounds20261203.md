# Regular-center and vacuum-tail bounds for the original projected radial form — 3 December 2026

Source: EngineeredGravityRadialComplement20261203.md (66b18df2), original tower solver a54aab98 and original mass-eliminated radial Schur lower form. Derive explicit coefficient and integral enclosures from the SAME static Einstein–scalar–Vlasov background ODE; no new independent physical model. This is a conditional analytic enclosure on the actual equations, not an interval certification of the numerical BVP, nor full dynamical stability. Iteration labels are provenance only.

## 1. Exact vacuum simplification and tail mass

Use F=1-2m/r, N=exp(nu), W=N/sqrt(F), A=WF=N sqrt(F), q scalar. Outside matter support the original equations give

    m' = r²(F q'²/2+V)/2,
    nu' = (m/r²+r(F q'²/2-V)/2)/F,
    A'/A = (2m/r²-rV)/F,
    W'/W = r q'²/2,
    (r² A q')'=r² W V'.

Substituting into the actual local eliminated form gives the exterior identities

    D = W [V''-V+2m/r³-(1-r²V)q'²+2r q' V'],
    d = -2 [V'/F-(1/r+A'/A)q'].

The cancellation F+2m/r=1 removes the apparently independent lapse/mass derivatives in D. These expressions are exactly the exterior coefficients of the original radial complement test, not approximate weak-field expressions.

Fix R beyond occupied support and an exact regular asymptotically flat vacuum solution on [R,infinity), m(infinity)=M, W(infinity)=1, q(infinity)=0, 0<=m(R)<=M, F>=f=1-2M/R>0, V>=0. Assume the tail lies in 0<=q<=q_R and the actual potential satisfies

    v0 q² <= V(q) <= v2 q²,
    0 <= V'(q) <= v1 q,
    |V''(q)-mu²| <= v3

there, with v0>0, v1,v2,v3>=0. For the actual polynomial/exponential potential, these are scalar interval bounds on the known source V and its derivatives, not new source fields. Positivity of q and the tail interval must be verified on the actual background (negative branch may be handled with sign reversal only if its potential hypotheses are checked). Write Delta=M-m(R). Integrating m' gives

    ∫_R^∞ r² q'² <= 4 Delta/f,
    ∫_R^∞ r² V <= 2 Delta.

From W'/W and W(infinity)=1, W<=1 and W>=w=exp[-2 Delta/(f R)]. Hence A>=a=f w. Since (r² A q')' >=0 and q tends to zero from above, q'<=0: a positive flux at any point would force q to remain increasing. Monotonicity of the negative flux yields

    |q'(r)| <= L/r²,   q(r)<=L/r,
    L=R² A(R)|q'(R)|/a.

The second inequality follows by integrating q' to infinity. No exponential asymptotic assumption is needed. Define U=v2 L², Q=min(q_R,L/R), H=1+(2M/R+U)/f. Then r²V<=U, |q'|<=L/R², r|q'|<=L/R, |1/r+A'/A|<=H/r. For the baseline c<=inf A in the massive norm of the existing half-line test,

    sup_{r>=R}|D-c mu²|
      <= mu² max(|1-c|,|w-c|)
         +v3+v2 Q²+2M/R³+(1+U)L²/R⁴+2L v1 Q/R.

Every term follows directly from the simplified D, W<=1, and the displayed uniform bounds. In particular use the actual source scalar potential and ADM enclosure rather than a sampled exterior maximum.

The derivative-free mixed tail is square-integrable with the explicit bound

    ∫_R^∞ d²
      <= 16 v1² Delta/(f² v0 R²)
         +32 H² Delta/(f R⁴).

Indeed d²<=8[(V'/F)²+H² q'²/r²], and ∫q²<=2Delta/(v0 R²), ∫q'²/r²<=4Delta/(f R⁴). On the massive-norm nodal complement of the existing radial proof, the exterior contributions to dcomp² and the sum entering btail² are bounded by mu^-2 times these respective sup/integral estimates. The exterior coarse exponential extension uses the SAME coefficient residual and decay. b0,b1,b2 vanish outside matter. This pays the analytic tail estimate given actual finite boundary and ADM/interval enclosures, not those enclosures themselves.

## 2. Regular central cell, no singular coefficient hypothesis

Take 0<=r<=h within the actual occupied regular center. Assume certified background bounds 0<f_*<=F<=f^*, 0<a_*<=A<=a^*, W<=w^*, N<=N^*, bounded moment integrals and finite phase support. Put |V'+S|<=s0, 0<=rho+F q'²/2+V<=R0, |rho|<=rho0, |p|<=p0, |V|<=V0. These are actual scalar/moment interval targets for the source profile. Regular center m(0)=0 and flux r²Aq'->0 give

    m(r)<=R0 r³/6,
    |q'|<=Q1 r, Q1=w^* s0/(3a_*).

Using the original interior equations,

    A'/A = [2m/r²+r(p-rho)/2-rV]/F,

so |A'/A|<=L_A r where L_A=(R0/3+(p0+rho0)/2+V0)/f_*. The scalar ODE now gives |q''|<=Q2=s0/f_*+(2+L_A h²)Q1. No division by r at the center is needed: these are uniform bounds on q'/r and A'/r and their continuous limiting values.

Let the actual moment bounds be |J|<=J0, 0<=A2<=A20, |V''|<=V20, |int f0 e_qq d³p|<=E20. Then for the original local eliminated coefficient,

    Veff0 = V20+E20+h² Q1 J0+A20 h⁴ Q1²
              +f^* h² Q1²+f^* L_A h⁴ Q1²+2 h² Q1 s0,
    |D|<=D0=w^* Veff0+a^* L_A,
    |d|<=d0=(J0+2 A20 h² Q1)/f_*+2(Q1+Q2).

For actual finite momentum support |p|<=pmax, total distribution slope C<=Cmax, particle energy e<=emax and |m_KK'|<=mqmax, the mixed Riesz coefficient obeys |ell|<=ell0=mqmax+h² Q1 emax/2. Let P0=Cmax*4pi*pmax³/3. Then

    b0<=B0=P0 (N^*)² ell0²/sqrt(f_*),
    b2<=B2 r², B2=P0 (N^*)² emax²/(4 sqrt(f_*)),
    |b1|<=sqrt(b0 b2).

The center cell has y(0)=0, no spurious Dirichlet trace at h on the total y. The existing nodal complement vanishes at both cell endpoints. Its contribution is at most (h/pi)²(D0+c mu²) to dcomp² in the massive baseline, (h/pi)sqrt(B0) to bloc, and h³ d0²/pi² to the sum used in btail²; omitted b2 integral <=B2 h³/3. These constants also explicitly pay the central part of the coarse integrals once coarse basis values are enclosed.

For the original kinetic-only Volterra factor k², use A0<=P0 emax², W>=w_*>0 and F>=f_* at center. The omitted numerator from [0,h] is at most Wmax² sqrt(f^*) P0 emax² h³/3, and on [0,h] k²<=Wmax² sqrt(f^*) P0 emax² r/(3 f_*² w_*²). This makes the central alpha² and beta integrals finite with O(h^4) bounds when their original moment coefficients are bounded; retain the same numerator contribution in k² on r>=h rather than dropping central mass. No singular center cancellation or finite-domain positivity is promoted into a global bound.

## 3. Exact remaining evaluation

For the actual selected n=3,4 equilibria, supply certified center/matter/exterior ODE and potential/moment intervals, ADM upper and tail mass difference, then evaluate these displayed constants and the existing projected coarse/complement criterion in the massive half-line norm. The reported finite-interval numerical lower coefficients ~.416 are evidence, not rigorous half-line margins. No fresh numerical run or interval certificate here. No new general framework; the source ODE has removed independent tail/center derivative demands. Classical flux/energy estimates and comparison inequalities retain attribution. Full constrained radial, nonspherical/dynamical stability, prepared source/physical work and spectrum remain separate. No CI or native proof promotion.


## 4. Sharper actual projected radial certificate implication (3 December)

Reuse the existing projected mixed Schur form and massive-norm coarse/complement decomposition, not a new stability model. The exact conditional budget checker at 3ded280e8f6890233063a32b3f2792001e192544 prescribes kinetic a=.94, coarse c=.40, complement d=.98, cross e=.06, tail loss .01 and mixed operator norm b=.8. These are targets, not actual interval enclosures. For the coarse/complement lower bound choose k=393/1000: c-k>0, d-k>0 and (c-k)(d-k)-e²=509/1000000>0. Thus after the tail loss the same Schur form has scalar lower s=383/1000 (instead of .37).

Let x be the accessible kinetic direction, y the scalar direction in the actual massive norm; A is the compressed kinetic operator on the accessible closed subspace and B its projected mixed operator. Under the same hypotheses A>=a I and ||B||<=b, the exact elimination gives

    Q(x,y) >= a ||x+Ty||²+s||y||²,   T=A^(-1)B,   ||T||<=b/a.

For 0<lambda<a, subtract lambda(||x||²+||y||²) and complete the square directly:

    >= (a-lambda)||x+a/(a-lambda) Ty||²
       +(s-lambda)||y||²-a lambda/(a-lambda)||Ty||².

Hence the sufficient condition is (a-lambda)(s-lambda)-lambda b²/a>=0 with lambda<=s. At lambda=199/1000 the determinant margin is exactly 5021/5875000>0. The prescribed budgets therefore imply full coupled radial coercivity >=.199, versus the previous sufficient .15, without strengthening any input hypothesis. This is a sharper classical Schur/Young estimate in the SAME norm, not actual background acceptance or a claim about a new scalar spectrum. The actual half-line interval, orbital Gram, kinetic coercivity and mixed-norm certification obligations are unchanged.

Local Python Fraction comparisons for both determinants passed; the original 3ded280e checker was also independently executed after matching Git blob 5c02bb084fa257bed216664cb3698129e65d56cf (conditional .37/.15 and constant-metric momentum symbol PASS). No kernel/CI. Do not infer actual certified values from the sampled profiles. Classical Schur complement and completion of squares retain standard attribution.
