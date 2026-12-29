# P.64 — actual L2 physical-separator boundary response and strict-relative obstruction

8 December 2026. Johl Brown / DASHI research direction and source-specific synthesis; distinct JMD, meta-introspector and reviewed donor provenance retained. Classical Wilson/Luscher/Balaban, conditional score calculus, entropy inequality, compact Haar integration by parts and scalar Gaussian Schur complements credited separately. Entry #1557 6637b57b1b437f577b8c497108acf6edca449730. Reopened P.63/P.277 actual cell response, P.62/P.270–272, P.61/P.266, P.43/P.176 and all-group UV moment owner; targeted master search for boundary-score/Hessian and marked RG owners. Rechecked public BBLR v7 release and Zenodo 24045649 summaries (not independent full proof audits); actual weak-coupling physical-scale estimate and continuum construction remain open. Address only unpaid collective residual/physical boundary estimate and defect in an absolute-to-relative inference. No new spectral criterion or claim of strict Wilson contraction.

## P.280 — higher-moment residual improvement on the actual local source

Retain P.266's original scalar curvature pair f, centered Hodge divergence and Y=F_g(dh). On its existing admission, ||Y-F_g(f)||_2<=C R^-2, both variables have uniformly bounded every fixed finite moment, the action-score and marked derivative errors are O_Lp(g R^20+g R^26) for each fixed p, and the exact weighted orientation approximation is O_Lp(g). For any fixed p>4, use Holder with 2p/(p-2),p to compare the squares, interpolating the first factor between L2 and Lp with exponent (p-4)/(p-2). Thus ||Y²-F_g(f)²||_2<=C_p R^[-2+4/(p-2)]. The earlier R^-4/3 follows at p=8. Centering and summing the fixed number of pair components, and using g R^38<=1, gives for every fixed 0<eta<1
  ||z_e||_2 <= epsilon=C_(G,eta) R^(-2+eta),
  ||z_e||_4 <= C_G.
The L4 bound follows directly from the bounded L8 moments of Y and F_g(f), the L8 score error and L4 derivative error, and the local moment bound on the exact mark. Include B_e if using the exact radial+angular mark: its centered L2 remainder is O(g²) and its L4 norm bounded by the local moment bound on QK_e. The estimates are for fixed moment orders, not uniform as eta tends to zero. No enlargement of the microscopic Hodge radius to physical size.

For P.276's actual original conditional product separator, replace R^-8/3 by R^(-4+2eta) in the removed-cell variance budget epsilon² sum_i A_i². For P.272's separated interior pair, the exact residual-only pairing has the same improved factor epsilon² times the two l1 coefficient budgets. Still no covariance upper for the retained means across arbitrary physical support.

## P.281 — actual directional force exponential square moment

For deterministic real normalized original direction k, set X=D_k S_action, where D_k is the original normalized left-invariant product variation. Its Haar divergence is zero. The uniform upper Wilson directional Hessian cap P.119/P.176 gives D_k² S_action<=24||k||² pointwise for this deterministic geodesic variation. Exact Haar IBP therefore gives for integers n>=1
  E X^(2n)=(2n-1) E[X^(2n-2) D_k² S_action]
          <=(2n-1)!! (24||k||²)^n.
Hence, by nonnegative series,
  E exp(X²/(96||k||²)) <= sqrt(2),                         (281.1)
for nonzero k. Zero k is trivial. This is on the actual full original periodic law; no boundary Hessian lower bound, uniform Haar comparison, or concentration theorem on retained coordinates is used.

On the literal P.63 separator S, let N_i be the retained links that occur in any original row incident to eliminated cell B_i. Define k_i=k restricted to N_i. At most six original plaquettes contain a given original positive link, each touches at most one eliminated cell, so each retained link is in at most six N_i. Consequently sum_i||k_i||²<=6||k||², even at shortened periodic seam cells. The actual centered conditional cell score Y_i=D_k S_i-E[D_k S_i|S] equals
  E[X_i|S,B_i]-E[X_i|S],   X_i=D_(k_i) S_action.
Indeed all other conditional cell scores average independently given S and the retained-only score cancels. This is exact even if the score shares boundary variables with other cells. Conditional Jensen, (a-b)²<=2a²+2b² and Holder give
  E exp(Y_i²/(384||k_i||²))<=sqrt(2).
Another conditional Jensen gives the same bound with I_i(s;k)=E[Y_i²|S] in place of Y_i². For k_i=0 the score is identically zero. These exponential moments are annealed, not a pointwise bound in s.

## P.282 — actual dimension-free collective L2 boundary response

Use interior source marks z_i=sum_(e in cell i) alpha_e z_e, independent as functions of the retained coordinates (their conditional distributions still depend on S), with coefficient budget A_i=sum |alpha_e|. Let m_i(s)=E[z_i|S], v_i(s)=Var(z_i|S). P.280 gives E v_i<=epsilon² A_i², ||v_i||_2<=||z_i||_4²<=C A_i². At fixed S, P.277 gives |D_k m_i|²<=v_i I_i, including complex marks. To bound the annealed product without assuming conditional v_i and I_i independent, use the entropy inequality. For q=v_i/Ev_i when Ev_i>0, E q=1; for any c>0, E[q I_i] <= (log E exp(c I_i)+E[q log q])/c. Jensen for the probability q dmu gives E[q log q]<=log E q². The zero-mass case is trivial. Taking c=1/(384||k_i||²) and applying P.281,
  E |D_k m_i|² <= C||k_i||² Ev_i (1+log(E v_i²/(Ev_i)²)).
Normalize v_i by A_i², use ||v_i||_2<=C A_i² and Ev_i<=epsilon² A_i², and monotonicity of u(1+log(C/u)) for small u to obtain, enlarging constants for bounded R,
  ||D_k m_i||_2 <= C epsilon sqrt(1+|log epsilon|) A_i ||k_i||.
No total boundary dimension in this inequality. Minkowski across i, then Cauchy and the literal sixfold incidence give
  ||D_k sum_i m_i||_(L²(mu_S))
    <= C_G epsilon sqrt(1+|log epsilon|) ||A||_2 ||k||_2.   (282.1)
This is an actual original generated-law L2 operator norm from deterministic normalized directions to random directional responses, uniform in cell count, spatial volume and physical cell spacing, with the explicit source coefficient budget. It improves P.277's L1 control, under the same interior placement and inherited moment hypotheses, for all fixed compact simple groups (also centerless). It is NOT an L2 bound on the full gradient vector, or on random directions depending on S: summing a deterministic direction bound over a basis can incur the dimension. No bound for directly retained-dependent seam marks is asserted; their direct observable derivatives need separate control. Nor does (282.1) bound ||sum_i m_i|| relative to its physical norm or its correlations at large separations.

## P.283 — exact fixed-physical-scale scalar Gaussian countercontrol to absolute-to-relative step

The following diagnostic is not a replacement Wilson law or a counterexample to the Yang-Mills gap. It shows that the actual type of annealed score control, physical cell factorization and small absolute response in P.277/P.282 do not in themselves imply a strict retained collective margin.

Take a centered real scalar Gaussian on a periodic chain of N=Kb sites with K>=4 fixed, b even, precision matrix diagonal r+r^-1, nearest-neighbor entries -1, 0<r<1. It is positive, its operator Hessian norm <=r+r^-1+2, bounded for r>=1/2, and its deterministic scores have the exact Gaussian exponential-square moment from the Hessian bound. Retain every bth site; eliminated intervals conditionally factor exactly. Set rho=r^b, c=r^-1-r. The actual original periodic covariance is
  C(j)=(r^j+r^(N-j))/((1-r^N)c), 0<=j<N.
This follows by applying the original cyclic precision to C. On the retained skeleton, applying the same recurrence at rho gives exact Schur-complement precision diagonal d=c(1+rho²)/(1-rho²), off-diagonal -h=-c rho/(1-rho²). No independent separator variables assumed.

For normalized cell midpoint mark z_i=epsilon x_(ib+b/2)/sqrt(C(0)), the actual conditional mean is
  m_i=epsilon [r^(b/2)/(1+rho)](x_(ib)+x_((i+1)b))/sqrt(C(0)).
Verify by pairing with every retained coordinate (Gaussian linear conditioning); the residual is orthogonal to all retained coordinates. Its original L2 norm is epsilon and its L4 norm is 3^(1/4) epsilon. The deterministic directional response has the coefficient epsilon r^(b/2)/[(1+rho)sqrt(C(0))] on the two endpoints. Yet the normalized adjacent conditional-mean correlation tends to one when rho tends to one: its ratio is [C(0)+2C(b)+C(2b)]/[2(C(0)+C(b))], independent of epsilon.

For the actual rate-one single-site retained heat bath, take test F=sum_i x_(ib). Its form energy is K/d and variance K/(d-2h). The actual retained gap is at most
  (d-2h)/d = (1-rho)^2/(1+rho²).
The neighbor conditional pair maximal correlation is h/d=rho/(1+rho²), so the P.173-style two-neighbor row sum is 2rho/(1+rho²), approaching one. These are exact relative quantities, not just an absolute estimate. Along a=1/b, r=1-b^-2, physical separator spacing ab=1 and physical period K are fixed, rho tends to one and the upper gap bound is <=b^-2. Meanwhile sqrt(C(0)) diverges and the absolute directional response tends to zero, even for fixed epsilon; it can be made still smaller by shrinking epsilon without changing the relative contraction. This example concerns the auxiliary retained margin; its limiting zero-mode plateau is not a noncollapsed positive-energy continuum spectrum and is not presented as a counterexample to the terminal positive-decrement receiver. Existing P.53 free massless field control supplies the distinct physical spectral warning.

## P.284 — actual remaining producer and acceptance

The collective boundary directional response is now source-written in L2 on the actual original generated law, with epsilon=O(R^-2+eta) and only a square-root logarithmic cost. The fixed-physical absolute-to-relative inference is not valid without additional actual boundary fluctuation information. For the physical retained BP route the unpaid item is a strict relative estimate in the actual quotient conditional block law, including neutral coherent and winding sectors, with actual scale-uniform margin. For the direct physical marked route the unpaid item is a uniform calibrated residual covariance with a strictly positive physical separation rate (or original second decrement), and noncollapsed selected family. Neither is supplied by the improved deterministic-direction response or by the Gaussian diagnostic. General physically calibrated supports and directly retained seam marks remain open. Do not claim a full gradient bound, arbitrary physical-support covariance, common positive exponent, native continuum existence/noncollapse or formal acceptance. No new conditional inverse theorem; use existing P.24/P.42 or direct P.84–85 terminal route. Both Clay flags false.

Local checker scripts/check_ym_separator_boundary_response.py executed with OPENBLAS_NUM_THREADS=1 timeout 90s: 44316 exact rational/integer controls PASS; blob 079faed6c6a31abc94e7aee9c3de9f7c7f8c2340. Checks literal 4D plaquette-to-cell incidence including nondivisible seams, bounded retained-link incidence, periodic scalar Gaussian precision/covariance inverse, actual Schur complement and midpoint projection, relative adjacent correlation and heat-bath Rayleigh quotient. Does not numerically verify continuous Wilson score or entropy estimates or general group physical contraction. Ordinary proof source-written under inherited moment hypotheses, no independent analytical or Agda kernel acceptance, CI, master mutation or merge.
