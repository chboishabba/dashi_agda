# Cyclotomic multi-fibre single-generator tower
2026-12-08. Mathematical proof written; not kernel accepted.

## Reuse / attribution
Do not recreate the residual-under-refinement theory: use canonical DASHI Core ConsumerObserverJoinResidualExact, ConsumerObserverJoinResidualCrosswalkExact, ObserverFactorizedRefinementExact, ObserverRefinementLatticeExact and CoarseFineRelativeFibreExact. The precise analytic transport owner still requires reconciliation. The source construction is Anthropic, formal-math@6bb031d7, isp-hilbert-spaces/paper.tex, Lemmas 1–2 and tower; this is an m-fibre extension of its binary construction, not an independently originated ISP counterexample. Original proof uses the ideal z²; the extension uses z^m.

## General step, arbitrary fixed integer m>=2
Let (K,t,e) be a d-dimensional cyclic nilpotent block with t^d=0 and ||t||+tau<=1, 0<tau<=1. Write zeta=exp(2pi i/m). Select m slots including first and last; give them the distinct m-th roots of unity, in any order. All other multipliers have modulus <=tau. The following explicit construction proves all three step properties.

### A. Small multipliers
Take integer nu>=d*tau^(-d). Truncate g(z)=(1-z^m)^(-1/nu) modulo z^d, retaining constant 1. For j>=1 its coefficient at jm is (1/nu)_j/j! <=1/nu, since the first factor is 1/nu and remaining factors (l+1/nu)/(l+1)<=1. Factor g into linear factors (1-lambda z); for any |lambda|>tau, g(1/lambda)=0 would imply 1<=sum_{k=1}^{d-1}|c_k||lambda|^(-k)<d*tau^(-d)/nu<=1, contradiction. If g=1 there are no factors. Replicate each lambda nu times, add the m active roots, and pad with zeros until D>=2d+m (also D>=m). Then product_j(1-u_j z)=(1-z^m)g(z)^nu=1 mod z^d. Padding and ordering do not affect the identity. Set active roots at first and last slots and any other distinct selected slots.

### B. Actual single generator
On K^D let x=t tensor I and (yv)_j=u_j t v_j+tau v_{j-1}, v_{-1}=0. x,y commute. Each (y-u_i x) maps the slot-tail F_i into F_{i+1}; their product vanishes, and expanding using the truncated multiplier identity and x^d=0 gives y^D=0. The vectors g_ij=x^i y^j [e]_0 (0<=i<d,0<=j<D) span: their span is invariant under x,y, contains slot 0, and (y-u_j x)[b]_j=tau[b]_{j+1} gives every next slot. Since there are dD vectors they are a basis.

Define Rg_{d-1,j}=g_{0,j+1}, Rg_ij=0 otherwise, with out-of-range vectors zero. Choose eps>0 with eps||R||<=tau; S=x+eps R. On that basis S advances i and wraps to next j with weight eps. Hence S^(i+dj)[e]_0=eps^j g_ij, S^(dD)=0, S^d=eps y, S is cyclic, and ||S-x||<=tau, ||S||<=1. No independent generator remains in polynomial witnesses.

### C. Reach in ideal I_m(S)=S^m C[S]
Let Q=dD. Because t^d=0, ran S^(d²)=ran y^d has zero first slot and the last slot lies in ker S^(d²)=ran S^(Q-d²). For a vector v with nonzero first slot, write v as a cyclic-basis polynomial with leading exponent k<d². The remaining polynomial has nonzero constant and is invertible modulo z^Q, so I_m(S)v=ran S^(k+m). As D>=2d+m, Q-d²>=d²+m-1>=k+m. Thus for w with nonzero last slot, some A0 in I_m(S) sends v to [w_last]_last. Its pairing with w is ||w_last||²>0. Normalize A0 by its operator norm. On compact pairs ||v||,||w||<=2, ||sqrt(m)v_first||,||sqrt(m)w_last||>=1/2, the maximum real pairing over the compact unit ball of I_m(S) is continuous and positive, hence has a strictly positive minimum mu. This is existential, not an affordable acquisition claim.

### D. m-way Split
Set Z=x sum_j zeta^j E_j for the m selected projections (zero elsewhere). Fourier orthogonality gives F_j(x,Z)=(1/m)sum_{k=1}^m zeta^(-jk)x^(m-k)Z^k=x^m E_j. Omitting k=0 is essential for zero-slot suppression.
Use W_j=(1/m)sum_{k=1}^m zeta^(-jk) S^(m-k)y^k=(1/m)sum zeta^(-jk) eps^(-k)S^(m+(d-1)k), in I_m(S).
||Z||<=1, ||y-Z||<=2tau, ||y||<=2, ||S||,||x||<=1. Telescoping yields ||y^k-Z^k||<=k 2^k tau, ||S^(m-k)-x^(m-k)||<=(m-k)tau. Thus ||W_j-x^m E_j||<=m 2^m tau.
For each A_j in unit ball I_m(t), choose its unique p_j with degree <d-m such that A_j=t^m p_j(t) (if d<=m choose zero). Independence of t^m,...,t^(d-1) follows from cyclicity; finite dimension gives L>=1 uniformly bounding sum (1+k)|coeff_k(p_j)|. In particular ||p_j(S)||<=L and ||p_j(S)-p_j(x)||<=L tau. Let G0=sum_j p_j(S) W_j, C=sum_j A_j E_j. Then ||C||<=1 and ||G0-C||<=beta=m(m 2^m+1)L tau. Normalize G=G0/(1+beta) to obtain ||G||<=1, ||G-C||<=2beta. Both are in the single-generator ideal. This pays generalized split mathematically, with explicit constants.

## E. Completion with m selected fibres
At each step Jb=m^(-1/2)sum selected [b]_j, V_j=sqrt(m) coordinate_j, so V_j J=I and mean_j ||V_j v||²<=||v||². For fixed unit xi,zeta in an assumed proper invariant space and its orthogonal complement, select n with a=P_(n-1)xi and b=P_(n-1)zeta having norms >=1-r and errors <=r, where r>0 is small enough that 1-r-sqrt(m)/4>=1/2 if using 1/4 threshold only for small m. For arbitrary m instead use h=1/(4 sqrt(m)), r=h/4. For N>=n let v=P_N xi,w=P_N zeta. Iterated observer frame gives mean squared error <=r² for each; union bound excludes at most 2r²/h²=1/8 of paths; good paths satisfy norms <=1+h<=2 and endpoint readout norms >=1-r-sqrt(m)h>=1/2. Reach gives mu on good paths, zero elsewhere, so lifted pairing >=7mu/8. Orthogonal direct sum split induction accumulates max of previous errors plus new split error, not m times previous error.
At each stage choose tau_(n+1)<=tau_n/2 and sufficiently small that gamma_(n+1)=2m(m2^m+1)L_n tau_(n+1) <=2^(-n-3) min previous mu, and that polynomial transport bound for the unit ideal at level n is dominated by gamma_(n+1). For this last bound increase L_n to bound sum (k+m)|coeff_k(p)| as well; finite dimensional. The ampliation embeddings preserve norms and multiplication; extended T_n converge in operator norm by summable tau. Existing DASHI refinement transport (or donor telescoping) pays limiting q(T) pairing against xi,zeta, with total split plus tail polynomial error <=mu/4 and vector projection error ->0. Positive pairing contradicts invariance. Completion separable infinite-dimensional. This is a full mathematical m-ary extension of the donor conditional only on ordinary finite-dimensional/analytic facts above; Lean acceptance and actual canonical adapter still open. m=3,6,9 are available by taking that fixed m; this does NOT identify the E8 Weyl action with the cyclic phase action.

## Execution receipt (this turn)
Local exact SymPy arithmetic: 649 selected phase filter identities for m=2..12, all j,l, reduced modulo cyclotomic polynomial. Local Fraction arithmetic: 576 truncated inverse identities for m=2..9,d=1..18,nu in {1,2,5,16}; coefficient bound verified. No Lean/Agda/Rust executable found. No claim of numeric tower conditioning or native formal replay. Earlier 972-case receipt was not independently reproduced in this turn.

## Remaining
1. Reconcile original analytic residual owner and use it directly; no duplicate theorem.
2. Source-write Lean m-way multiplier, basis/Reach/Split and same-object completion, against donor's actual Minimal modules and toolchain.
3. Native Rust exact certificate acquisition and conditioned Krylov producer in SLR; no claim polynomial complexity in m,d,tau.
4. E8-specific action correspondence requires actual representation intertwiners and compatible same-generator ideal; do not confuse the generic cyclic phase construction with E8 itself.
