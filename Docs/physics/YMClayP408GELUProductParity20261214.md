# TG147 — geometric GELU parity, exact product response and midpoint covariance budget

14 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry #1589 a043566a50ff461a41f52840683d46d14246e2c4 (745 commits, mergeable on inspection). Reuse [TG146 EO1–3](YMClayP408TemporalEndpointOrbit20261214.md), [TG145 LA1](YMClayP408LocalAcceleration20261214.md), [TG101 EG1–12](YMClayP408EndpointSwapPurity20261213.md), [P.58 conditional ANOVA](YMClayTerminalSU2CoherentStapleANOVA20261208.md), [TG121 GS1](YMClayP408GeneratedSlabNearBand20261214.md), [31 October GELU parity](../LeechGELUParityHistoricalSafetySteelman20261031.md), [17 November X369 R4 F02b](../roadmaps/X369R4GELUParityChartHistoryMaxCut20261117.md), and existing [PhysicalInvolutionParityExact](../../DASHI/Physics/YangMills/PhysicalInvolutionParityExact.agda). GELU: Dan Hendrycks and Kevin Gimpel, Gaussian Error Linear Units, arXiv:1606.08415; original Leech-LILA model Anatolii Kornienko, DOI 10.5281/zenodo.18784424, as recorded by the repo's R4/F02a donors. Wilson DOI 10.1103/PhysRevD.10.2445, Lüscher DOI 10.1007/BF01614090. Ordinary product polarization, conditional covariance and spectral calculus. The new DASHI weld is the exact nonlinear parity product and weighted midpoint budget on the original three-slice law. No activation function is inserted into Wilson dynamics, no neural training observation is imported, and no new generic involution carrier or gap criterion is proposed. Preserve JMD, donor, meta-introspector and reviewer credits.

## GP1. Forward: use the geometric GELU method, not a GELU replacement

The existing exact GELU parity has odd part t/2 and even part t erf(t/sqrt(2))/2, with leading quadratic t²/sqrt(2 pi). The R4 donor also explicitly preserves the full biased even part rather than dropping it. In the physical carrier of EO1–3 the corresponding named involution is global reversal of the temporal endpoint orientation; it is not a coordinate negation or the neural history involution itself. The exact nonlinear even product of two odd readouts can be evaluated directly, without a Taylor approximation.

For a finite real bounded invariant slice-mark vector f=(f_1,...,f_n) on the same original Wilson three-slice bridge, let e=(f(x)+f(y))/2, v=(f(x)-f(y))/2, m=E[f(z)|O,p,q] and C=Cov(f(z)|O,p,q). Here the latter conditional law refers to the EO1 aligned unordered endpoint orbit; it is independent of the orientation within that orbit. Put a=2(e-m). For products use a_ij=f_i(x)f_j(x)+f_i(y)f_j(y)-2 E[f_i(z)f_j(z)|O,p,q] and v_ij=(f_i(x)f_j(x)-f_i(y)f_j(y))/2. Then exactly

    a_ij=m_i a_j+m_j a_i+a_i a_j/2+2 v_i v_j-2 C_ij,
    v_ij=e_i v_j+e_j v_i.                                (GP1)

Proof: expand f(x)=e+v and f(y)=e-v, and the middle product as m_i m_j+C_ij. The middle covariance is essential: using only m_i m_j would falsely identify the quadratic odd response as an uncancelled even force. The covariance C is the mixed source Hessian of log of the full middle integral with exp(sum theta_i f_i(z)) inserted, at theta=0. Bounded finite-cutoff marks justify differentiation. Existing P.58/GS1 conditional multihit and shared-link Gram owners apply to their literal scopes, not arbitrary independent replacements.

For defining SU(2) based adjacent plaquettes with h_6=h_P h_Q/2-2 pvec dot qvec as in TG139/141, GP1 computes the exact product contribution of h_P h_Q to the original six-loop acceleration and velocity, retaining C_PQ and the relative-angle mark. The four/six-loop identities are compatible under the same orientation, not separate per-loop sign tests. A diagonal scalar bound cannot replace the full signed covariance matrix.

## GP2. Weighted nonlinear response and optimal odd projection

Let R=(p,q) be the actual outer pins and E_R conditional expectation over the full original O posterior and the paired orientation law mu_plus of EO3. Set c=E_R m, A=E_R a, V=E_R(tau v), B=E_R tau², Gamma=Cov(f(z)|R)=E_R C+Cov_R(m). The actual endpoint Hilbert norm uses pi=K^L(p,q)^2 dm²/Z. Define the centered product acceleration matrix

    N_ij=(E_R a_ij-c_i A_j-c_j A_i)/2 - A_i A_j/4.

Then, pointwise at R,

    Gamma + N = E_R[v v^T] + Cov_R(e)
              >= V V^T/B                                  (GP2)

as a PSD comparison. At B=0 put the right side equal to zero; V=0 there. Indeed E_R e=c+A/2 and E_R[f(z)f(z)^T]=Gamma+cc^T. Expanding both second moments yields the identity. Conditional weighted Cauchy on each coefficient vector yields the inequality. More precisely at B>0,

    E_R[v v^T]-V V^T/B
       = E_R[(v-tau V/B)(v-tau V/B)^T] >=0.

This is exact rank-one (in mark inventory) weighted regression, not a universal norm of the orientation operator. All residual terms and weights are from the same full conditional law; no raw moment is identified with a squared conditional mean. A nonlinear even measurement alone can be canceled by Gamma. GP2 is an exact budget for the chosen product-response path, not another mandatory criterion.

## GP3. Backward: integrated signed product budget is already determined

Use LA1's l=u+b-1,r=v+b-1 with the full original period 2L, L=l+r+2 and common Z. For any real combination h of the finite marks, the actual middle mean c_h, acceleration A_h and velocity V_h map to the padded HS kernels

    c_h -> K^(l+1) H K^(r+1)/sqrt(Z),
    A_h -> K^l (HK²+K²H-2KHK) K^r/sqrt(Z),
    V_h -> K^l (HK²-K²H) K^r/(2 sqrt(Z)).

The middle placement sign matches GP1. In the transfer eigenbasis the multipliers are proportional to lambda_i lambda_k, (lambda_i-lambda_k)^2, and (lambda_k²-lambda_i²)/2, respectively. Since

    lambda_i lambda_k (lambda_i-lambda_k)^2
        +(lambda_i-lambda_k)^4/4
      =(lambda_i²-lambda_k²)^2/4,

the original HS inner product gives

    <c_h,A_h> + ||A_h||²/4 = ||V_h||².                     (GP3)

This is valid at unequal pads, with degenerate eigenvalues and no inverse powers. Polarize in the actual mark family. By translation invariance of the original full periodic history, int E_R a_ij d pi=0 for each bounded product mark. Thus int N d pi= -G_V, where G_V=int V V^T d pi is the exact physical velocity Gram. Integrating GP2 yields the stronger exact payment

    int Gamma d pi = int E_R[v v^T] d pi
                    + int Cov_R(e) d pi + G_V
                   >= int V V^T/B d pi + G_V
                   >= 2 G_V.                             (GP4)

No independent estimate of the integrated product acceleration or an extra product-mark spectral assumption is needed for GP4. The conditional R-dependent N is NOT pointwise negative, however. It is its integrated value that is fixed by the physical transfer. The identity does not bound the signed conditional residual N pointwise or its norm.

For any original scalar witness h with D>0 and E/D<=epsilon, LA1 gives b²||V_h||² >= (1-epsilon/12)D. Consequently the original midpoint conditional variance must satisfy

    b² int Gamma_h d pi >= 2 (1-epsilon/12) D.

The sharper weighted requirement includes int V_h²/B. This establishes a precise obstruction to proving the gap merely by acquiring nonlinear even measurements or declaring the whole conditional midpoint variance negligible. The total Gamma includes both the private middle C and the moving orbit-posterior covariance of m. An absolute local conditional bound for C is not a bound for Gamma, and a small total Gamma would in fact contradict the exact budget already for many ordinary non-slow marks. In particular no uniform upper bound on Gamma at the required relative scale has been proved.

## GP4. What remains and a negative control

At the abstract paired-orbit level, let the two endpoint values be +1 and -1 and the middle readout be their equal-probability mixture, independent of orientation. For any function of that scalar mark, the even acceleration is zero, yet a nonzero outer orientation bias produces nonzero velocity for the linear mark. The middle covariance supplies precisely the missing quadratic payment. This is an abstract conditional-law diagnostic, NOT a counterexample to Wilson dynamics or an assertion that a positive transfer can realize it exactly on the physical calendar.

The next physical attack should exploit the actual coherent C_PQ and Cov_R(m) terms on the original coupled four/six-loop law and retain the signed conditional N before taking squares. TG101's moving-suffix covariance cannot be discarded. For the same h, either prove the original common b²||A_h||²>=c_G||V_h||² on late witnesses or directly establish P.408. Slow behavior of h does not imply slow behavior of h² or other nonlinear words, and their finite-cutoff identities do not supply calibrated continuum composite fields. No new requirement that every product is slow. The midpoint budget is an exact receiver and a guard against a false route, not a uniform collective estimate. TG141's 60-row whole-proof accounting and A0.1, A0.2/C1, conditional B1/B3, G1, H04–06 and V01–04 unchanged. Both Clay flags false.

## Verification

Local single-thread timeout-90s execution in the available container: scripts/check_ym_gelu_product_parity.py, 5213 exact rational assertions PASS. Executed Git blob 2bbfc47479198f033488a793f58c38a281e2ae5a equals remote readback. Twelve fixed unordered-orbit fixtures on the seven-link Z2 two-square model, all 128 middle states per orientation, full signed mixed mark matrix, weighted Cauchy in 125 coefficient directions per orbit, spectral equal/unequal pads and degeneracies, and abstract two-point negative controls. Fixed-orbit tests are finite conditional algebra, not a full mixture over all Wilson histories. No independent continuous Wilson integration, no Lean/Agda binaries found in this container, no kernel replay or manual CI, no subagents or master mutation.
