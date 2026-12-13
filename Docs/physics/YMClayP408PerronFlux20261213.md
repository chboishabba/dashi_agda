# TG106 — simultaneous stationary plaquette divergence loss

13 December 2026. DASHI, ChatGPT-assisted, #1589 at 24b4c6a86, integrated after [TG105](YMClayP408SeparatorTransport20261213.md) at 43dda9c96. This estimates the signed row response directly on a subspace and leaves ST2 on growing walls open. Reuse [TB4 normalized row and TG67 BC5](YMClayP408RetainedBridgeAmplification20261210.md), [HR1–2](YMClayP408HyperfabricRepairReturn20261213.md), [CD1](YMClayP408CoupledDetailClock20261213.md) and [weighted Bochner (8.2)](YMClayLocalRadialContactGeneratedWeld20261205.md). Wilson, *Confinement of quarks*, DOI 10.1103/PhysRevD.10.2445. Classical weighted Hodge background also [Johnsen, arXiv:1703.10011](https://arxiv.org/abs/1703.10011). The stationary row cancellation and physical estimates here are repository deductions. No auxiliary diffusion gap imported.

## PF1. Keep both copies of the Perron derivative

Work on HR2's nonaliased finite periodic spatial box, stationary open time, original normalized positive transfer T on centered physical functions, raw product Haar lift. Write S for the spatial log weight (positive beta times the sum of normalized real traces), k for the temporal product with intervening gauge variables included, psi for the positive Perron function. The row law at x is proportional to

    k(x,y,h) exp(S(y)/2) psi(y) dy dh,

with integral Z(x). Exactly pi proportional to exp(S) Z² by the eigen-equation. For a smooth invariant scalar u put v=grad u, g=−div_pi v, and write F(v) for the pi-average conditional variance of d_x log k[v]. All derivatives use the product bi-invariant metric. Finite-cutoff smoothness follows from compact integration and the positive smooth kernel. g is centered and invariant. For every physical f,

    |<g,Tf>|² = |E Cov_row(d_x log k[v], f(y))|²
               ≤ F(v) <f,(I−T²)f>.                                  (PF1)

Real notation, complexification by polarization of the resulting real operator bounds. Differentiate the normalized row before integrating. Differentiating log Z again gives Hess log Z = E_row Hess log k + Cov_row(d log k). Thus integrated weighted Bochner gives exactly

    ||g||² + 2 F(v) = H(v)
      := E[||Hess u||²_HS + Ric(v,v) − Hess S(v,v)
                                − 2 E_row Hess_x log k(v,v)].          (PF2)

Indeed the curvature term in Bochner is Ric minus Hess log pi. The generally dense covariance cancels with the displayed plus sign. One must keep the temporal gauge variables inside the row for the sparse raw Hessian. In particular PF2 has no dependence on a presumed decay of conditional correlations. For fixed compact G and faithful unitary action, bounded second derivatives and bounded face degree give H ≤ E||Hess u||² + C_G(1+beta) E|v|². This controls a dual pairing, not the unweighted norm of the entire gradient of Tf.

## PF2. A full-space loss from the signed matrix

For a finite family let Gc be the linear combination of g's, M=G*G and H,F the polarized forms. Restrict to independent g's. For ε>0 take W=G(F+εI)^(-1/2). PF1 optimized over coefficients gives T(I+WW*)T ≤ I. Taking the norm of (I+WW*)^(1/2) T and then its adjoint gives T² ≤ (I+WW*)^(-1). Invert by multiplication and let ε decrease to zero. Using PF2,

    I−T² ≥ G(F+M)^(-1)G* = 2 G(H+M)^(-1)G*.                         (PF3)

No commuting of compression with evolution. More explicitly, in the isometry U=G M^(-1/2), set R=M^(-1/2) F M^(-1/2). Applying [CD1's operator function](YMClayP408CoupledDetailClock20261213.md) to PF3, including zero on the orthogonal complement, gives

    I−T^(2b) ≥ U b(bI+R)^(-1) U*.                                    (PF4)

This uses one actual clock for all columns. It also bounds the total squared return Tr(U* T^(2b) U) by Tr R/b. Equality in the one-step algebra is possible for a model T²=R(I+R)^(-1) on the column range. The amplified bound need not be sharp.

## PF3. Pay an extensive family on the actual SU(2) measure

Choose N edge-disjoint spatial plaquettes (a positive density by bounded-degree greedy packing). For each take u_i=Re P_i on unit quaternions and e_i=E_pi(1−u_i²). Then E|grad u_i|²=d_i=4e_i. Each diagonal link Hessian is −u_i times the unit S³ metric and each mixed block has operator norm ≤1 by quaternion multiplication. Thus the squared Hilbert–Schmidt norm is ≤48. Ric=2, the absolute form bound on Hess S is 16 beta by four links per face and four spatial faces per link, and that on Hess log k is beta. Disjoint supports and PF2 imply

    H ≤ diag(48+(2+18 beta)d_i).

Uniformly d_i ≥ 12/(4+6 beta). Indeed expose the full stationary history off one link. HR1 gives a tilted S³ law exp(t z) with axial coordinate z and t≤6 beta. Integration of div(z grad z exp(t z)) gives 3 E z² = E[(1+t z)(1−z²)], hence E(1−z²)≥3/(4+t). The matrix of second moments is axial with each transverse entry ≤1/3. The same deficit lower bound therefore holds along any axis for t≥1; for smaller t use E z²≥1/4 by even Haar tilting with cosh(t z) increasing in |z|, so the axial entry is largest for every t. The plaquette uses a fixed axis under this conditioning. This argument needs no rare-set or continuum moment hypothesis.

Let C be the actual covariance matrix of these u_i and D=diag(d_i). Integration by parts gives G* (u−E u)=D in column notation, hence M positive definite and D M^(-1) D ≤ C by orthogonal projection. Consequently

    Tr R ≤ (sum_i [48+(2+18 beta)d_i] Var_pi(u_i)/d_i² − N)/2
         ≤ N K_beta,
    K_beta = (48 L²+(2+18 beta)L)/2,    L=(4+6 beta)/12.              (PF5)

The second inequality uses only variance ≤1. On the original stationary source this proves mean squared physical return ≤ K_beta/b for the orthonormalized divergence span. For any r>0 at most N K_beta/r eigenvalues of R exceed r. The remaining directions receive full-space loss ≥ b/(b+r) simultaneously. For beta logarithmic and b a tending to a fixed positive duration choose r=sqrt(b K_beta). Both the discarded fraction and the loss shortfall tend to zero uniformly in spatial volume. This bypasses CD5 completion matching for these observables. They are divergences involving the actual Perron factor, not the bare plaquettes, a complete tower or all fixed-smear words.

## PF4. Test the coherent exception directly

For a unit eigenvector z of R with eigenvalue r, c=M^(-1/2)z satisfies

    1+2r = c*Hc ≤ c* diag(48+(2+18 beta)d_i)c.

More usefully M^(-1) ≤ D^(-1) C D^(-1). Thus every r≥εb forces a covariance eigenvalue ≥ (1+2εb)/(2 K_beta) by the operator norm bound on H^(1/2) M^(-1) H^(1/2) (same nonzero spectrum as I+2R). On a translation sublattice packing of identical orientations all three matrices are circulant on the finite translation group, d constant. For each normalized Fourier column k the sharper test is

    1+2 r(k) ≤ [48+(2+18 beta)d] C(k)/d².

Here C(k) is the full signed equal-time structure factor. Trace control cannot replace this estimate at k=0. For example at the abstract matrix level take D=I, C=(I+11*)/2 with 1 the all-ones vector, M=C^(-1), H=2I. All Gram inequalities hold, yet R=C−I/2 has eigenvalue N/2 on the constant mode. Taking the PF3 equality model, its squared return is (N/(N+2))^b, tending to one if b/N tends to zero. This is a test of the inference, not a Wilson counterexample.

## PF5. Return to the bare mark without discarding the projection error

Write X for the column map of centered traces. Compress PF4 to X using G*X=D, without applying functional calculus to a compression. The stationary structure matrix C_t=X* T^t X obeys

    C − C_(2b) ≥ b D (bM+F)^(-1) D ≥ D H^(-1) D.

Indeed M+F/b ≤ H. This pays an absolute decrement at every momentum already at b=1. In a translation channel the upper bound on C_(2b)(k) is exactly

    [C(k) − d²/M(k)] + [d²/M(k)] r(k)/(b+r(k)).

The first bracket equals the squared norm of X_k−G_k d/M(k). Its full spatial dependence can be probed without differentiating psi twice. With Y_k the Fourier sum of the bare −Delta u_i−grad S dot grad u_i and A_k the matching sum of d_x log k[grad u_i] on one lifted row, G_k=Y_k−2 E_row A_k. For two independent conditional rows A_k,A'_k at the SAME x,

    M(k) = E[(Y_k−2 A_k) conjugate(Y_k−2 A'_k)].

They can be taken as the literal past and future by reversibility, with holonomies oriented out of x. Thus the subtracted projection term needs a signed three-slice contact, with no long temporal extrapolation. Next estimate the low-frequency determinant C(k)M(k)−d² by comparing this contact with the equal-time connected sum on the same stationary law. A large C(k) alone need not make R(k) large. The orthogonal complement still needs a bound even if every divergence direction is paid. No identification of stationary vacuum loss with the periodic BC5 relative-energy ratio, no change of ordered limits or new required gate. B2/L5 and the other ledger obligations remain open at their previous scopes.

## Checks

[Local checker](../../scripts/check_ym_perron_flux.py) tests the clock polynomial, tilted S³ second moments and PF2, projection and evolved return on a coupled two-circle transfer at two quadrature resolutions. The plot stress-tests rank-one concentration. Numerical controls are not 4D equilibrium integration. Analytical derivation only, no kernel or independent acceptance.
