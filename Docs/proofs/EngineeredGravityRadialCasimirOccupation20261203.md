# W50 — Radial constrained energy-Casimir and donor occupation admission (3 Dec 2026)

Scope: time-symmetric spherical charge-even perturbations of the conditional W48/W49 neutral classical Vlasov equilibrium. No full dynamical coercivity theorem, nonspherical inverse, nonlinear gauge-current continuation, or physical device. Audited W49 head 89d5247a79a89fdae90d5b6be501be710ee5fe2d, proof 3f01656133ba7fc6c3e5453b3408ba02b0fcdbfc and parameterized W48 solver bf275f8d4099f22206f7ba0039bca12d044422e1. Targeted audit only. Prior art: Hadzic and Rein, https://arxiv.org/abs/1205.6198; Hadzic, Lin and Rein, https://doi.org/10.1007/s00205-021-01647-2; ADM/canonical Vlasov energy variation and Pauli occupation. Their Einstein-Vlasov coercivity theorems are not theorems for this additional scalar interaction.

## Radial constraint and canonical measure

At time symmetry set extrinsic curvature and scalar momentum zero. Use spherical canonical particle momenta P_r and angular momentum L, so local e=sqrt(m_KK(q)^2+F P_r^2+L^2/r^2), F=1-2m/r. Denote the total distribution by f0, the local orthonormal background momentum by p, its radial component by p_r. Canonical measure is fixed under variation, local momentum measure changes by sqrt(F_new/F). Thus partial_F rho=(rho+p_rad)/(2F) at fixed canonical distribution and q. Set h=r[(rho+p_rad)/(2F)+q'^2/2]. For delta distribution d in canonical variables and eta=delta q, the exact linearized Hamiltonian constraint is
delta m'+h delta m=r²/2[int d e d³p+S eta+F q' eta'+V' eta],
S=int f0 m_KK m_KK'/e d³p.
From the background Einstein equations, (log(N/sqrt(F)))'=h. This positive integrating factor W=N/sqrt(F) is the adjoint weight for the ADM mass variation. For a regular center delta m(0)=0; numerical epsilon truncation uses zero initial perturbation and is not certified. Even radial momentum perturbations give zero matter momentum density, consistent with time symmetry. This does not solve the general momentum constraint for time-dependent or nonspherical data.

## Constrained second variation

For a straight variation in the canonical variables define u=delta F/F=-2 delta m/(r F), and
e1=(m_KK m_KK' eta+p_r² u/2)/e,
e2=((m_KK')²+m_KK m_KK'') eta²/e-e1²/e.
The second variation of rho excluding the term linear in delta²m (m eliminated by constraint) is
rho2=int [f0(e2+u e1-u² e/4)+2d(e1+u e/2)] d³p.
The scalar source energy second variation in the same convention is F eta'^2+2 delta F q' eta'+V'' eta².
For total paired distribution f0=C(Ecut-E)_+, E=N e, the sum of two species Casimirs on equal perturbations d/2 is int d²/C in canonical measure. Hence the radial ADM energy-Casimir Hessian divided by 4pi in dimensionless units and the chosen time normalization is
Q= int r² [W(rho2+F eta'^2+2 delta F q' eta'+V'' eta²)+int d²/C d³p/sqrt(F)] dr.
For an exact regular decaying equilibrium this follows by integrating the twice-varied mass constraint with adjoint W, with ADM lapse at infinity normalized or equivalently energy multiplied by its constant time-gauge factor. On the exact canonical rearrangement path the first variation vanishes and the Casimir is unchanged, so the energy-Casimir Hessian represents the mass curvature on its tangent. The finite-domain numerical evaluation below is an approximation to this form, not proof of the regular/asymptotic hypotheses.

Select d={g,f0}, g=xi(r) P_r, with smooth extension outside particle support. This is even in P_r and preserves the canonical Casimirs and particle counts to first order by phase-space transport. The scalar variation is independent with compact support. Finite sample basis xi=r Legendre_j(2r²-1), independent scalar Gaussian profiles multiplied by (1-r²/36)^3 on r<=6 and zero outside, derivative also zero at r=6. Use positive comparison norm int r²[W(F eta'^2+mu² eta²)+int d²/C d³p/sqrt(F)]. No minimization over general accessible generators, scalar momentum, time-dependent metric, nonspherical modes or gauge fields. The selected radial space does not establish invertibility of the full stationary axisymmetric operator.

## Local evidence and limits

Ran OPENBLAS_NUM_THREADS=1 timeout 90 python /mnt/data/w50/check_engineered_gravity_w50_radial.py, exit 0, on the donor n=1 background f=.1,mu=.2,w=.931974029, q_edge=.001, L=35, central epsilon=1e-5. W48 equations reconstructed locally; the dependency's local Git hash 2bc743d658cc55a41994ee4175146979626cf8ad differs from the fetched remote blob, so exact dependency-byte replay is NOT claimed. New checker independently matched committed blob 63128f5896e18495c41c1adb1997a9ec1dd348f4 and was rerun at that exact hash. 48-point background momentum quadrature, 24 by 12 perturbation momentum quadrature, BVP tolerance 1e-8. Rows (radial grid, basis dimensions, min/max generalized Ritz eigenvalues, max relative first variation residual, adjoint weight discrepancy):
1201,6, .284284469,1.73128573,4.84e-7,1.46e-8;
2401,6, .284284591,1.73128602,8.18e-8,3.64e-9;
2401,10, .254995311,1.76158067,8.47e-8,3.64e-9;
4801,10, .254995353,1.76158072,1.46e-8,9.1e-10.
All tested finite matrices positive. Different scalar scales in different basis sizes are not strictly nested. No interval eigenvalue bounds, momentum-quadrature refinement, full tail or exact second-variation finite-difference replay. Exterior scalar variation vanishes beyond 6 but the linear mass perturbation may persist; outside the perturbation support the local second-order source vanishes in the vacuum time-symmetric spherical model (rho=0, eta=0). Approximate adjoint weight accounts for its propagation. No CI, formal kernel or full dynamical stability.

## Donor fermion occupation: physical admission fails for this fixture

Restoring natural units, dimensionless total phase density f0 is converted to physical particle phase density by M4²/(R² m0^4), because dimensionless density is in units M4²/R² and momentum and energy in units m0. Each charge sign has half the total distribution. The physical occupation per internal state of a fermionic ensemble with g independent states per charge sign is (2pi)^3 M4² f0/(2 g R² m0^4). Use the same inherited donor vacuum normalization R0²=K R/(M4 f mu), K²=2 c0 J''(1)/3, c0=3 zeta(5)/(64pi^6). For donor n=1, m0²=(1+(z0/2pi)^2)/R0². Therefore the required peak degeneracy is
g_min=(2pi)^3 K² max(f0)/[2 f² mu² (1+(z0/2pi)^2)^2].
R cancels. Sampled central C=30.51823027478872, Ecut-Nm=.022164693570611238, g_min=145.026242. Three Dirac species with two particle spin states per sign give g=6, occupation 24.1710; even allowing antiparticle contributions g=12 gives 12.0855. For precisely this donor spectrum and selected classical distribution, Pauli admission fails by a large factor even under generous degeneracy counting. This is conditional on the same chosen vacuum normalization and phase-space density; it is not a universal obstruction to different mu, distributions, interactions, or additional species. Adding species changes the vacuum donor and must not be treated as free degeneracy. A bounded or Fermi-Dirac distribution must be solved self-consistently with the field equations, not obtained by clipping an existing equilibrium. Quantum production, full induced action and physical tests remain open.

## P0

First solve the Pauli-admissible neutral donor continuum with consistent statistics and vacuum, then repeat the radial energy-Casimir and extend to the complete dynamically accessible charge-even metric-constrained space, separating stationary axisymmetric invertibility from dynamical stability. The W49 linear azimuthal current remains a classical comparison; its finite-amplitude continuation and the independent W42 balanced topology are open. Common Jordan receiver and rest-energy reference must use the new admitted distribution with matched conserved particle count. Full asymptotic/central closure, physical spectrum and creation/work accounting remain open. All 12 programmes/36 terminal gates retained.
