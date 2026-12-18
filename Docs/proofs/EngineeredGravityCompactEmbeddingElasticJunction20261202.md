# W38 — Compact embedded junction and elastic reverse source

Scope: classical Einstein gravity, c=1 except SI energy, kappa=8 pi G5/c^4. Reuse master donor scripts/ksw668_brane_original_maxcut_exact.py (901638231355c36872b8b19cfc4caa47d07d5def), scripts/ksw668_brane_winding_allmode_linear_stability.py (fb09b060182bfd51c4e0ba224922ca03f5b72c69), scripts/ksw668_brane_bulk_shortcut_same_metric.py (2f26753be01b4a7b7ff7caed0406ce925deda54c), read at 57e509d29202b85cbea10964911bd100fa818d81. PR head a4466d22e92d90eff5e7b5dac0f67f8895024deb. Targeted audit only. Preserve original Caldwell–Langlois and Israel attribution; elastic sound-speed prior art: Battye and Moss, Phys Rev D 76 023005 (2007), https://doi.org/10.1103/PhysRevD.76.023005.

## Compactification without substituting receiver geometry

Double a bounded flat spatial region across its static boundary, with common time. Let outward principal curvatures of the boundary in R4 be k_i. The donor convention K^i_i=-k_i gives rho=2 sum(k_i)/kappa, p_i= -2 sum_{j!=i}(k_j)/kappa; hence rho+p_i=2 k_i/kappa. This is a distributional static Einstein–Israel construction, not a lab exterior.

The round tube around a circle, major radius A>r, has spatial topology S1 x S2 and principal curvatures cos(alpha)/(A+r cos(alpha)),1/r,1/r. Its inner half violates shell NEC in the circle direction. With area element r^2 (A+r cos(alpha)) sin(alpha) d alpha d beta d theta, the integrated negative part of rho+p_theta is 4 pi^2 r^2/kappa independent of A. Therefore the original winding cylinder cannot simply be capped by this torus with a canonical NEC scalar. This obstruction concerns this static flat double only, not arbitrary curved bulks or toroidal shells.

## Compact round positive source and actual radial junction

Double two spatial four-balls of radius R; spatial bulk topology S4, shell S3. Static stress rho0=6/(kappa R), p0=-4/(kappa R) is DEC and NEC admissible. Antipodal induced travel time pi R, bulk null chord 2R; relative saving 1-2/pi. This is a compact universe, NOT an asymptotically flat local object or a laboratory device. Static lapse one, neutral static acceleration zero, no regular bulk Riemann away from shell. E_shell=12 pi^2 R^2/kappa=3 pi c^4 R^2/(2 G5); this is proper shell energy, not ADM or creation work. A dimensional example G5=G4 ell is conditional only, not established for this compact double.

The coupled round-shell moving Israel density is rho=6 sqrt(1+dot(r)^2)/(kappa r). With no bulk flux and isotropic shell conservation p=-rho-r rho'/3, the exact radial first integral is dot(r)^2+V=0, V=1-(kappa r rho/6)^2. Static equilibrium requires p0=-2rho0/3. With beta=dp/d rho at equilibrium, V''(R)=-2(2+3 beta)/R^2. Thus radial linear restoring sign requires beta<-2/3. This does not automatically admit nontrivial finite perturbations on the fixed zero-energy constraint; bulk/constraint-compatible neighboring data must be constructed separately. The differentiated acceleration equation and its linearization are necessary diagnostics, not full constrained stability.

Canonical S3 identity-map texture plus tension has rho=T+3 f^2/(2r^2), p=-T-f^2/(2r^2), tuning T=3/(kappa R), f^2=2R/kappa, beta=-1/3. V''=-2/R^2. Static canonical material exists but radial acceleration equation has an unstable mode, in contrast to cylinder probe stiffness.

## Elastic alternative: same static geometry, different tangent

Use material map to a target S3 of radius R, B the target-metric pullback strain endomorphism in material indices (spatial background B=I), b=tr(B)/3. Local covariant action -integral sqrt(-h) rho(B), with
rho(B)/rho0=1+(b-1)/2-3(b-1)^2/16-tr((B-bI)^2)/48.
This is an effective local constitutive law near I, not a globally bounded energy or identified physical material. On isotropic r, b=R^2/r^2, p=-rho+2b rho_b/3. Identity map solves background material E-L by rotational symmetry (no invariant target tangent vector); stress obeys Codazzi. At I, rho,p match Israel, beta=-5/6, V''=1/R^2. The differentiated radial equation has restoring frequency squared 1/(2R^2). At principal-symbol level local inertial coefficient is (rho0+p0)/2=rho0/6, transverse rank-one strain quadratic coefficient rho0/8, longitudinal rho0/36. Hence c_T^2=3/4, c_L^2=1/6; both positive and subluminal despite beta<0. This removes the simple fluid sound-speed objection, NOT the full gravitational perturbation or global material-energy objection. No claim that the fixed zero-energy radial first integral supports an oscillating nonlinear orbit.

## Remaining whole-system welds and acceptance

1. Compact external matching: construct regular bulk exterior or explicitly retain compact-universe boundary; solve constraints/junction for same material map and reservoir. No port to Earth supplied.
2. Coupled stability: full constrained scalar/vector/tensor harmonics, including l=0 admissible neighboring initial data, l=1 gauge, higher modes, gravity canonical energy and causal boundary conditions. Local material principal symbol and radial acceleration sign do not pay this.
3. Source to receiver: use same gravitating metric, calibrated retarded tensor response, clock and tides, external neutral acceleration and duration. The static round interior gives zero neutral acceleration. Do not use chord gain as gravitational force.
4. Compare W24 same-target positive-Hessian frontier with energy/work/size and source normalization. This compact family may improve causal geometry while failing the acceleration target. Alternative gravitational action and supported nonlinear RMHD remain open; no universal exclusion.
5. Test: timeout 90 python scripts/check_engineered_gravity_compact_embedding.py. Local equivalent SymPy body passed before commit, no byte-identity receipt or formal kernel check; original master donors inspected, not rerun. No CI. All 12 lanes/36 terminal obligations retained.
