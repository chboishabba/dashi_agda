# W107 — All-sector refinement and high-frequency transverse joint rejection (10 Dec 2026)

Continue [W106](EngineeredGravityF8SubsidiarySourceW10620261210.md), [W104](EngineeredGravityF8ConformalWallEnergyW10420261210.md), [W105](EngineeredGravityF8SourceContactW10520261210.md) and [W101](EngineeredGravityF8JointAiryResonancesTensorEnergyW10120261206.md). Entry W106 c35f8105. Original owner blob 02de72db39ea27abb598d0f586399f9d1ce3e839, GN coefficient donor 1cb4a0b01be328202bd3178960663c96f5c20d57, W106 adapter 1dd50f878a79f300cee5cbb4e2c5c6cba4f537b5, W106 source receiver c82e988c3e3fc902e2fe44bb7a9f8a7d984bc1e5. Existing normal elliptic estimate and original material equations reused. Classical manufactured solution method, finite-matrix eigenanalysis, Riccati integration, WKB and Rouché/simple-root perturbation are prior art. New work is their application to the literal W97 discrete operator and the leading signed harmonic residual of the original vector normal chart. This does not add a mandatory normal spectral gate to the W104 causal graph.

## 1. All-sector test of the actual W97 evolution

[Checker](../../scripts/check_engineered_gravity_w107_all_sector.py), blob 4fe3f38f6f2e90c2559519c8432d8f71355726a0, final exact-byte commit 66cfdf24. Use a fixed complex symmetric 5x5 matrix A with every component nonzero and independent material M with all four components nonzero. Let x=n/d, d=1/8, f=(t-1)^3, b_outer=-f_t/N(t,d). Split A into mixed-normal and other entries. Define H=(1+.2(1-x)^2)A_other+x^2(3-2x)A_mixed, J=d x^2(x-1) A. Exact metric p=f H+b_outer J, material m=f M. Both initial positions and velocities zero, inner mixed p=0, p_n(d)=-p_t(d)/N(d), nonzero outer p=f A. Derive analytic time/normal jets; compute Qred with original continuous coefficient operator, R from desired material acceleration minus literal original unforced acceleration with K,w multipliers; C from original Israel variation and stress, V=-original divtrace of exact profile. Confirm wall acceleration, skew, normal rows and free outgoing rows independently. The manufactured source is not the original quadratic source; V is prescribed to make this test total harmonic zero, not a physical source admission. Test the actual W106 ghost/RK4 update, not a new discretization.

Six bounded local runs at k=3,32, 8/16/32 normal cells, dt<=.1 dn and .1/(1+k), t=1..1.05. Pinned extracted original material/boundary slice SHA256 a9247815595e7de537d573db171934d8b16dbf0e44816c9f8962921ca6f6e16b, original GN coefficient slice, original divtrace transcription. The full checkout CLI remains unexecuted. At k=32:
| quantity | 8 cells | 16 cells | 32 cells |
|---|---:|---:|---:|
| scalar metric | 1.377490621e-6 | 3.643376121e-7 | 9.245888951e-8 |
| vector metric | 6.156215399e-7 | 1.634150308e-7 | 4.150362484e-8 |
| tensor metric | 5.276778808e-7 | 1.400702075e-7 | 3.557450071e-8 |
| scalar material | 1.785640816e-8 | 5.033120626e-9 | 1.295197506e-9 |
| vector material | 6.337064784e-9 | 1.795230080e-9 | 4.628645469e-10 |
| independent harmonic | 1.984852628e-4 | 5.079081742e-5 | 1.278369067e-5 |
| independent inner boundary | 2.952315934e-4 | 7.578103277e-5 | 1.910612469e-5 |
| independent outer free | 6.873140564e-4 | 1.770849164e-4 | 4.471306567e-5 |

All 48 pairwise refinement comparisons (metric/velocity in each sector, material position and velocity, independent harmonic/inner/outer free residuals across two k and two doublings) improve by >3. Imposed outer row residuals <1e-10 are not substituted for independent traces. Scope observed near-second-order convergence for these fixtures only.

## 2. Independently assembled discrete operator

[Checker](../../scripts/check_engineered_gravity_w107_discrete_spectrum.py), blob c63cd0f9df319043ba4c0474504d4553764c0f80, e85dd7ab. Assemble the exact finite linear RHS in block matrix form from original normal stencil, inner Israel/material columns and W97 outer receiver; remove eight constrained inner mixed position/velocity coordinates, not arbitrary gauge modes. At each grid/mode compare A times independent complex vector with literal W106 rhs on the same active coordinates. Freeze at t=1.025. Compute all eigenvalues/eigenvectors, RK4 polynomial growth and actual independent derivative harmonic diagnostic per unit material amplitude. Dimensions 270/510/990 for 8/16/32 cells. 12 tests at k=0,32,128,512. Leading real rates on 32 cells .520224312,.487821208,.487805108,.487804882. For k>=32 leading material fraction is 1 transverse to within roundoff; the material mode is not a grid-scaled exploding rate. Independent harmonic residual per material on 32 cells at k=32,128,512 is .0529119,.0113413,.00195663; the grid is underresolved when k dn large, so these are not the continuum coefficient. RK4 eigenvalue modulus gives no additional large eigenvalue growth in these tested rows. These are frozen finite matrix diagnostics, not a nonnormal evolution bound, all-k discrete stability, exact eigenvalue enclosure or physical mode.

## 3. Original curved vector chart, one order beyond W101

Fix t in [1,1.05], z in a compact complex disc about either z0=(1+-i sqrt(3))/(2t), bounded and Re z>0. k positive tends to infinity. In original packed normal equation write s(n)=1/a, D=3c/a-N_n/N and M3 the original tensor lift from the spatial frame connection generator along Fourier axis 3. Then
    P_nn=k^2 s^2 P-2 i k s M3 P+D P_n+B0(t,n,z)P,
where B0 and its derivatives are bounded on the compact collar and z set. This is literal W93/GN donor with z fixed, not a flat replacement. Use the left recessive WKB lift P=e^(-k integral_0^n s) A(n), A(0)=I, with
    A'=[(D/2-s'/2s) I+i M3] A.
Substitution cancels the complete order-k coefficient; remaining residual is bounded times the exponentially decaying lift. Smooth cutoff supported before d gives exponentially small cutoff errors. In y=k n the normalized equation has uniformly positive real leading potential s^2 and O(1/k) bounded coefficient perturbations. W101 uniform two-end Dirichlet inverse by coercivity and fixed-width trace estimates corrects a residual O(k^-2) in L2_y into a normalized endpoint derivative error O(k^-2), hence physical derivative error O(k^-1). Construct right lift analogously with exp(k integral_d^n s), A_r(d)=I and opposite i M3 sign, giving its growing-right derivative k/a(d) I+O(1). Left derivative at right and right derivative at left are O(k^-1) after correction. Actual W97 growing-right symbol inverse is O(k^-1) for bounded z (same triangular principal receiver as W101 with z/k tending to zero); outer correction amplitude O(k^-2), so its inner derivative does not change first matrix correction. Thus the original outer-selected normal graph at inner is holomorphic on these compact discs, with uniformly valid expansion
    -P_n(0)=[(k/t)I+((s'/s-D)/2)I-i M3(0)+O(k^-1)] P(0).
Written estimate conditional on W101 normal inverse construction; constants not explicitly bounded. The O(k^-1) error is in physical admittance, not normalized admittance. No division through turning poles.

Restrict to exact invariant vector sector x=p_0A,y=p_3A,h=p_nA, v=m_A. Inner h=0, y_n=0, x_n=3(w-K)x-6w(z-b)v, b=1/t. The original M3 sends x into y with coefficient -b, y into h with coefficient -k_n; its h,x entry vanishes. Therefore, writing the actual admittance above in the two Neumann rows,
    x=(6 w t/k)(z-b)v+O(k^-2)v,
    y=-(i/k)x+O(k^-2)x,
    h_n=O(k^-1)x.
The material equation is Delta(z)v=z x, Delta=z^2-bz+b^2. Reduced scalar determinant for each vector polarization is Delta-6wt z(z-b)/k+O(k^-2) on compact z disc. Delta has simple roots z0. Holomorphic WKB estimate and Rouché on fixed small circles about z0 give one reduced root in each disc for sufficiently large k, and Taylor expansion gives z=z0+-i 2 sqrt(3) w/k+O(k^-2) (sign corresponding to z0). Uniform in t on compact slab using separated simple roots and positive w. This is actual continuous frozen reduced root existence asymptotically, not certified interval for any specific k.

## 4. Joint receiver rejects the retained branch

The exact original divtrace row in normal-parallel frame is
    c_A=-(z+4b)x+i(k/t)y+h_n+(k0+4kn)h,
where k0=N_n/N and kn=-c/a; p is tracefree in vector sector. The four b contributions arise from both frame connection terms, not an independent fit. At inner h=0 and i(k/t)y=b x+O(k^-1)x, so
    c_A=-(z+3b)x+O(k^-1)x.
For normalized nonzero v and the reduced roots,
    k c_A/v -> -6wt (z0-b)(z0+3b)
              = (w/t)(15 -+9i sqrt(3)).
This is nonzero (real part 15w/t>0). Consequently sufficiently large k frozen reduced transverse branches do not solve the homogeneous joint harmonic equations. Both polarizations and opposite frequency signs covered. There is no statement excluding every finite-k reduced mode or proving physical variable-time stability. Unscaled c_A/v tends to zero and is an inadequate diagnostic; retain the k-scaled receiver. The actual decoupled variable-time transverse equation v_tt=v_t/t-v/t^2 gives v=t(A+B log t), since v=t y(log t) turns the equation into y_tautau=0. The frozen roots must not be interpreted as exact exponential solutions of the variable-time system.

[Continuous diagnostic](../../scripts/check_engineered_gravity_w107_transverse_root.py), blob 17b180fd846bb78b0f38791c9c2f367cc2b812a1, 4c991b9f. Integrate original 3x3 normalized Riccati graph backward from W97 outer, actual original wall/material rows, complex root solve and independent original harmonic receiver with v=1; two solver tolerances for root evaluation. t=1.025, k=128,512,2048,8192. Results:
| k | Re z | k Im(z-z0) | k c_A/v real | imaginary | relative error vs predicted residual |
|---:|---:|---:|---:|---:|---:|
|128|.487805101915|.266371656|1.128310622|-1.172282748|.0211322|
|512|.487804881454|.262725637|1.110646922|-1.154118947|.00523136|
|2048|.487804878102|.261824776|1.106272387|-1.149645610|.00130465|
|8192|.487804878050|.261600219|1.105181320|-1.148531427|.000325965|
Predicted k Im shift .2615254243; predicted scaled residual 1.1048178595-1.1481603995 i. All material residuals <2e-8; actual last 5.55e-17. Numerical tests use extracted coefficient/owner functions, no interval root enclosure. Five grouped SymPy controls of actual vector connection row, M3 components, polynomial root, scaled product and Euler rechart passed. [Agda exact algebra](../../DASHI/Physics/Gravity/EngineeredGravityF8TransverseRejectionExact.agda) 6d2f30d3, [Lean mirror](https://github.com/chboishabba/dashi_lean4/blob/ef1cd54548c62da8a758f3e50037733c28d653c8/AgdaMirror/F8TransverseRejection.lean) ef1cd545, written entrywise proofs not kernel checked; no claim of formal analytic WKB. Visual generated from executed results and inspected; it displays unscaled and scaled residual side by side.

## 5. Actual capture remains controlling; no invented substitution

Local filesystem and file Library search did not find current original source.npz/shared-history.npz or current full checkout. PR changed paths inspected (historical receipts not the actual packets). GitHub connector fetches original owner and individual pins, first six dependency blob checks match; attempted full dependency audit hit connector call limit. No direct connector checkout transfer available into this local runtime, DNS unavailable and direct download refused. Full original capture remains unexecuted, not a failure of its physics or a claim all dependency pins verified. Do not repurpose manufactured sources as original capture. Existing W96 capture runner, W97 interval stress, W105 bounded signed coverage and W106 source/runtime receiver remain the correct route. No new receipt artifacts or CI; all three literal test scripts local syntax checked and matching Git blobs. Next original immutable capture on available checkout, same-source W105/W106 residual budgets, actual W97 replay and independent source/mesh refinement, W104 constrained graph, D1 weak ADM, D2/D3 nonlinear continuation, G3/G4 native and physical gates. No new spectral route mandatory. Written proofs partialPaid/sourceBacked, actual source and physical leaves open.
