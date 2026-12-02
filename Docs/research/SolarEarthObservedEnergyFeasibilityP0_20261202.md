# P0 solar–terrestrial receiver feasibility: observed source and reverse economics (2026-12-02)

## Decision target
Estimate accessible *replenished* natural work, identify physically compatible material-state changes, then compare net load power under matched forcing and restored storage. No new certificate architecture. Neither global flux nor a coupling proxy is receiver admission. Keep photon/global atmospheric circuit, solar wind/magnetosphere and stored energy distinct; only disjoint boundary fluxes can be added.

## Executed original-source cut
Pinned source commit 57e509d29202b85cbea10964911bd100fa818d81. OMNI blob 686495022bfc3e3bd08dcbd80f7761ed445f3081, monthly manifest SHA256 d18cb7e46efff4e00e319d879de65978c5ae40fd81b034dc0a9c3ec900e47300 (manifest value, not recomputed in this execution). GitHub connector lines 24631–24840, 210 consecutive timestamps, 2017 day 352 02:30–05:59 UTC. Independent JavaScript calculation executed directly on the returned rows; 170 jointly valid, 40 rejected (fill or nonpositive field), no imputation. The accompanying Python replay is authored, not executed on raw file here.
 
| Quantity | Mean over joint valid minutes | Observed 170-minute integral |
|---|---:|---:|
| Proton kinetic incident flux | 0.001159823308 W/m² | n/a |
| Proton kinetic incident power, fixed 10 RE disc | 1.4789616578253e13 W | 1.5085408909818e17 J |
| Akasofu-type epsilon, total IMF magnitude | 2.4172447611253e11 W | 2.4655896563478e15 J |
| Epsilon, transverse IMF magnitude sensitivity | 8.1542348122259e10 W | 8.3173195084704e14 J |
| Speed | 591.261176 km/s | n/a |
| Proton density | 6.721882 cm^-3 | n/a |

Fixed disc is a scenario, not measured magnetopause area; proton-only flow omits alpha, thermal and magnetic contributions. Epsilon is a semiempirical coupling proxy, not an independent power meter, a rigorous bound, or a confidence interval. Neither epsilon estimate is added to incident kinetic power. Observed-only integrals do not represent the full 3.5 hours. Excluded minute offsets from 02:30: 34,37,38,47,48,64,71,72,73,74,75,76,77,78,83,94,97,98,99,124,125,138,141,148,149,150,163,173,176,180,181,182,183,184,185,186,187,188,189,197.

Source authority: NASA OMNI HRO record layout https://omniweb.gsfc.nasa.gov/html/sc_merge_data2.html (words 14,18,19,22,26); Akasofu 1981 DOI 10.1007/BF00218810 and published variants https://doi.org/10.1029/2009JA014737 and https://doi.org/10.1029/2011ja015971 (transverse convention sensitivity, not independently fitted here). SI epsilon = 4π/μ0 × (7 RE)^2 × V × B^2 × sin^4(theta/2); theta from GSM By,Bz, sin^4 = ((1−Bz/Bt)/2)^2, zero when Bt=0 by explicit convention.

Radar connector decoded 4,167,501 bytes, HDF5 magic 89 48 44 46 0d 0a 1a 0a, independently computed SHA256 d62180251bf74884910831c522ada43d9bec084d3f9ca6323f67c575ee05708d, matching original structural receipt. Hash implementation passed known abc vector. Local HDF5 transfer failed (DNS and download bridge); no new radar profile replay, IMAGE alignment, conductance, MHD replay, or receiver acceptance. Prior receipt lists 8,112 context rows including CO collision frequency, VO LOS speed, NE, TI, TR, PM and PO+; fields are not by themselves a complete tensor or 3D velocity.

## Coarse whole-system economics
Existing owners: Docs/research/SmithFilsingerSunEarthCoupledGlobalCircuitMaxCut20261116.md; scripts/check_smith_filsinger_earth_admittance_access.py (DCColumn, passive Debye port), scripts/check_smith_filsinger_global_source_access.py; merged PR #1524. Reuse their disjoint boundary and same-exogenous matched trajectories rather than build another proof hierarchy.

For a conditional Thevenin source V_oc, R_s and competing passive shunt G, optimize nonnegative load conductance g. P_load=V_oc² g/(1+R_s(G+g))²; derivative changes sign at g=G+1/R_s, yielding P_max=V_oc²/[4 R_s(1+R_s G)]. Reduced competing conductance can increase deliverable load at fixed source parameters, but a real material change may alter the upstream source and losses, so this is a local analytic discriminator only. Compare eta*(P_max1−P_max0) to all incremental preparation/maintenance/recovery costs on a restored cycle. More conductivity, resonance or field amplitude alone does not imply more delivered work.

For an illustrative global proxy P and unchanged end-to-end eta=0.2, extra admitted fraction must exceed C/(eta P). At a hypothetical 1 MW all-in incremental cost, the thresholds are 2.0685e-5 (total-B proxy) or 6.1318e-5 (transverse proxy). These are reverse targets, not achieved collection fractions. If source or eta changes, compare eta1*f1*P1−eta0*f0*P0−C instead. If passive base is zero, this is absolute net; otherwise incremental improvement must also be checked for positive total net.

## Remaining welds ordered by decision value
1. Radar/IMAGE/OMNI joint window, field and velocity inversion with rank/quality/uncertainty; use direct measured collision frequency where valid, composition-specific collision closure otherwise. Need neutral wind and B, electron collisions, resolved altitude and distinct Pedersen/Hall terms. No 60-second source cadence may be upsampled into observed ULF phase.
2. Construct signed ionospheric Poynting/particle/Joule/storage partition with compatible supports and lags. Evaluate Lin simulation on its original units/grid and scenarios; do not fit model ULF power as observed event power. Calibrate ground impedance with AusLAMP, and do not transport Queensland geometry to EISCAT without a valid geographic model.
3. Compare passive and modified impedance and upstream source response at same forcing and initial conditions with explicit receiver load. Quantify full material-state creation, maintenance, decay and return; use matched controller cost and storage closure. Backsolve required local effective aperture and coupling before selecting antenna.
4. Produce uncertainty-aware positive or negative net and passive-incremental feasibility frontier; if indeterminate report the dominant missing discriminator, not a positive claim. No physical intervention proposed or admitted here.

Run from repository root: python scripts/solar_earth_observed_energy_p0.py --selftest; python scripts/solar_earth_observed_energy_p0.py. No CI, Agda execution or committed Python raw replay claimed. Source calculations above independently executed on connector text.
