# Bi/InSb fractal benchmark — DASHI 369
Source: Canyellas et al., Nature Physics 20, 1421–1428 (2024), DOI 10.1038/s41567-024-02551-8. Methods and Extended Data Table 1 supply the fitted hopping, onsite and spin–orbit parameters and onsite SOC; authors' numerical code is available on request. This is an independent implementation, not a copy.
## Donors audited at #1291 c68b44f37c89b54d9ba0b5ef18ab4753c7dd5f04
- LocalFibreHyperfabricExact: typed incidence, compatible section, selected consumer reduction; triadic refinement versus fibre dimension.
- TypedHyperfabricPantsGluingBridgeExact: typed seam with explicit interface match, not automatic rewriting.
- JInvariantSignedFibreFractalBidiExact: signed orientation and scale, no analytic same-object identification.
- docs/schur_ns_ym_productive_join.md: BlockSchurCoercivity / BalabanFiniteOneStepCore; structural donor only, not coercivity for complex resolvents.
- #1559 f98b3f6f0f09731b0996321c346311789d910b92 metadata: compact recovery scope; source weld pending.
## Executable cut
scripts/bi_fractal_369_reference.cjs: spin blocks, directional Slater–Koster hopping, explicit graph union, complex resolvent, leaf and recursive boundary elimination, shared onsite subtraction, cache by scale and parameters, retain selected target through hierarchy, singular pivot refusal retaining all local coordinates. Ideal cell side 3, point gluing and only within-leaf bonds; not measured geometry or induced full triangular lattice. Per-spin orbital trace LDOS, not continuous hydrogenic STM map. No Rashba in source tight-binding model; Rashba belongs to continuum model.
At z=E+i eta, eta>0, Hermitian H gives invertible interior and Schur complement. At real poles retain unresolved coordinates rather than discard. Pivot threshold is numerical, not certified condition bound. Compact response is consumer-specific, not a full spectrum or all modes.
Executed reference in JS isolate: 254 checks; maximum absolute boundary/LDOS discrepancy 1.5987211554602254e-14; depth 8 cached 9 levels. No Agda kernel or GPU acceptance. Replay locally with node; no CI.
## Roadmap
P0 published model + ideal direct/recursive parity: executed. Actual coordinates, source data and hydrogenic LDOS outstanding.
P1 typed carrier weld: map cell address to shared site identity, hopping orientation, spin/orbital fibre; prove seam correction and C3 covariance (orbital rotation not scalar permutation).
P2 prove Schur gluing/reopening and determinant accounting over complex field; retain singular subspaces or entire unresolved block; check exact algebra separately. Do not use positive-real coercivity theorem as complex resolvent proof.
P3 physical source comparison: recover Fig 3 coordinates and data, reproduce LDOS maps with source broadening and orbital basis; compare 0, .138, .220 eV theoretical windows against experimental .016, .097, .238 V, not equal-energy assumption.
P4 negative controls: SOC=0 (implemented), symmetry breaking, disorder; continuum intrinsic/Rashba comparison separate. Verify local topology invariant and transport, not LDOS-only promotion.
P5 native sparse/GPU timing and memory vs dense, then transfer to TOE/π/YM/LILA only after same-object gates. No zero-loss hardware or TOE validation claim.

## C3 cut
Reused ThreeChannelC3EquivarianceGateExact.OrderThreeAction. BiFractal369BarycentricC3Exact provides source-written arbitrary-depth address action and rotation-equivariant dyadic embedding, plus a concrete shared junction. Agda kernel not run. Independent c3 audit checks Slater–Koster bond covariance, spin-block onsite covariance, orbital R^3 and ideal site-set invariance: 3655 checks, max 2.220446049250313e-16. This is not yet the typed global-section or Schur equivariance proof. The ideal SOC=0 control also exhibits corner enhancement; do not infer protected topology from LDOS enhancement alone.
