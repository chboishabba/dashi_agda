# NS369 Radii-Polynomial Generator

Date: 24 December 2026

## Generator

`scripts/generate_ns369_radii_poly_certificate.py` emits the exact tuple

`(xbar, Y0, Z0, Z1, Z2, r0, [I1], [I2], [I3])`

as JSON with every rational represented by numerator/denominator pairs.
It uses only Python's standard-library `fractions.Fraction` and fails closed
if the radius, decay weight, radii polynomial or any channel threshold
condition is invalid.

Run:

```bash
python3 scripts/generate_ns369_radii_poly_certificate.py \
  --mode synthetic-linear \
  --self-test \
  --output /tmp/ns369-radii-poly.json
```

## Synthetic benchmark

The default benchmark is a degree-two semidiurnal support test with:

- `nu = 2`;
- `Y0 = 1/1000`, `Z0 = Z1 = Z2 = 1/10`;
- `r0 = 1/100`;
- `I1 = 1`, `I2 = -1`, `I3 = 1` at the Galerkin centre;
- dual norms and helicity constant equal to `1/10`;
- thresholds `tau1 = tau2 = tau3 = 1/2`.

The exact radii polynomial is:

```text
1/1000 + (1/10 + 1/10 - 1)(1/100) + (1/10)(1/100)^2
= -699/100000 < 0.
```

The channel intervals are:

| channel | interval | threshold | sign |
|---|---:|---:|---|
| I1 | [999/1000, 1001/1000] | 1/2 | positive |
| I2 | [-1001/1000, -999/1000] | 1/2 | negative |
| I3 | [99799/100000, 100201/100000] | 1/2 | positive |

## Promotion boundary

This benchmark proves the generator and transport pipeline, not the physical
tidal-Boussinesq solution. Physical promotion requires replacing the synthetic
`xbar`, residual bounds, tail bounds and channel centres with independently
validated Galerkin/interval output. The generated JSON is then consumed by
`NS369VortexFossilRadiiPolyCertificateExact.agda` as proof-field data.

## Corrected helicity and Agda emission

The certificate now carries `xbar_norm` explicitly. The helicity error is:

`C_hel * (2 * xbar_norm * r0 + r0^2)`.

`centerAndErrorsFromInput` returns the three error radii:

`(||I1||_* r0, ||I2||_* r0, C_hel(2 ||xbar||_nu r0 + r0^2))`.

The generator accepts:

```bash
python3 scripts/generate_ns369_radii_poly_certificate.py \
  --self-test \
  --output /tmp/ns369-radii-poly.json \
  --emit-agda /tmp/NS369VortexFossilSyntheticBenchmarkWitness.agda
```

The emitted Agda adapter contains exact `RadiiPolyInput` data and a
reducible `verifyRadiiPolyInput ... ≡ true` check. It does not synthesize
strict interval or continuum proofs that are absent from the external
certificate.
\n## Proof lifting and verification status\n\nThe Agda layer now exposes\n`verifyRadiiPolyInput→Certificate`, which extracts the three propositional\nstrict-inequality proofs from the decidable Boolean check and constructs a\nfull `RadiiPolyCertificate`.\n\nThe `--emit-agda` exporter now emits both the exact input and the full\ncertificate constructor.\n\nKernel execution is deliberately deferred. The source has been wired, but\nno kernel-acceptance claim is made until the branch is checked with the\nrepository's Agda command.