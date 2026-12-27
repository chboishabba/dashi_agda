# Atom369-Hopf physical gate audit

Status: **not physically closed**. This document is the authoritative boundary
between repository implementation and external evidence.

## Gate ledger

| Gate | Repository state | Required artifact |
|---|---|---|
| Action-derived Higgs parameters | Open | One action-level (G_2), VEV, canonical kinetic map, pole equation, and physical eigenvector derivation |
| Authoritative HEPData | Open | Raw CMS/ATLAS payloads, covariance/correlation tables, SHA-256 manifest, and frozen train/holdout split |
| NV apparatus data | Open | Raw double-quantum Ramsey/gradiometer traces, source moment, distance, noise spectrum, controls, and calibration receipt |
| FRC transport/stability/burn | Open | Same-shot formation, density/temperature/current/field histories, stability spectrum, burn/products, wall/coil loads, and momentum/energy telemetry |
| Independent receipt | Open | Blind protocol, signed raw-data digest, independent analysis, replication, and promotion signature |

## Authoritative collider source targets

The source targets are official CMS publication records, not yet downloaded payloads:

- CMS SMP-20-003 Drell–Yan publication page, including differential cross sections and covariance resources:
  <https://cms-results.web.cern.ch/cms-results/public-results/publications/SMP-20-003/index.html>
- CMS HIG-23-013 combined 138 fb(^{-1}) differential Higgs measurement:
  <https://cms-results.web.cern.ch/cms-results/public-results/publications/HIG-23-013/>
- CMS HIG-21-009 (H	o ZZ	o4ell) fiducial/differential measurement and HepData link:
  <https://cms-results.web.cern.ch/cms-results/public-results/publications/HIG-21-009/index.html>
- HepData record exposed by the HIG-21-009 publication page:
  <https://www.hepdata.net/record/ins2659285>

The official CMS material confirms the relevant measurement scope, but the gate
still requires the actual machine-readable tables and covariance payloads to be
downloaded, hashed, and placed into the repository. A publication page is not a
HEPData authority receipt.

## NV gate

The repository contains geometric NV/crystal prior art and a conditional
benchmark entry. It does not contain raw NV traces or a calibrated source and
receiver pair. The existing audit therefore remains ordinary magnetostatics:

[
B_{m axial}(r)=rac{mu_0}{4pi}rac{2m}{r^3}.
]

No (R_{m phase}), biological signal, or remote-detection claim can be
estimated until (m), receiver noise, contrast, interrogation time, geometry,
and controls are supplied by an apparatus.

## FRC gate

The repository already owns MHD/Navier–Stokes and FRC bookkeeping. The new
Atom369 adapter defines the candidate phase channel and the (R_{m phase}=0)
ordinary-MHD limit. It does not contain a physical FRC shot, transport
coefficient identification, stability spectrum, burn history, wall/coil load
history, or field/plasma/boundary momentum ledger.

## Promotion rule

The final promotion remains false unless all five gates are true:

[
{m promote}
=
H_{m action}land H_{m HEPData}land H_{m NV}
land H_{m FRC}land H_{m independent}.
]

No benchmark, simulation, publication page, or source attribution is substituted
for a missing physical receipt.
