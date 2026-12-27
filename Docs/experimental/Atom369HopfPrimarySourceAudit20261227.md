# Atom369-Hopf primary-source audit

This ledger distinguishes source-owned measurements from DASHI adapters and
candidate values. It does not promote a model-specific coupling.

## Verified repository-owned source records

| Lane | Source-owned record | DOI / identifier | What it supports | Boundary |
|---|---|---|---|---|
| CMS below-Z Drell–Yan | CMS-SMP-20-003, HEPData tables t43/t44 | Publication DOI 10.1140/epjc/s10052-023-11631-7; HEPData DOI 10.17182/hepdata.104472 | Measured angular/covariance payload | Does not establish an Atom369 coupling |
| LHCb angular moments | LHCb B0 angular moments, HEPData ins1486676 | Publication DOI 10.1007/JHEP12(2016)065; HEPData DOI 10.17182/hepdata.75193.v1 | Existing repository correspondence artifact | LHCb is not CMS; no cross-labeling |
| Modified-KK toroidal-solenoid null | Tajmar, Olek, Neunzig, 2026 | DOI 10.1142/S0217751X26501472 | Null-control geometry and resolution context | Not a universal KK exclusion |
| Shielded/vacuum anomalous-force null | Tajmar et al., Scientific Reports 14, 19427 (2024) | DOI 10.1038/s41598-024-70286-w | Independent force-null baseline | Does not test the exact Atom369 phase-curl tuple |

## Candidate values requiring direct primary-paper attachment

The benchmark JSON currently contains candidate values for:

- Cs fountain Allan deviation and systematic floor;
- 27Al+ clock stability and systematic floor;
- torsion-pendulum torque/force ASD.

These remain candidate rather than verified until a primary paper, table, or
instrument record is attached to each exact number. Search-result summaries
are not used as evidence.

## Experimental attribution rule

Historical or public claims associated with Ning Li, Amy Eskridge, and Thomas
Townsend Brown / Winterhaven are source-context only. The repository's existing
source registries and diligence modules remain the attribution owners. This
ledger only references those owners and does not reassign authorship.

## Promotion boundary

A positive result requires a pre-registered, blinded, symmetry-reversed,
Maxwell-null measurement with raw telemetry, environmental channels, a
field-momentum accounting record, and an independent signed reproduction
receipt. Until then:

- physicalRGMapInhabited = false
- positiveAnomalyReceipt = false
- promotion = false
