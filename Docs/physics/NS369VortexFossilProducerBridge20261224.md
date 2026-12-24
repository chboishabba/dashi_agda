# NS369 vortex-fossil producer bridge

**Date:** 24 December 2026  
**Owner:** DASHI / NS369 producer bridge  
**Status:** source-written Agda bridge committed on
`agent/vortex-fossil-369-producer-bridge-20261224`; kernel acceptance has not
been run in this environment.

## External source and attribution

The motivating external hypothesis is:

- Lays Schneider, Mike Wofsey and L. Merritt, *Coherent Vortices in the Mantle:
  A Scaling Theory for LLSVPs and the Iceland Plume*, Qeios, 10 July 2026,
  https://www.qeios.com/read/PAQZHD

The mantle-vortex/fossil hypothesis, its geophysical interpretation, and its
empirical claims remain external. This bridge does not attribute them to DASHI
and does not promote them to a theorem.

## Reused DASHI owners

The implementation reuses:

- `BalancedTernaryAntipodalOrbitExact` and
  `BalancedTernaryAntipodalResidualCodecExact`;
- `Base369Ternary27SignedSymmetryMonsterIntertwinerExact` for coordinate
  reflections;
- `TrialecticThreeCellHyperformSynthesisExact`;
- `TypedHyperfabricPantsGluingBridgeExact`;
- the existing NS/369 closure ownership boundary.

No parallel antipodal codec, reflection carrier, or generic pants-seam formalism
was introduced.

## New DASHI bridge

`DASHI.Physics.Closure.NS369VortexFossilProducerBridgeExact` defines:

[
P = G(x_+,x_-,r)
]

where the producer contains both input cells, the synthesised cell, and the
relational orientation residual. It proves:

- vertical reflection action;
- horizontal reflection action;
- antipodal involution;
- residual involution;
- producer-first synthesis;
- producer equivariance;
- exact round-trip between producer and the 369 three-cell carrier;
- retention of the orientation residual alongside the carrier.

The producer is deliberately not identified with either input.

## Boundary

This closes the finite producer/interface layer only. It does not yet provide:

- a physical rotating-Boussinesq or phase-field evolution;
- a cooling/crystallisation persistence theorem;
- a continuum or cutoff-uniform NS estimate;
- an LLSVP identification;
- a Clay NS result;
- empirical support for the external vortex hypothesis.

The next legitimate extension is a typed locking/persistence consumer that consumes
the producer and an explicitly supplied phase/composition transition witness.
