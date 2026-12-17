# Candidate manuscript — Same-Curve Arithmetic and BSD Source Bridges

## Status

Independent candidate dossier; not a proof of Birch–Swinnerton-Dyer. The
repository contains substantive same-curve, Kummer, Selmer, Euler-factor, and
cohomological routes, but they currently have different scopes and acceptance
boundaries.

## Abstract

This paper would consolidate exact arithmetic producers for selected elliptic
curves and their proposed BSD interfaces. It would separate finite descent and
local point-count identities from global rank, regulator, Tate–Shafarevich, and
leading-L-value assertions.

## Candidate contributions

- same-curve level-32 and E[2]/Kummer calculations;
- selected Selmer and local Euler/Frobenius transport;
- a source-indexed account of what remains before a BSD endpoint can be
  asserted.

## Current owner surfaces

Use the BSD roadmaps under `Docs/roadmaps/ClayBSD*` and the Lean owners
`Synthesis/MillenniumBSD*`, especially the same-curve and cohomological Sha
surfaces. The Agda rollup is tracked in
[`ClayPortfolioPinnedIntegration20261114.json`](../../../roadmaps/ClayPortfolioPinnedIntegration20261114.json).

## Limitations

The current dossier does not establish the general BSD conjecture, and finite
same-curve calculations do not automatically provide global rank or Sha data.

## Required before standalone submission

Select one curve and one theorem scope, preserve the actual rank/Sha hypotheses,
reconcile the Agda and Lean objects, and supply an independent literature and
same-object audit. Until then, use this dossier and the Paper 8/369 companion
sections rather than claiming a general BSD result.
