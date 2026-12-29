# ResidentLoopTransition / x369 weld — 2026-12-29

## Scope

This weld connects the existing DASHI world-model owners to the LoopedWSP pattern:

```text
observation
  → authored x369/local transition
  → retained mod-3 residue
  → exact mismatch/residual update
  → candidate elimination
  → explicit promotion gate
  → resident rule mutation
  → scratchpad wipe
  → replay receipt
```

It does not identify or collapse any of the four world layers:

1. OntoClean modal worlds remain semantic evaluation contexts.
2. DASHI world-model trajectories remain action-conditioned state/rollout objects.
3. SLR/SensibLaw CandidateWorldModel remains source-indexed evidence/provenance.
4. GWB remains the George W. Bush candidate-world tranche.

## Formal owners

- `DASHI/WorldModel/ResidentLoopTransitionExact.agda`
  - generic resident transition;
  - fresh observation from persistent state;
  - explicit cleanup;
  - no-silent-promotion law;
  - residual-preserving rollout law;
  - integration record referencing the existing action-conditioned, predicate-normal, and WorldConstraintFibre owners.

- `DASHI/WorldModel/ResidentLoopMod3MazeExact.agda`
  - bounded three-cell `S — M — G` fixture;
  - phase residue `d mod 3`;
  - directional pointer and path flag;
  - neighbour copies only through `MazeScratch`;
  - explicit scratch cleanup;
  - two-tick shortest-path witness;
  - constant authored rule-size witness across the bounded radii.

The bounded fixture does not claim an unbounded maze theorem. The general-radius benchmark remains a runtime/verification obligation.

## Browser owner

`Docs/visualizations/ResidentLoopWSPExplorer.html` provides:

- a deterministic CPU fallback;
- an optional two-pass WebGPU path:
  1. copy east-neighbour observations to scratch;
  2. update persistent cells from scratch and zero the scratch buffer;
- visible persistent state and cleaned scratch state;
- x369 nine-trit diagnostic carrier;
- exact mismatch and residual-credit display;
- visible `residualBias / retain` synthesis policy;
- candidate elimination;
- explicit promotion checkbox;
- separate candidate and resident-rule displays;
- resident rule mutation only when the gate is enabled and residual disagreement is empty;
- deterministic `dashi.resident-loop-replay.v1` JSON export.

The exported receipt records:

```json
{
  "iterationCount": "...",
  "initialPersistentState": "...",
  "finalPersistentState": "...",
  "finalResidualState": "...",
  "eliminatedCandidates": "...",
  "promotedRuleId": "string or null",
  "residentRuleId": "current resident rule",
  "authority": "proposalOnly or promotedByGate"
}
```

## Honesty boundary

The LoopedWSP result supports authored local transition laws plus repeated deterministic execution on its reported algorithmic benchmarks. This weld does not prove that all neural world models must use B/H/F, that Wikidata OntoClean rows are physical world states, or that a candidate trajectory is reality.

Agda execution is intentionally deferred in this cut. The files contain no `postulate`, `sorry`, or hole placeholder; the required kernel command remains the next verification gate.
