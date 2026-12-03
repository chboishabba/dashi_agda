# Paper 9 — original native analytic terminal and exact-target acceptance

## 3 December — source-complete intended original analytic terminal (acceptance pending)

The canonical source is [OriginalGlobalAcceptanceExact](https://github.com/chboishabba/dashi_agda/blob/ae58a5e8a9ca3dd85e77b9a35f90105e751a700c/DASHI/Moonshine/CM163BishopHecke41OriginalGlobalAcceptanceExact.agda) (blob 37deba0e), which exports `period : Period.NativePeriod`, `sameReal : R._≃_ Chud.chudnovskyReal Machin.bishopMachinPi`, and the unparameterized universal `allRaw` / `allExpanded`. These are theorem bodies, not Boolean flags. The earlier four-CM-relation cut is a sufficient diagnostic interface, not a list of additional free premises in this concrete endpoint.

The original elementary series cutset is constructed. Original finite unit/diagonal/slice checks are `from-yes` of actual integer decisions; original 43-node and symmetry decisions are forced separately in PrimaryIntegerNodesAcceptanceExact. GlobalMatrixRigidityExact consumes the actual orbit cover, all-degree stride descent, quantitative Fourier contraction and polynomial unisolvence. OriginalRayClosureExact.Original constructs both Euler readbacks, signed local-ray transport and the period, rather than accepting arbitrary derivative values. Therefore no separate Ramanujan, root, signed-jet, hypergeometric or same-real mathematical hypothesis remains in the intended terminal signature. That does **not** establish that the source elaborates, that all finite decisions reduce to yes, or that the entire import cone is trusted. Only an actual strict kernel run establishes those facts. Any encountered failure must be repaired on its original owner; retain negative controls and never replace a decision with a receipt.

Acceptance correction: the previous checkpoint driver inherited wrapper environment switches that could synchronize without checking (`DASHI_SYNC_ONLY`), substitute another target list (`AGDA_TARGETS_FILE`), select another source tree (`DASHI_REPO_ROOT`), or reuse stale dependencies (`DASHI_SKIP_RSYNC`). A zero exit was insufficient in those cases. The existing driver now clears these switches, forces full source sync and no detached tmux, checks the requested target marker, defaults to one newly attempted stage per invocation, bounds its whole invocation soft deadline, and checkpoints interruptions during child waits. The optional strengthening target is included in its lexical audit; checkpoint schema 3 binds the driver hash and effective wrapper environment. Old schema-2 receipts must not be reused for this revised lane. The guard regression is source-written; native proof acceptance remains unexecuted. Run from clean committed checkout with the pinned local Agda and stdlib and an external checkpoint directory:

```sh
timeout 90s python scripts/check_paper9_native_global_checkpointed.py --checkpoint /tmp/paper9-original-v3.json --max-stages 1
```

Repeat on CHECKPOINT (exit 3); FAIL/TIMEOUT/WRONG_TARGET/INTERRUPTED are not PASS. Diagnostic unsafe replay is separate. Actual GMP/backend/device and full production acceptance remain independent.

Classical Hecke/Eisenstein, modular reduction, Fourier theory, Machin and Chudnovsky retain original attribution; DASHI owns source-preserving constructive integration. No new proof claim, no CI.
