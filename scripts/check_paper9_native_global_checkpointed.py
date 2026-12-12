#!/usr/bin/env python3
"""Local staged Paper 9 kernel replay through the repository-approved wrapper. Never turns a diagnostic into proof.
Run in the pinned Agda environment from a clean committed checkout.
Each successful stage is recorded atomically; a failed/timeout stage is retried.
The strict --safe lane is separate from the diagnostic lane.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import tempfile
from time import monotonic

ROOT = Path(__file__).resolve().parents[1]
MOON = "DASHI/Moonshine/"
PREFIX = "CM163BishopHecke41"
STAGES = tuple(MOON + PREFIX + name + ".agda" for name in (
    "UnramifiedResidualExact",
    "DyadicFourierProjectionExact",
    "UniformSeriesContinuityExact",
    "CuspContractionExact",
    "DyadicCircleBoundsExact",
    "FourierCoefficientBoundExact",
    "QuantitativeRigidityExact",
    "LocatedOrbitReductionExact",
    "ActualOrbitCoverExact",
    "GlobalMatrixRigidityExact",
    "OriginalRayClosureExact",
    "NativeFiniteAcceptanceExact",
    "PrimaryIntegerNodesAcceptanceExact",
    "OriginalGlobalAcceptanceExact",
    "RawWindowFloorAcceptanceExact",
    "AdaptiveGMPAcceptanceExact",
))
TERMINAL = STAGES[-1]
# Independent stronger matrix check, not a premise of the same-real endpoint.
STRENGTHENING = MOON + PREFIX + "AllIntegerNodesAcceptanceExact.agda"


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT, text=True).strip()


def atomic_json(path, obj):
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode="w", dir=path.parent, delete=False) as tmp:
        temp = Path(tmp.name)
        json.dump(obj, tmp, sort_keys=True, indent=2)
        tmp.write("\n")
        tmp.flush()
        os.fsync(tmp.fileno())
    os.replace(temp, path)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def code_only(source):
    # Preserve pragmas while removing nested ordinary comments and line comments.
    out, i, depth = [], 0, 0
    while i < len(source):
        if depth:
            if source.startswith("{-", i):
                depth += 1
                i += 2
            elif source.startswith("-}", i):
                depth -= 1
                i += 2
            else:
                out.append("\n" if source[i] == "\n" else " ")
                i += 1
        elif source.startswith("{-#", i):
            j = source.find("#-}", i)
            if j < 0:
                raise ValueError("unterminated pragma")
            out.append(source[i:j+3])
            i = j + 3
        elif source.startswith("{-", i):
            depth = 1
            i += 2
        elif source.startswith("--", i):
            j = source.find("\n", i)
            i = len(source) if j < 0 else j
        elif source[i] == '"':
            # Strings cannot introduce imports or authority syntax.
            i += 1
            while i < len(source) and source[i] != '"':
                i += 2 if source[i] == "\\" else 1
            i += 1
            out.append(" ")
        else:
            out.append(source[i])
            i += 1
    if depth:
        raise ValueError("unterminated comment")
    return "".join(out)


IMPORT = re.compile(r"\b(?:open\s+)?import\s+([\w.\-]+)", re.UNICODE)
RISK = re.compile(
    r"(?m)^\s*postulate\b|\{!|\bprimTrustMe\b|"
    r"\{-#\s*(?:TERMINATING|NON_TERMINATING|NO_TERMINATION_CHECK|"
    r"NO_POSITIVITY_CHECK|NO_UNIVERSE_CHECK|REWRITE)\b|"
    r"--(?:allow-unsolved-metas|allow-incomplete-matches|"
    r"no-termination-check|no-positivity-check|type-in-type|"
    r"no-universe-check|rewriting)\b"
)


def source_audit(extra_roots, strengthening=False):
    roots = [ROOT, ROOT/"vendor/bishop", ROOT/"DCHoTT-Agda",
             ROOT/"cubical", *map(Path, extra_roots)]
    seen, unresolved, risks = {}, set(), []
    pending = [ROOT/TERMINAL] + ([ROOT/STRENGTHENING] if strengthening else [])
    while pending:
        path = pending.pop().resolve()
        if str(path) in seen:
            continue
        src = code_only(path.read_text(encoding="utf-8"))
        seen[str(path)] = digest(path)
        for match in RISK.finditer(src):
            risks.append({"path": str(path), "line": src.count("\n", 0, match.start())+1,
                          "token": match.group(0).strip()})
        for module in IMPORT.findall(src):
            rel = Path(*module.split(".")).with_suffix(".agda")
            options = [root/rel for root in roots]
            found = next((p for p in options if p.is_file()), None)
            if found:
                pending.append(found)
            else:
                unresolved.add(module)
    # This is a lexical preflight, not a full elaborated dependency analysis.
    return {"sources": seen, "unresolved_imports": sorted(unresolved),
            "authority_candidates": risks,
            "scope": "reachable lexical imports in supplied roots; kernel is authoritative"}


APPROVED_WRAPPER = "scripts/run_agda29_parallel_check.sh"


def acceptance_environment(inherited, root):
    """Never let inherited diagnostic wrapper switches change the checked source or target."""
    env = dict(inherited)
    for key in ("AGDA_TARGETS_FILE", "DASHI_REPO_ROOT", "DASHI_SYNC_ONLY",
                "DASHI_SKIP_RSYNC", "DASHI_AGDA29_CLEAN",
                "DASHI_AGDA29_EPHEMERAL", "AGDA_STDLIB_UPDATE"):
        env.pop(key, None)
    env.update(DASHI_REPO_ROOT=str(root), DASHI_NO_TMUX="1",
               DASHI_SYNC_ONLY="0", DASHI_SKIP_RSYNC="0",
               DASHI_AGDA29_CLEAN="0", DASHI_AGDA29_EPHEMERAL="0",
               AGDA_STDLIB_UPDATE="0")
    return env


def checked_requested_stage(log, stage):
    """Require the approved wrapper's actual target marker, not just exit zero."""
    targets = [line[len("Checking: "):] for line in log.splitlines()
               if line.startswith("Checking: ")]
    return targets == [stage] and "Shadow tree synchronized:" not in log


def interrupt_run(signum, frame):
    raise InterruptedError(f"signal {signum}")


def main():
    started = monotonic()
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--checkpoint", type=Path, required=True)
    ap.add_argument("--budget", type=float, default=80,
                    help="per-stage timeout seconds (checkpoint after every stage)")
    ap.add_argument("--wrapper", default=APPROVED_WRAPPER,
                    help="repository-approved Agda entrypoint")
    ap.add_argument("--max-stages", type=int, default=1,
                    help="maximum newly attempted stages per invocation; defaults to one")
    ap.add_argument("--run-budget", type=float, default=85,
                    help="soft whole-invocation deadline, leaving time for checkpoint under timeout 90s")
    ap.add_argument("--include", action="append", default=[])
    ap.add_argument("--audit-only", action="store_true")
    ap.add_argument("--matrix-strengthening", action="store_true",
                    help="also run independent Newton/column/packet checks after the terminal")
    ap.add_argument("--diagnostic-unsafe", action="store_true",
                    help="ordinary typecheck only, never strict acceptance")
    args = ap.parse_args()
    if not 0 < args.budget <= 85:
        ap.error("budget must be in (0,85], use external timeout 90s")
    if args.max_stages < 1 or not 0 < args.run_budget <= 85:
        ap.error("max-stages must be positive and run-budget in (0,85]")
    if not args.diagnostic_unsafe and Path(args.wrapper) != Path(APPROVED_WRAPPER):
        ap.error("strict acceptance requires the repository-approved wrapper")
    env = acceptance_environment(os.environ, ROOT)
    signal.signal(signal.SIGTERM, interrupt_run)
    signal.signal(signal.SIGINT, interrupt_run)
    audit_roots = list(args.include)
    for key in ("AGDA_STDLIB_SRC_29", "AGDA_STDLIB_SRC"):
        if env.get(key):
            audit_roots.append(env[key])
    # The wrapper resolves its shadow before setting its own XDG default.
    # Give it exactly the cache that the source audit will inspect.
    xdg = env.get("XDG_CACHE_HOME") or str(ROOT/".cache")
    env["XDG_CACHE_HOME"] = str(Path(xdg).resolve())
    cache_root = Path(env.get("DASHI_AGDA29_CACHE_ROOT") or
        str(Path(xdg)/"dashi-agda29")).resolve()
    env["DASHI_AGDA29_CACHE_ROOT"] = str(cache_root)
    cached_stdlib = cache_root/("agda-stdlib-" + env.get("AGDA_STDLIB_REF", "experimental"))/"src"
    explicit_stdlib = env.get("AGDA_STDLIB_SRC_29") or env.get("AGDA_STDLIB_SRC")
    if not explicit_stdlib and cached_stdlib.is_dir():
        audit_roots.append(str(cached_stdlib))
    if not args.audit_only and not explicit_stdlib and not (cached_stdlib.is_dir() and (cached_stdlib.parent/".git").exists()):
        print("BLOCKED: prepare pinned local Agda stdlib before acceptance; no automatic acquisition", flush=True)
        return 2
    def include_root(value):
        root = Path(value)
        if not root.is_absolute():
            root = ROOT/root
        root = root.resolve()
        return root/"src" if (root/"src").is_dir() else root
    if explicit_stdlib:
        selected = include_root(explicit_stdlib)
        if not selected.is_dir():
            ap.error("explicit local stdlib path does not exist")
        # The wrapper rsyncs a supplied stdlib into its cache. Do not
        # allow a source inside that destination (rsync --delete hazard).
        destination = cached_stdlib.parent.resolve()
        if selected == destination or destination in selected.parents or selected in destination.parents:
            ap.error("explicit stdlib must be separate from the wrapper cache destination")
        env["AGDA_STDLIB_SRC_29"] = str(selected)
        env.pop("AGDA_STDLIB_SRC", None)
    audit_roots = [str(include_root(p)) for p in audit_roots]
    args.include = [str(include_root(p)) for p in args.include]
    audit = source_audit(audit_roots, args.matrix_strengthening)
    audit_path = args.checkpoint.with_suffix(".audit.json")
    atomic_json(audit_path, audit)
    print("SOURCE_AUDIT", len(audit["sources"]), "files;",
          len(audit["unresolved_imports"]), "unresolved imports;",
          len(audit["authority_candidates"]), "authority candidates", flush=True)
    if args.audit_only:
        print("AUDIT_ONLY: no kernel acceptance", flush=True)
        return 0
    wrapper = ROOT/args.wrapper
    if not wrapper.is_file():
        print(f"BLOCKED: approved wrapper missing: {wrapper}; no acceptance", flush=True)
        return 2
    if git("status", "--porcelain"):
        raise RuntimeError("commit all tracked and untracked source changes before acceptance")
    required_sources = [ROOT/"vendor/bishop", ROOT/"DCHoTT-Agda", ROOT/"cubical"]
    missing = [str(p) for p in required_sources if not p.is_dir()]
    if missing:
        raise RuntimeError("required Agda source/submodule roots missing: " + ", ".join(missing))
    submodules = git("submodule", "status", "vendor/bishop", "DCHoTT-Agda", "cubical")
    if any(line[:1] in "-+U" for line in submodules.splitlines()):
        raise RuntimeError("required Agda submodule checkout missing or differs from pin")
    executable = env.get("AGDA_BIN")
    if not executable:
        nix = shutil.which("nix")
        if not nix:
            print("BLOCKED: AGDA_BIN unset and Nix unavailable to resolve the pinned Agda flake; no acceptance", flush=True)
            return 2
        flake = env.get("AGDA_FLAKE", "/home/c/Documents/code/agda#debug.bin")
        out = subprocess.check_output([nix, "build", "--no-link", "--print-out-paths", flake],
                                      text=True, timeout=35).strip().splitlines()
        if not out:
            raise RuntimeError("pinned Agda flake produced no output path")
        executable = str(Path(out[-1])/"bin/agda")
    executable_path = Path(executable)
    if not executable_path.is_absolute():
        executable_path = ROOT/executable_path
    executable_path = executable_path.resolve()
    if not executable_path.is_file():
        raise RuntimeError(f"resolved Agda binary is missing: {executable_path}")
    env["AGDA_BIN"] = str(executable_path)
    version = subprocess.check_output([str(executable_path), "--version"],
                                      text=True, timeout=10).strip()
    flags = [] if args.diagnostic_unsafe else ["--safe"]
    for include in args.include:
        flags.extend(["-i", include])
    header = {"schema": 3, "driver_sha256": digest(Path(__file__).resolve()), "head": git("rev-parse", "HEAD"),
              "submodules": submodules, "agda": version,
              "executable": str(executable_path),
              "executable_sha256": digest(executable_path),
              "wrapper": str(wrapper.relative_to(ROOT)),
              "wrapper_sha256": digest(wrapper),
              "flags": flags, "source_audit": audit,
              "wrapper_environment": {key: env.get(key) for key in (
                  "DASHI_REPO_ROOT", "DASHI_AGDA29_CACHE_ROOT", "XDG_CACHE_HOME",
                  "AGDA_STDLIB_SRC_29", "AGDA_STDLIB_SRC", "AGDA_STDLIB_REF",
                  "DASHI_SYNC_ONLY", "DASHI_SKIP_RSYNC", "DASHI_NO_TMUX",
                  "AGDA_STDLIB_UPDATE")},
              "lane": "diagnostic" if args.diagnostic_unsafe else "strict-safe",
              "entrypoint": "scripts/run_agda29_parallel_check.sh"}
    stages = STAGES + ((STRENGTHENING,) if args.matrix_strengthening else ())
    header["stages"] = list(stages)
    state = json.loads(args.checkpoint.read_text()) if args.checkpoint.exists() else {
        "header": header, "passed": {}, "attempts": []}
    if state.get("header") != header:
        raise RuntimeError("checkpoint source/environment mismatch; choose a new checkpoint")
    if set(state["passed"]) - set(stages):
        raise RuntimeError("unknown checkpoint stage")
    logs = args.checkpoint.with_suffix(".logs")
    logs.mkdir(parents=True, exist_ok=True)
    attempted = 0
    for i, stage in enumerate(stages):
        if stage in state["passed"]:
            receipt = state["passed"][stage]
            log = logs/receipt["log"]
            if not log.is_file() or digest(log) != receipt["sha256"]:
                raise RuntimeError("missing or changed stage receipt")
            if receipt.get("stage") != stage or receipt.get("status") != "PASS" or receipt.get("returncode") != 0:
                raise RuntimeError("invalid successful-stage checkpoint receipt")
            if not checked_requested_stage(log.read_text(errors="replace"), stage):
                raise RuntimeError("checkpoint log does not identify exactly the requested target")
            continue
        remaining = args.run_budget - (monotonic() - started)
        if attempted >= args.max_stages or remaining <= 1:
            break
        attempted += 1
        log = logs/f"{i:02d}-{len(state['attempts']):04d}.log"
        argv = ["bash", str(wrapper), *flags, stage]
        print("RUN", *argv, flush=True)
        with log.open("wb") as out:
            proc = subprocess.Popen(argv, cwd=ROOT, env=env, stdout=out,
                                    stderr=subprocess.STDOUT, start_new_session=True)
            try:
                rc = proc.wait(timeout=min(args.budget, remaining))
                status = "PASS" if rc == 0 else "FAIL"
            except subprocess.TimeoutExpired:
                try:
                    os.killpg(proc.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
                proc.wait()
                rc, status = None, "TIMEOUT"
            except InterruptedError:
                try:
                    os.killpg(proc.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
                proc.wait()
                rc, status = None, "INTERRUPTED"
        if status == "PASS" and not checked_requested_stage(log.read_text(errors="replace"), stage):
            status = "WRONG_TARGET"
        receipt = {"stage": stage, "status": status, "returncode": rc,
                   "log": log.name, "sha256": digest(log)}
        state["attempts"].append(receipt)
        if status == "PASS":
            state["passed"][stage] = receipt
        atomic_json(args.checkpoint, state)
        print(status, stage, "log", log, flush=True)
        if status != "PASS":
            return 124 if status == "TIMEOUT" else (130 if status == "INTERRUPTED" else 1)
    complete = set(state["passed"]) == set(stages)
    # A receipt is execution evidence, never an Agda proof term.
    if complete and not args.diagnostic_unsafe:
        print("STRICT_KERNEL_REPLAY_COMPLETE: review actual source/authority and GMP attachment")
    elif complete:
        print("DIAGNOSTIC_COMPLETE: not strict acceptance")
    else:
        print("CHECKPOINT", len(state["passed"]), "/", len(stages))
    return 0 if complete else 3


if __name__ == "__main__":
    raise SystemExit(main())
