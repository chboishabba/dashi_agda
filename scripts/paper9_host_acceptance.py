#!/usr/bin/env python3
"""Bounded durable CPU acceptance of the original Paper 9 receipt referee.
No Vulkan, shader compiler, proof kernel, CI, or physical acceptance.
"""
import argparse
import fcntl
import hashlib
import json
import os
from pathlib import Path
import shutil
import signal
import stat
import subprocess
import sys
import tempfile
import time
from dataclasses import dataclass

ROOT = Path(__file__).resolve().parents[1]
DEPTHS = (0, 16, 32, 128, 512, 1024, 3000)

@dataclass(frozen=True)
class Step:
    name: str
    argv: tuple
    outputs: tuple = ()
    env: tuple = ()


def digest(path):
    if not stat.S_ISREG(path.lstat().st_mode):
        raise ValueError(f"not a regular file: {path}")
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def sync_dir(path):
    fd = os.open(path, os.O_RDONLY | os.O_DIRECTORY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)


def save(out, receipt):
    with (out / "receipt.tmp").open("w") as f:
        json.dump(receipt, f, indent=2, sort_keys=True, allow_nan=False)
        f.write("\n")
        f.flush()
        os.fsync(f.fileno())
    os.replace(out / "receipt.tmp", out / "receipt.json")
    sync_dir(out)


def source_manifest(root):
    # Conservative source scope rather than incomplete inferred dependencies.
    # No git checkout required; dirty source bytes are included.
    paths = [p for p in (root / "scripts").rglob("*")
             if p.is_file() and p.suffix in {".py", ".cpp", ".c", ".h", ".hpp", ".sh", ".inc"}]
    paths.append(root / "Docs/support/reference/Paper9NativeBatch16.receipt")
    return {str(p.relative_to(root)): digest(p) for p in sorted(paths)}


def identity(root, compiler, timeout, steps):
    return dict(schema="paper9-host-cpu-v1", root=str(root),
                source=source_manifest(root), compiler=str(compiler),
                compiler_sha=digest(compiler), python=str(Path(sys.executable).resolve()),
                python_sha=digest(Path(sys.executable).resolve()),
                platform=list(os.uname()), timeout=timeout,
                tool_env={k: os.environ.get(k) for k in ("PATH", "LD_LIBRARY_PATH",
                    "LD_PRELOAD", "CPATH", "CPLUS_INCLUDE_PATH", "LIBRARY_PATH",
                    "COMPILER_PATH", "GCC_EXEC_PREFIX", "LANG", "LC_ALL")},
                plan=[dict(name=s.name, argv=list(s.argv), outputs=list(s.outputs),
                           env=dict(s.env)) for s in steps])


def clean_env():
    # Tests select their own arms; inherited optimization/audit knobs cannot
    # silently change the acceptance scope. Child groups remain supervised.
    env = {k: v for k, v in os.environ.items()
           if not k.startswith(("PAPER9_", "PYTHON"))}
    env.update(PAPER9_RECEIPT_FORMAT="expanded", PAPER9_CAMPAIGN_GROUP="1",
               PYTHONNOUSERSITE="1", PYTHONUNBUFFERED="1")
    return env


def run_step(step, cwd, log, timeout):
    env = dict(clean_env(), **dict(step.env))
    with log.open("xb") as f:
        child = subprocess.Popen(step.argv, cwd=cwd, env=env, stdout=f,
                                 stderr=subprocess.STDOUT, start_new_session=True)
        try:
            code = child.wait(timeout=timeout)
            return "PASS_STEP" if code == 0 else "FAIL", code
        except subprocess.TimeoutExpired:
            return "TIMEOUT", None
        finally:
            # Also remove any orphaned descendants after the leader exits.
            try:
                os.killpg(child.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            child.wait()
            f.flush()
            os.fsync(f.fileno())


def artifact_hashes(work, outputs, sync=False):
    result = {}
    for name in outputs:
        path = work / name
        result[name] = digest(path)
        if sync:
            with path.open("rb") as f:
                os.fsync(f.fileno())
            sync_dir(path.parent)
    return result


def valid(row, step, work, out):
    try:
        return (row["name"] == step.name and row["status"] == "PASS_STEP"
                and row["returncode"] == 0 and row["log_sha"] == digest(out / row["log"])
                and row["artifacts"] == artifact_hashes(work, step.outputs))
    except (OSError, ValueError, KeyError, TypeError):
        return False


def execute(out, work, cwd, steps, ident, timeout, resume=False):
    with (out / "lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        return execute_locked(out, work, cwd, steps, ident, timeout, resume)


def execute_locked(out, work, cwd, steps, ident, timeout, resume, recheck=None):
    if resume:
        receipt = json.loads((out / "receipt.json").read_text())
        if receipt["identity"] != ident:
            raise ValueError("source/tool/plan identity changed; use a new campaign")
    else:
        receipt = dict(identity=ident, physical_execution=False, kernel_checked=False,
                       ci=False, steps=[], history=[])
    work.mkdir(exist_ok=True)
    good = 0
    for row, step in zip(receipt["steps"], steps):
        if receipt.get("status") == "SOURCE_CHANGED" or not valid(row, step, work, out):
            break
        good += 1
    receipt["history"].extend(receipt["steps"][good:])
    receipt["steps"] = receipt["steps"][:good]
    receipt["status"] = "RUNNING"
    save(out, receipt)
    print(f"P9_HOST_RESUME completed={good} total={len(steps)}", flush=True)
    started = time.monotonic()
    for i, step in enumerate(steps[good:], good):
        # Never use stale products of an interrupted or invalidated step.
        for name in step.outputs:
            path = work / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.unlink(missing_ok=True)
        log = f"{len(receipt['history']) + len(receipt['steps']):04d}-{step.name}.log"
        row = dict(name=step.name, status="RUNNING", log=log)
        receipt["steps"].append(row)
        save(out, receipt)
        t = time.monotonic()
        try:
            row["status"], row["returncode"] = run_step(step, cwd, out / log, timeout)
            row["log_sha"] = digest(out / log)
            if row["status"] == "PASS_STEP":
                row["artifacts"] = artifact_hashes(work, step.outputs, sync=True)
        except (OSError, ValueError, subprocess.SubprocessError) as e:
            row.update(status="FAIL", error=str(e))
        row["seconds"] = time.monotonic() - t
        if row["status"] != "PASS_STEP":
            receipt["status"] = "INCOMPLETE_OR_FAILED"
        save(out, receipt)
        count = i + 1 - good
        elapsed = max(time.monotonic() - started, 1e-9)
        print(json.dumps(dict(**row, completed=i + 1, total=len(steps),
                              rate_per_min=60 * count / elapsed,
                              eta_s=elapsed * (len(steps) - i - 1) / count)), flush=True)
        if row["status"] != "PASS_STEP":
            return 1
    # Revalidate every retained product/log, including a reused prefix.
    if len(receipt["steps"]) != len(steps) or not all(
            valid(row, step, work, out) for row, step in zip(receipt["steps"], steps)):
        receipt["status"] = "INCOMPLETE_OR_FAILED"
        save(out, receipt)
        return 1
    # Check identity before any terminal PASS is written.
    if recheck is not None and recheck() != ident:
        receipt["status"] = "SOURCE_CHANGED"
        save(out, receipt)
        return 1
    receipt["status"] = "PASS_SELECTED_CPU_STEPS"
    save(out, receipt)
    return 0


def plan(root, work, cxx):
    py = sys.executable
    scripts = root / "scripts"
    steps = []
    def add(name, argv, outputs=(), env=()):
        steps.append(Step(name, tuple(map(str, argv)), tuple(outputs), tuple(env)))
    def build(name, src, flags, libraries, output):
        add(name, [cxx, *flags, scripts / src, *libraries, "-o", work / output], [output])
    def script(name, src, *args, env=()):
        add(name, [py, scripts / src, *args], env=env)
    def fixtures(prefix=""):
        return tuple(f"{prefix}{d}.{ext}" for d in DEPTHS for ext in ("receipt", "trace"))
    gmp = ("-lgmpxx", "-lgmp")
    crypto = (*gmp, "-lcrypto")
    strict = ("-O3", "-std=c++17", "-Wall", "-Wextra", "-Werror")
    build("build-fixture", "pi_gpu/check_pi_gpu_receipt_format.cpp", ("-O2", "-std=c++17"), crypto, "test")
    add("expanded-writer", [work / "test", work], fixtures())
    script("expanded-reference", "check_paper9_receipt_fixtures.py", work, "expanded")
    script("python-publication", "pi_gpu/check_pi_gpu_replay_admission.py", work)
    build("build-replay", "paper9_native_replay.cpp", strict, crypto, "replay")
    script("native-replay", "check_paper9_native_replay.py", work / "replay", "--reference", "--fixtures", work, "--reps", 3)
    script("native-publication", "pi_gpu/check_pi_gpu_replay_admission.py", work, work / "replay")
    for name, src in (("retained-replay", "check_paper9_native_replay_session.py"),
                      ("session-publication", "check_paper9_replay_session_publication.py"),
                      ("shared-publication", "check_paper9_shared_replay_publisher.py")):
        script(name, src, work / "replay")
    build("build-residual", "check_paper9_native_replay_residual.cpp", strict, gmp, "residual")
    add("residual", [work / "residual"])
    script("endpoint-modes", "check_paper9_replay_endpoint_modes.py", work / "replay")
    script("factorized-reference", "check_paper9_factorized_receipt.py", work / "replay", "--reference", "--fixtures", work, "--reps", 3)
    add("factorized-writer", [work / "test", work / "factorized"], fixtures("factorized/"), (("PAPER9_RECEIPT_FORMAT", "factorized"),))
    script("factorized-expansion", "check_paper9_receipt_fixtures.py", work, "factorized", "--native-replay", work / "replay")
    script("factorized-publication", "check_paper9_factorized_publication.py", work / "replay")
    build("build-cut", "check_paper9_native_replay_cut.cpp", strict, gmp, "cut")
    add("cut", [work / "cut"])
    script("cut-replay", "check_paper9_native_replay_cut.py", work / "replay")
    build("build-endpoint", "check_pi_p0_factorized_endpoint.cpp", strict, gmp, "endpoint")
    add("endpoint", [work / "endpoint"])
    flags = ("-O2", "-std=c++17", "-pthread")
    build("build-producer", "paper9_gmp_native_certificate.cpp", flags, crypto, "producer")
    script("producer", "check_paper9_factorized_producer.py", work / "producer", work / "replay")
    script("cpu-bundles", "check_paper9_cpu_bundle_integration.py", work / "producer", work / "replay")
    for fmt in ("expanded", "factorized"):
        script("publication-failures-" + fmt, "check_paper9_proof_bundle_failures.py", work / "producer", env=(("PAPER9_RECEIPT_FORMAT", fmt),))
    build("build-stress", "paper9_gmp_native_certificate.cpp", (*flags, "-DPAPER9_TEST_GUARD_BITS=-8", "-DPAPER9_TEST_MAX_ATTEMPTS=32"), crypto, "stress-producer")
    script("stress-producer", "check_paper9_factorized_producer.py", work / "stress-producer", work / "replay", "--digits", 16, 128, 1024, "--require-repair")
    build("build-retry", "check_pi_p0_factorized_retry.cpp", strict, gmp, "endpoint-retry")
    add("endpoint-retry", [work / "endpoint-retry"])
    return steps


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--output", type=Path)
    p.add_argument("--resume", action="store_true")
    p.add_argument("--timeout", type=int, default=90)
    a = p.parse_args()
    if not 1 <= a.timeout <= 90 or (a.resume and a.output is None):
        p.error("timeout 1..90; resume requires output")
    tool = shutil.which(os.environ.get("CXX", "g++"))
    if not tool:
        p.error("C++ compiler missing")
    compiler = Path(tool).resolve()
    out = a.output.resolve() if a.output else Path(tempfile.mkdtemp(prefix="paper9-host-"))
    if out.is_relative_to(ROOT):
        p.error("campaign output must be outside source tree")
    if a.output and not a.resume:
        out.mkdir(parents=True, exist_ok=False)
    print(f"P9_HOST_OUTPUT {out}", flush=True)
    work = out / "work"
    steps = plan(ROOT, work, compiler)
    ident = identity(ROOT, compiler, a.timeout, steps)
    # Keep the lock through the final identity check and terminal save.
    with (out / "lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        return execute_locked(out, work, ROOT / "scripts/pi_gpu", steps, ident, a.timeout, a.resume,
                              lambda: identity(ROOT, compiler, a.timeout, steps))


if __name__ == "__main__":
    def interrupted(signum, frame):
        raise KeyboardInterrupt
    signal.signal(signal.SIGTERM, interrupted)
    raise SystemExit(main())
