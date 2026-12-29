#!/usr/bin/env python3
"""Same-PID FRACDASH child on the existing x369 admission/observation owner.

No recovery or reset logic; no shell flag standing in for a device lease.
The library is loaded only after the lease is armed. A crash or timeout
remains a persistent refusal through the original supervisor.
"""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
from types import SimpleNamespace

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def main():
    if len(sys.argv) < 4 or sys.argv[1] not in ("parent", "child"):
        raise SystemExit("usage: gpu_fractran_lease.py parent|child LIBRARY RECEIPT [WIRES...]")
    mode = sys.argv[1]
    lib, out = (Path(x).resolve(strict=True) for x in sys.argv[2:4])
    wires = [str(Path(x).resolve(strict=True)) for x in sys.argv[4:]]
    lila = Path(os.environ["HF_LILA_ROOT"]).resolve(strict=True)
    head = subprocess.check_output(["git", "-C", str(lila), "rev-parse", "HEAD"],
                                   text=True, timeout=5).strip()
    if head != os.environ["HF_LILA_HEAD"]:
        raise ValueError("explicit LILA source head mismatch")
    subprocess.run(["git", "-C", str(lila), "diff", "--quiet", "HEAD", "--",
                    "scripts/x369_device_lease.py", "scripts/x369_gfx803_observer.py",
                    "scripts/x369_headless_admission.py"], check=True, timeout=5)
    sys.path.insert(0, str(lila))
    from scripts import x369_device_lease as lease
    if mode == "child":
        # Parent owns the supervisor guard. Do not invent an unobserved launch.
        # Validate the inherited open lock descriptor against the actual guard.
        guard = int(os.environ["HF_SUPERVISOR_FD"])
        fd_stat = os.fstat(guard)
        local = lease.local_lease()
        lock_stat = (local.root / "supervisor.lock").stat()
        if (fd_stat.st_dev, fd_stat.st_ino) != (lock_stat.st_dev, lock_stat.st_ino):
            raise ValueError("supervisor descriptor identity")
        import fcntl
        # Same inherited open file description; independent nonblocking probe
        # must see the parent's held lock. Never acquire the probe as a fallback.
        with (local.root / "supervisor.lock").open("a") as probe:
            try:
                fcntl.flock(probe, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except BlockingIOError:
                pass
            else:
                raise ValueError("supervisor lock not held")
        with lease.device_session() as owned:
            owned.arm(stage="fracdash_hip_differential", workload="fracdash",
                      binary_sha256=sha(lib), lila_head=head)
            os.environ["HF_LEASE_PCI"] = owned.device
            import ctypes
            dll = ctypes.CDLL(str(lib))
            run = dll.hf_gpu_acceptance
            run.argtypes = [ctypes.c_int, ctypes.POINTER(ctypes.c_char_p)]
            run.restype = ctypes.c_int
            values = [b"check_gpu", b"--gpu", *[os.fsencode(x) for x in wires]]
            argv = (ctypes.c_char_p * (len(values) + 1))(*values, None)
            if run(len(values), argv) != 0:
                raise RuntimeError("FRACDASH device differential refused")
            owned.stage("checked_hip_close")
        return
    from scripts.x369_gfx803_observer import passive_observation
    obs = SimpleNamespace(output=out,
        gfx803_observer_root=Path(os.environ["HF_GFX803_ROOT"]).resolve(strict=True),
        gfx803_observer_head=os.environ["HF_GFX803_HEAD"], gfx803_observer_seconds=300)
    identity = dict(lila_head=head, library_sha256=sha(lib),
        wires=[dict(path=x, sha256=sha(Path(x))) for x in wires],
        lease_sha256=sha(lila / "scripts/x369_device_lease.py"),
        observer_sha256=sha(lila / "scripts/x369_gfx803_observer.py"),
        gfx803_head=obs.gfx803_observer_head)
    identity_path = out / "gpu-supervisor-input.json"
    with identity_path.open("x") as f:
        json.dump(identity, f, sort_keys=True); f.write("\n")
    with passive_observation(obs, sha(identity_path)):
        lease.GATE_OBSERVER = obs._gfx803_observer
        try:
            with lease.begin_supervision() as token:
                # The existing spawn API inherits this exact guard fd.
                os.environ["HF_SUPERVISOR_FD"] = str(token.guard.fileno())
                cmd = [sys.executable, str(Path(__file__).resolve()), "child", str(lib), str(out), *wires]
                p = token.spawn(cmd, cwd=lila)
                try:
                    rc = p.wait(timeout=90)
                    if rc:
                        raise subprocess.CalledProcessError(rc, cmd)
                finally:
                    primary = sys.exc_info()[1]
                    _, errors = lease.cleanup_supervised(p, token, primary=primary)
                    lease.require_cleanup(errors, primary)
                    os.environ.pop("HF_SUPERVISOR_FD", None)
            local = lease.local_lease()
            with local.lock():
                state = local.read()
                if state.get("pid") != p.pid or state.get("status") != "complete":
                    raise ValueError("supervised exit not admitted")
                lease.write_atomic(out / "gpu-lease-state.json", state)
        finally:
            lease.GATE_OBSERVER = None
    print("Existing gfx803 lease and passive observation accepted; no physical retirement claim")

if __name__ == "__main__":
    main()
