#!/usr/bin/env python3
"""Standalone durable supervisor controls; no producer or proof claim."""
import fcntl
import json
from pathlib import Path
import sys
import tempfile
import time
from paper9_host_acceptance import Step, execute, execute_locked, run_step, plan


def main():
    with tempfile.TemporaryDirectory(prefix="p9-host-supervisor-") as tmp:
        out = Path(tmp)
        work = out / "work"
        gate = out / "allow"
        def py(name, code, *args, outputs=()):
            return Step(name, (sys.executable, "-c", code, *map(str, args)), outputs)
        steps = [py("write", "from pathlib import Path; import sys; Path(sys.argv[1]).write_text('exact')", work / "data", outputs=("data",)),
                 py("gate", "from pathlib import Path; import sys; assert Path(sys.argv[1]).exists()", gate),
                 py("last", "print('accepted')")]
        ident = {"test_identity": 1}
        def receipt():
            return json.loads((out / "receipt.json").read_text())
        assert execute(out, work, out, steps, ident, 3) == 1
        a = receipt()
        assert a["status"] == "INCOMPLETE_OR_FAILED" and len(a["steps"]) == 2
        assert a["steps"][0]["status"] == "PASS_STEP" and a["steps"][1]["status"] == "FAIL"
        first = a["steps"][0]
        gate.touch()
        assert execute(out, work, out, steps, ident, 3, True) == 0
        a = receipt()
        assert a["steps"][0] == first and len(a["history"]) == 1
        assert a["status"] == "PASS_SELECTED_CPU_STEPS"
        assert execute(out, work, out, steps, ident, 3, True) == 0 and receipt() == a
        # Changed output must invalidate the whole dependent suffix.
        (work / "data").write_text("corrupted")
        assert execute(out, work, out, steps, ident, 3, True) == 0
        a = receipt()
        assert a["steps"][0] != first and len(a["history"]) == 4
        assert (work / "data").read_text() == "exact"
        # Changed log only invalidates that step and its successors.
        (out / a["steps"][1]["log"]).write_text("forged")
        assert execute(out, work, out, steps, ident, 3, True) == 0
        b = receipt()
        assert b["steps"][0] == a["steps"][0] and len(b["history"]) == 6
        try:
            execute(out, work, out, steps, {"test_identity": 2}, 3, True)
        except ValueError:
            pass
        else:
            raise AssertionError("changed identity resumed")
        # Source mismatch at the final boundary cannot publish terminal PASS.
        assert execute_locked(out, work, out, steps, ident, 3, True, lambda: {}) == 1
        assert receipt()["status"] == "SOURCE_CHANGED"
        assert execute(out, work, out, steps, ident, 3, True) == 0
        assert len(receipt()["history"]) == 9
        with (out / "lock").open("a") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
            try:
                execute(out, work, out, steps, ident, 3, True)
            except BlockingIOError:
                pass
            else:
                raise AssertionError("concurrent campaign admitted")
        # A timed out child and its descendant share the bounded group.
        marker = out / "orphan"
        child = "import time,sys; from pathlib import Path; time.sleep(2); Path(sys.argv[1]).touch()"
        slow = py("timeout", "import subprocess,sys,time; subprocess.Popen([sys.executable,'-c',sys.argv[1],sys.argv[2]]); time.sleep(20)", child, marker)
        t = time.monotonic()
        assert run_step(slow, out, out / "timeout.log", 1) == ("TIMEOUT", None)
        assert time.monotonic() - t < 3
        time.sleep(1.5)
        assert not marker.exists()
        actual = plan(Path("/source"), Path("/work"), Path("/compiler"))
        names = [s.name for s in actual]
        assert len(names) == len(set(names)) == 31
        assert len([o for s in actual for o in s.outputs]) == len({o for s in actual for o in s.outputs})
        print("P9_HOST_SUPERVISOR_PASS fail_resume=1 artifact_reopen=1 log_reopen=1 identity_refusal=1 source_change=1 lock_refusal=1 group_timeout=1 plan_steps=31", flush=True)


if __name__ == "__main__":
    main()
