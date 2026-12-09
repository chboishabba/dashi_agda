#!/usr/bin/env python3
"""Checkpointed acceptance of existing P0 implementations, not new arithmetic.
Run from a clean source checkout: timeout 90s python3 -u scripts/check_pi_p0_existing_candidate_campaign.py --checkpoint /tmp/paper9-pareto.json
Repeat until no pending jobs. Failed jobs are retained; --retry-failed retries them.
"""
import argparse
import json
import os
from pathlib import Path
import platform
import re
import statistics
import subprocess
import tempfile
from time import monotonic
from check_pi_p0_cost_fibre_pareto import EXPECTED
from check_pi_p0_checkpointed import save

ROOT = Path(__file__).resolve().parents[1]
# Preserve the existing independent implementations, including the
# baseline, not only the most recent experimental quotient classifier.
CANDIDATES = {
    "baseline": ("fibre_cost_profile", "baseline"),
    "inplace": ("fibre_cost_profile", "inplace"),
    "released": ("endpoint_lifetime", "inplace"),
    "scoped": ("endpoint_scoped", "inplace"),
    "shifted": ("dyadic_quotient_shift", "inplace"),
    "power5": ("power5_dyadic_certificate", "inplace"),
    "width": ("width_scheduled_pqt", "inplace"),
    "output_root": ("output_aligned_root", "inplace"),
    "projective24": ("projective24_leaf", "inplace"),
    "prime_content": ("indexed_prime_content", "inplace"),
    "precision": ("precision_projective_schedule", "inplace"),
    "affine_retry": ("affine_retry_schedule", "inplace"),
    "dyadic_sector": ("dyadic_sector_schedule", "inplace"),
    "shared_radical": ("shared_radical_schedule", "inplace"),
    "lazy_lower": ("lazy_lower_schedule", "inplace"),
    "boundary": ("boundary_schedule", "inplace"),
    "stream_boundary": ("stream_boundary_schedule", "inplace"),
    "affine_boundary": ("affine_boundary_schedule", "inplace"),
    "adaptive_boundary": ("adaptive_boundary_schedule", "inplace"),
    "slack": ("slack_schedule", "inplace"),
    "tail_budget": ("tail_budget_schedule", "inplace"),
    "defect": ("defect_schedule", "inplace"),
    "quotient": ("quotient_schedule", "inplace"),
}
METRICS = ("median_ms", "gmp_peak_live_bytes", "proc_vmhwm_kib")
FLAGS = ["-std=c++17", "-O3", "-Wall", "-Wextra"]
LINK = ["-lgmpxx", "-lgmp", "-lcrypto"]

def source_path(name):
    return ROOT / "scripts" / ("check_pi_p0_" + CANDIDATES[name][0] + ".cpp")

def capture(args, timeout=10):
    return subprocess.check_output(args, cwd=ROOT, text=True, timeout=timeout).strip()

def fingerprint(paths):
    result = {}
    pending = list(paths)
    while pending:
        p = pending.pop().resolve()
        rel = str(p.relative_to(ROOT))
        if rel in result:
            continue
        expected = capture(["git", "rev-parse", "HEAD:" + rel])
        actual = capture(["git", "hash-object", rel])
        if expected != actual:
            raise ValueError("source differs from committed HEAD: " + rel)
        result[rel] = actual
        # Follow all local quoted includes, including transitive headers.
        for inc in re.findall(r'^\s*#\s*include\s*"([^"]+)"', p.read_text(), re.M):
            pending.append(p.parent / inc)
    return dict(sorted(result.items()))

def words(line):
    return dict(t.split("=", 1) for t in line.split()[1:] if "=" in t)

def parse(stdout, name, digits):
    mode = CANDIDATES[name][1]
    f = [words(l) for l in stdout.splitlines() if l.startswith("FIBRE ")]
    s = [words(l) for l in stdout.splitlines() if l.startswith("SUMMARY ")]
    if len(f) != 1 or len(s) != 1:
        raise ValueError("missing or duplicate fibre/summary")
    f, s = f[0], s[0]
    if (f.get("mode"), s.get("mode")) != (mode, mode):
        raise ValueError("wrong mode")
    if int(f["digits"]) != digits or int(s["digits"]) != digits:
        raise ValueError("wrong precision")
    if f.get("output_hash") != EXPECTED[digits] or s.get("hash") != EXPECTED[digits]:
        raise ValueError("hash mismatch")
    row = dict(median_ms=float(s["median_ms"]),
               gmp_peak_live_bytes=int(f["gmp_peak_live_bytes"]),
               proc_vmhwm_kib=int(s["proc_vmhwm_kib"]))
    if not all(0 < row[k] < float("inf") for k in METRICS):
        raise ValueError("invalid measured costs")
    if f.get("measured_GMP_total_live_heap") != "true":
        raise ValueError("missing allocator measurement marker")
    # All additional source-specific work/repair/zero counters retained.
    return dict(metrics=row, fibre=f, summary=s, stdout=stdout)

def profile(state, names, depths, reps):
    out = {}
    for d in depths:
        vals = {}
        for name in names:
            rows = [state["jobs"].get(f"{d}:{i}:{name}") for i in range(reps)]
            if all(x and x["status"] == "pass" for x in rows):
                vals[name] = {k:statistics.median(x["row"]["metrics"][k] for x in rows)
                              for k in METRICS}
        out[str(d)] = dict(medians=vals, observed_frontier=[
            a for a in vals if not any(
                b != a and all(vals[b][k] <= vals[a][k] for k in METRICS)
                and any(vals[b][k] < vals[a][k] for k in METRICS)
                for b in vals)], complete=len(vals)==len(names),
            statistical_significance_established=False)
    return out

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--checkpoint", type=Path, required=True)
    ap.add_argument("--digits", type=int, nargs="+", default=[10000,100000,500000,1000000,5000000,10000000])
    ap.add_argument("--candidates", nargs="+", choices=list(CANDIDATES), default=list(CANDIDATES))
    ap.add_argument("--reps", type=int, default=3)
    ap.add_argument("--budget", type=float, default=82)
    ap.add_argument("--retry-failed", action="store_true")
    a = ap.parse_args()
    if not (0 < a.budget <= 85 and 1 <= a.reps <= 9 and a.reps % 2):
        ap.error("invalid budget or repetitions")
    if (len(set(a.digits))!=len(a.digits) or len(set(a.candidates))!=len(a.candidates)
            or any(d not in EXPECTED for d in a.digits)):
        ap.error("duplicate selection or unsupported precision")
    start = monotonic()
    names, depths = a.candidates, a.digits
    compiler = capture(["g++","--version"])
    # Include harness dependencies as well as implementation headers.
    manifest = fingerprint([source_path(n) for n in names] + [
        Path(__file__), ROOT/"scripts/check_pi_p0_cost_fibre_pareto.py",
        ROOT/"scripts/check_pi_p0_checkpointed.py",
        ROOT/"scripts/check_pi_p0_consolidated_acceptance.py"])
    host = dict(machine=platform.machine(), system=platform.platform(),
                compiler=compiler, cpu=next((x.split(":",1)[1].strip()
                    for x in Path("/proc/cpuinfo").read_text().splitlines()
                    if x.startswith("model name")), "unknown"),
                gmp=capture(["pkg-config","--modversion","gmp"]),
                openssl=capture(["pkg-config","--modversion","openssl"]))
    header = dict(schema="paper9-existing-candidate-campaign-v1",
                  manifest=manifest, host=host, flags=FLAGS, link=LINK,
                  names=names, depths=depths, reps=a.reps,
                  expected={str(d):EXPECTED[d] for d in depths},
                  kernel_checked=False, external_comparator=False)
    state = json.loads(a.checkpoint.read_text()) if a.checkpoint.exists() else dict(header=header,jobs={})
    if state["header"] != header:
        raise ValueError("checkpoint source/environment/configuration mismatch")
    jobs = [(d,i,n) for d in depths for i in range(a.reps)
            for n in names[i%len(names):]+names[:i%len(names)]]
    def key(d,i,n): return f"{d}:{i}:{n}"
    if set(state["jobs"])-{key(*j) for j in jobs}:
        raise ValueError("unknown checkpoint job")
    # Reparse every persisted passing row before trusting it.
    for d,i,n in jobs:
        old=state["jobs"].get(key(d,i,n))
        if old and old["status"]=="pass" and parse(old["row"]["stdout"],n,d)!=old["row"]:
            raise ValueError("corrupt checkpoint row")
    def run(argv):
        left = a.budget-(monotonic()-start)
        if left<=0:
            raise subprocess.TimeoutExpired(argv,0)
        return subprocess.run(argv,cwd=ROOT,text=True,capture_output=True,timeout=left,check=True)
    pending=[j for j in jobs if key(*j) not in state["jobs"] or
             (a.retry_failed and state["jobs"][key(*j)]["status"]=="fail")]
    completed_now=0
    with tempfile.TemporaryDirectory(prefix="paper9-candidates-") as folder:
        compiled={}
        for d,i,n in pending:
            k=key(d,i,n)
            src=source_path(n)
            variant=CANDIDATES[n][0]
            t=monotonic()
            try:
                if variant not in compiled:
                    exe=str(Path(folder)/variant)
                    compile_result=run(["g++",*FLAGS,str(src),*LINK,"-o",exe])
                    compiled[variant]=(exe,compile_result.stderr)
                exe,warnings=compiled[variant]
                res=run([exe,str(d),CANDIDATES[n][1],"1"])
                state["jobs"][k]=dict(status="pass",row=parse(res.stdout,n,d),
                    compile_warnings=warnings,stderr=res.stderr,seconds=monotonic()-t)
            except subprocess.TimeoutExpired:
                print("TIMEOUT",k,"not accepted; previous receipts preserved",flush=True)
                break
            except (subprocess.CalledProcessError,ValueError,KeyError) as e:
                state["jobs"][k]=dict(status="fail",error=str(e),
                    stdout=getattr(e,"stdout",None),stderr=getattr(e,"stderr",None),
                    seconds=monotonic()-t)
            completed_now+=1
            state["profile"]=profile(state,names,depths,a.reps)
            save(a.checkpoint,state)
            elapsed=monotonic()-start
            passed=sum(x["status"]=="pass" for x in state["jobs"].values())
            failed=sum(x["status"]=="fail" for x in state["jobs"].values())
            rate=completed_now/max(elapsed,1e-9)
            print(f"{state['jobs'][k]['status'].upper()} {k} "
                  f"pass={passed} fail={failed} total={len(jobs)} "
                  f"rate={rate:.3f} jobs/s remaining_unattempted="
                  f"{len(jobs)-passed-failed} rough_eta_s="
                  f"{(len(jobs)-passed-failed)/rate:.1f}",flush=True)
    state["profile"]=profile(state,names,depths,a.reps)
    save(a.checkpoint,state)
    passed=sum(x["status"]=="pass" for x in state["jobs"].values())
    failed=sum(x["status"]=="fail" for x in state["jobs"].values())
    print("COMPLETE" if passed==len(jobs) else "CHECKPOINT",
          f"pass={passed} fail={failed} total={len(jobs)}",flush=True)

if __name__ == "__main__":
    main()
