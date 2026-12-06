#!/usr/bin/env python3
"""Ordered verified-output comparison; native producer unchanged.
Run bounded local invocations; resume with identical committed sources.
"""
import argparse, json, os, platform, signal, statistics, subprocess, tempfile
from pathlib import Path
from time import monotonic
from check_pi_p0_existing_candidate_campaign import fingerprint, capture, FLAGS, LINK, ROOT
from check_pi_p0_checkpointed import save
from check_pi_p0_cost_fibre_pareto import EXPECTED
from paper9_gmp_proof_bundle import verify

ARMS=("fresh_peeled","fresh_forest","dag_session","uncached_session","forest_session")
MODES=dict(fresh_peeled="valuation4_dag_peeled",fresh_forest="stable_forest_peeled",
           dag_session="valuation4_dag_peeled",uncached_session="uncached_forest_peeled",
           forest_session="stable_forest_peeled")
SCHEDULES={"small":[10000,100000,100000,10000,100000],
           "large":[100000,500000,500000,100000,1000000]}
METRICS=("produce_seconds","replay_seconds","publication_seconds","total_seconds","producer_peak_rss_kib","trace_bytes","receipt_bytes")
def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--checkpoint",required=True,type=Path)
    p.add_argument("--bundles",required=True,type=Path)
    p.add_argument("--schedule",choices=SCHEDULES,default="small")
    p.add_argument("--reps",type=int,default=3)
    p.add_argument("--budget",type=float,default=82)
    p.add_argument("--retained-bytes",type=int,nargs="+",default=[0,64*1024*1024])
    p.add_argument("--retry-failed",action="store_true")
    p.add_argument("--replay-engine",choices=("python","native"),default="python")
    p.add_argument("--native-replay-cache-bytes",type=int,help="explicit shared verifier allowance for session arms (0=cold process)")
    a=p.parse_args()
    if a.native_replay_cache_bytes is not None and (a.replay_engine!="native" or not 0<=a.native_replay_cache_bytes<=1<<30): p.error("native replay cache requires native engine")
    if a.reps not in (1,3,5) or not 0<a.budget<=85 or min(a.retained_bytes)<0 or len(set(a.retained_bytes))!=len(a.retained_bytes):
        p.error("invalid campaign parameters")
    start=monotonic();scripts=ROOT/"scripts";depths=SCHEDULES[a.schedule]
    # Fresh comparators always use the adapter's default cap; zero-cap
    # sessions are a correctness/retention control, not equal-cap timing.
    jobs=[(cap,i,arm) for cap in a.retained_bytes for i in range(a.reps)
          for arm in ARMS[i%len(ARMS):]+ARMS[:i%len(ARMS)]]
    key=lambda j:":".join(map(str,j))
    deps=["paper9_gmp_native_certificate.cpp","paper9_native_receipt_format.hpp","pi_p0_factorized_endpoint.hpp","paper9_native_replay.cpp","paper9_native_replay_cache.hpp","paper9_native_replay_residual.hpp","paper9_native_replay_cut.hpp","paper9_gmp_proof_bundle.py",
          "paper9_native_receipt_to_agda.py","check_paper9_gmp_certificate_receipt.py",
          "paper9_gmp_trace_to_lean.py","check_pi_p0_existing_candidate_campaign.py",
          "check_pi_p0_checkpointed.py","check_pi_p0_cost_fibre_pareto.py",
          "check_pi_p0_consolidated_acceptance.py",Path(__file__).name]
    flags=[*FLAGS,"-pthread"]
    header=dict(schema="paper9-verified-session-campaign-v1",source=fingerprint([scripts/n for n in deps]),
        host=dict(system=platform.platform(),machine=platform.machine(),compiler=capture(["g++","--version"]),
                  cpu=next((l.split(":",1)[1].strip() for l in Path("/proc/cpuinfo").read_text().splitlines() if l.startswith("model name")),"unknown"),
                  gmp=capture(["pkg-config","--modversion","gmp"]),openssl=capture(["pkg-config","--modversion","openssl"])),
        depths=depths,reps=a.reps,caps=a.retained_bytes,arms=list(ARMS),flags=flags,link=LINK,bundles=str(a.bundles.resolve()),replay_engine=a.replay_engine,replay_cache_bytes=a.native_replay_cache_bytes,coarsening_audit=os.environ.get("PAPER9_REPLAY_AUDIT_COARSENING","0"),cut_audit=os.environ.get("PAPER9_REPLAY_AUDIT_CUTS","0"),endpoint_mode=os.environ.get("PAPER9_REPLAY_ENDPOINT_MODE","direct"),receipt_format=os.environ.get("PAPER9_RECEIPT_FORMAT","expanded"),producer_endpoint_mode=os.environ.get("PAPER9_PRODUCER_ENDPOINT_MODE","auto"),replay_profile=os.environ.get("PAPER9_REPLAY_PROFILE","0"),kernel_checked=False)
    state=json.loads(a.checkpoint.read_text()) if a.checkpoint.exists() else dict(header=header,jobs={})
    if state["header"]!=header or set(state["jobs"])-{key(j) for j in jobs}: raise ValueError("checkpoint mismatch")
    def run(args):
        left=a.budget-(monotonic()-start)
        if left<=0: raise subprocess.TimeoutExpired(args,0)
        proc=subprocess.Popen(args,cwd=ROOT,env=dict(os.environ,PAPER9_CAMPAIGN_GROUP="1"),start_new_session=True,
                              stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True)
        try:
            out,err=proc.communicate(timeout=left)
            if proc.returncode: raise subprocess.CalledProcessError(proc.returncode,args,out,err)
            return out
        finally:
            try: os.killpg(proc.pid,signal.SIGKILL)
            except ProcessLookupError: pass
            proc.wait()
    def validate(j,r):
        cap,i,arm=j
        if len(r["occurrences"])!=len(depths): raise ValueError("missing occurrence")
        if any(not 0<=r[k]<float("inf") for k in METRICS): raise ValueError("invalid metrics")
        for k,(d,o) in enumerate(zip(depths,r["occurrences"])):
            m=o["manifest"]
            if o.get("replay_engine","python")!=a.replay_engine: raise ValueError("replay engine mismatch")
            if o["index"]!=k or o["digits"]!=d or m["mode"]!=MODES[arm] or m["output_sha"]!=EXPECTED[d] or m["depths"]!=[0,16,d]:
                raise ValueError("literal output identity")
            if verify(a.bundles/o["bundle"],replay=False)!=m: raise ValueError("bundle mismatch")
            # Cross-arm exact proof bytes, not only output digest.
            for jj in jobs:
                prev=state["jobs"].get(key(jj))
                if prev and prev["status"]=="pass":
                    if prev["row"]["occurrences"][k]["manifest"]["files"]!=m["files"]:
                        raise ValueError("matched session proof bytes")
        if arm.endswith("session"):
            if r["retained_bytes"]!=cap: raise ValueError("retention cap mismatch")
            replay=r["session"].get("replay_session")
            if a.native_replay_cache_bytes is not None:
                if replay is None or replay["cache_bytes"]!=a.native_replay_cache_bytes: raise ValueError("replay cache allowance mismatch")
            elif replay is not None: raise ValueError("unexpected replay session")
    for j in jobs:
        row=state["jobs"].get(key(j))
        if row and row["status"]=="pass":validate(j,row["row"])
    completed=0
    with tempfile.TemporaryDirectory(prefix="paper9-session-campaign-") as td:
        exe=Path(td)/"native"; verifier=Path(td)/"replay"
        for j in jobs:
            cap,i,arm=j;k=key(j);old=state["jobs"].get(k)
            if old and (old["status"]=="pass" or not a.retry_failed):continue
            try:
                if not exe.exists():run(["g++",*flags,str(scripts/deps[0]),*LINK,"-o",str(exe)])
                if a.replay_engine=="native" and not verifier.exists():
                    run(["g++","-O3","-std=c++17","-Wall","-Wextra","-Werror",str(scripts/"paper9_native_replay.cpp"),"-lgmpxx","-lgmp","-lcrypto","-o",str(verifier)])
                replay_args=["--native-replay",str(verifier)] if a.replay_engine=="native" else []
                base=["python3",str(scripts/"paper9_gmp_proof_bundle.py"),"--binary",str(exe),"--root",str(a.bundles.resolve()),"--mode",MODES[arm]]
                def invoke(extra):
                    return json.loads(run([*base,"--timeout",str(max(.01,a.budget-(monotonic()-start))),*replay_args,*extra]))
                begin=monotonic()
                if arm.startswith("fresh"):
                    occurrences=[]
                    for idx,d in enumerate(depths):
                        o=invoke(["--depths","0","16",str(d)])
                        occurrences.append(dict(index=idx,digits=d,**o))
                    producer=sum(o["produce_seconds"] for o in occurrences)
                    rss=max(o["producer_peak_rss_kib"] for o in occurrences)
                    retained=None
                    raw=None
                else:
                    cache_args=["--native-replay-cache-bytes",str(a.native_replay_cache_bytes)] if a.native_replay_cache_bytes is not None else []
                    raw=invoke(["--session-budget",str(cap),"--depths",*map(str,depths),*cache_args])
                    occurrences=raw["occurrences"];producer=raw["produce_seconds"]
                    rss=raw["producer_peak_rss_kib"];retained=raw["budget"]
                row=dict(occurrences=occurrences,produce_seconds=producer,producer_peak_rss_kib=rss,
                    replay_seconds=sum(o["replay_seconds"] for o in occurrences),
                    publication_seconds=sum(o["publication_seconds"] for o in occurrences),
                    trace_bytes=sum(o["trace_bytes"] for o in occurrences),receipt_bytes=sum(o["receipt_bytes"] for o in occurrences),
                    total_seconds=monotonic()-begin,retained_bytes=retained,session=raw)
                validate(j,row);state["jobs"][k]=dict(status="pass",row=row)
            except subprocess.TimeoutExpired:
                print("TIMEOUT",k,"earlier receipts preserved",flush=True);break
            except (ValueError,KeyError,OSError,subprocess.CalledProcessError) as exc:
                state["jobs"][k]=dict(status="fail",error=str(exc),stderr=getattr(exc,"stderr",None))
            save(a.checkpoint,state);completed+=1
            rate=completed/max(monotonic()-start,.001)
            print(state["jobs"][k]["status"].upper(),k,f"done={len(state['jobs'])}/{len(jobs)} rate={rate:.3f} jobs/s eta={(len(jobs)-len(state['jobs']))/rate:.1f}s",flush=True)
    state["medians"]={}
    for cap in a.retained_bytes:
        vals={}
        for arm in ARMS:
            rows=[state["jobs"].get(key((cap,i,arm))) for i in range(a.reps)]
            if all(r and r["status"]=="pass" for r in rows):
                vals[arm]={k:statistics.median(r["row"][k] for r in rows) for k in METRICS}
        state["medians"][str(cap)]=vals
    save(a.checkpoint,state)
    count=sum(r["status"]=="pass" for r in state["jobs"].values())
    print("COMPLETE" if count==len(jobs) else "CHECKPOINT",f"pass={count}/{len(jobs)}",flush=True)
if __name__=="__main__":main()
