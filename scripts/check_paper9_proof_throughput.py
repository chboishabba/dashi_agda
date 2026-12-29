#!/usr/bin/env python3
"""Resumable proof-throughput campaign, separate from digit-only Pareto.
Each producer + replay runs in a bounded subprocess; no CI, no kernel claim.
"""
import argparse, json, os, platform, signal, statistics, subprocess, tempfile
from pathlib import Path
from time import monotonic
from check_pi_p0_existing_candidate_campaign import fingerprint, capture, FLAGS, LINK, ROOT
from check_pi_p0_checkpointed import save
from check_pi_p0_cost_fibre_pareto import EXPECTED
from paper9_gmp_proof_bundle import MODES, verify

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--checkpoint",type=Path,required=True)
    p.add_argument("--bundles",type=Path,required=True)
    p.add_argument("--digits",type=int,nargs="+",default=[10000,100000,500000,1000000])
    p.add_argument("--reps",type=int,default=3)
    p.add_argument("--budget",type=float,default=82)
    p.add_argument("--retry-failed",action="store_true")
    p.add_argument("--replay-engine",choices=("python","native"),default="python")
    a=p.parse_args()
    if not(0<a.budget<=85 and a.reps in (1,3,5)) or len(set(a.digits))!=len(a.digits) or any(d not in EXPECTED for d in a.digits):
        p.error("unsupported campaign configuration")
    start=monotonic(); scripts=ROOT/"scripts"
    names=list(MODES)
    flags=[*FLAGS,"-pthread"]
    deps=["paper9_gmp_native_certificate.cpp","paper9_native_receipt_format.hpp","pi_p0_factorized_endpoint.hpp","paper9_native_replay.cpp","paper9_native_replay_cache.hpp","paper9_native_replay_residual.hpp","paper9_native_replay_cut.hpp","paper9_gmp_proof_bundle.py",
        "paper9_native_receipt_to_agda.py","check_paper9_gmp_certificate_receipt.py",
        "paper9_gmp_trace_to_lean.py","check_pi_p0_existing_candidate_campaign.py",
        "check_pi_p0_checkpointed.py","check_pi_p0_cost_fibre_pareto.py",
        "check_pi_p0_consolidated_acceptance.py",Path(__file__).name]
    header=dict(schema="paper9-proof-throughput-v6",manifest=fingerprint([scripts/n for n in deps]),
        host=dict(system=platform.platform(),machine=platform.machine(),compiler=capture(["g++","--version"]),
                  cpu=next((l.split(":",1)[1].strip() for l in Path("/proc/cpuinfo").read_text().splitlines() if l.startswith("model name")),"unknown"),
                  gmp=capture(["pkg-config","--modversion","gmp"]),openssl=capture(["pkg-config","--modversion","openssl"])),
        digits=a.digits,reps=a.reps,modes=names,bundles=str(a.bundles.resolve()),flags=flags,link=LINK,replay_engine=a.replay_engine,coarsening_audit=os.environ.get("PAPER9_REPLAY_AUDIT_COARSENING","0"),cut_audit=os.environ.get("PAPER9_REPLAY_AUDIT_CUTS","0"),endpoint_mode=os.environ.get("PAPER9_REPLAY_ENDPOINT_MODE","direct"),receipt_format=os.environ.get("PAPER9_RECEIPT_FORMAT","expanded"),producer_endpoint_mode=os.environ.get("PAPER9_PRODUCER_ENDPOINT_MODE","auto"),replay_profile=os.environ.get("PAPER9_REPLAY_PROFILE","0"),kernel_checked=False)
    state=json.loads(a.checkpoint.read_text()) if a.checkpoint.exists() else dict(header=header,jobs={})
    if state["header"]!=header: raise ValueError("checkpoint mismatch")
    jobs=[("normal",d,i,m) for d in a.digits for i in range(a.reps) for m in names[i%len(names):]+names[:i%len(names)]]
    jobs += [(case,10000,0,m) for case in ("guard","series") for m in ("dag","adaptive","valuation4_adaptive","valuation4_dag","valuation4_dag_adaptive","valuation4_dag_peeled","uncached_forest_peeled","stable_forest_peeled")]
    def key(j): return ":".join(map(str,j))
    if set(state["jobs"])-{key(j) for j in jobs}: raise ValueError("unknown checkpoint job")
    def run(args):
        remaining=a.budget-(monotonic()-start)
        if remaining<=0: raise subprocess.TimeoutExpired(args,0)
        env=dict(os.environ,PAPER9_CAMPAIGN_GROUP="1")
        proc=subprocess.Popen(args,cwd=ROOT,env=env,start_new_session=True,
                              stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True)
        try:
            out,err=proc.communicate(timeout=remaining)
            if proc.returncode: raise subprocess.CalledProcessError(proc.returncode,args,out,err)
            return subprocess.CompletedProcess(args,proc.returncode,out,err)
        finally:
            # Even when the direct worker has exited, reap any remaining
            # compiler/time/producer descendants in its private group.
            try: os.killpg(proc.pid,signal.SIGKILL)
            except ProcessLookupError: pass
            proc.wait()
    def validate(j,r):
        case,d,i,m=j
        manifest=r["manifest"]
        if r.get("replay_engine","python")!=a.replay_engine: raise ValueError("replay engine mismatch")
        if manifest["output_sha"]!=EXPECTED[d] or manifest["mode"]!=m or max(manifest["depths"])!=d:
            raise ValueError("wrong output/mode")
        rows=[l for l in r["stdout"].splitlines() if l.startswith("TRACE_SUMMARY ")]
        if len(rows)!=1: raise ValueError("trace counters")
        counter=dict(t.split("=",1) for t in rows[0].split()[1:])
        mode_names={"post_admission":"post_admission","fused":"fused","reduced":"fused_reduced","dag":"fused_dag","adaptive":"fused_adaptive"}
        if counter["mode"]!=mode_names.get(m,m): raise ValueError("literal producer mode mismatch")
        if case!="normal" and int(counter["attempts"])<2: raise ValueError("stress did not retry")
        if m in ("adaptive","valuation4_adaptive","valuation4_dag_adaptive","valuation4_dag_peeled","uncached_forest_peeled","stable_forest_peeled"):
            repair=[l for l in r["stdout"].splitlines() if l.startswith("REPAIR_SUMMARY ")]
            if len(repair)!=1: raise ValueError("repair counters")
            rr={k:int(v) for k,v in (t.split("=",1) for t in repair[0].split()[1:])}
            if rr["root_repairs"]+rr["series_repairs"]!=int(counter["attempts"])-1 or int(counter["source_traversals"])!=1+rr["series_repairs"]: raise ValueError("repair accounting")
            if case=="guard" and rr["root_repairs"]<1: raise ValueError("guard-only control")
            if case=="series" and rr["series_repairs"]<1: raise ValueError("series extension control")
        if m in ("valuation4_dag_peeled","uncached_forest_peeled","stable_forest_peeled"):
            lines=[l for l in r["stdout"].splitlines() if l.startswith("PEELED_SUMMARY ")]
            if len(lines)!=1: raise ValueError("peeled counters")
            pr={k:int(v) for k,v in (s.split("=",1) for s in lines[0].split()[1:])}
            if pr["builds"]!=1+rr["series_repairs"] or pr["reuses"]!=rr["root_repairs"]:
                raise ValueError("peeled root accounting")
        if m in ("uncached_forest_peeled","stable_forest_peeled"):
            lines=[l for l in r["stdout"].splitlines() if l.startswith("FOREST_SUMMARY ")]
            if len(lines)!=1: raise ValueError("forest counters")
            fr={k:int(v) for k,v in (s.split("=",1) for s in lines[0].split()[1:])}
            if fr["requests"]!=1+rr["series_repairs"] or int(counter["trace_traversals"])!=1 or int(counter["discarded_traces"])!=0:
                raise ValueError("forest deferred trace accounting")
            if not 0<=fr["retained_payload"]<=fr["peak_retained_payload_upper"]<=fr["payload_budget"]:
                raise ValueError("forest budget")
            if not 0<=fr["trace_retained_payload"]<=fr["payload_budget"]//4 or fr["trace_computed_merges"]<0 or fr["trace_reused_merges"]<0:
                raise ValueError("canonical trace accounting")
        if m=="stable_forest_peeled":
            lines=[l for l in r["stdout"].splitlines() if l.startswith("CANONICAL_CACHE_SUMMARY ")]
            if len(lines)!=1: raise ValueError("canonical cache counters")
            cc={k:int(v) for k,v in (s.split("=",1) for s in lines[0].split()[1:])}
            cert=[l for l in r["stdout"].splitlines() if l.startswith("CERT ")]
            if len(cert)!=1: raise ValueError("certificate count")
            n=int(dict(s.split("=",1) for s in cert[0].split()[1:])["cutoff"])
            if cc["computed_merges"]+cc["reused_merges"]!=n-1 or cc["reused_merges"]!=0:
                raise ValueError("fresh canonical trace accounting")
            if not 0<=cc["retained_payload"]<=cc["peak_retained_payload"]<=cc["payload_budget"] or cc["payload_budget"]!=fr["payload_budget"]//4:
                raise ValueError("canonical cache budget")
        if m in ("dag","adaptive","valuation4_dag","valuation4_dag_adaptive","valuation4_dag_peeled"):
            dag=[l for l in r["stdout"].splitlines() if l.startswith("DAG_SUMMARY ")]
            if len(dag)!=1: raise ValueError("DAG counters")
            dr={k:int(v) for k,v in (t.split("=",1) for t in dag[0].split()[1:])}
            if dr["computed_merges"]+dr["reused_merges"]!=dr["scheduled_merges"] or dr["peak_entries"]>8192:
                raise ValueError("DAG accounting")
            if m in ("valuation4_dag","valuation4_dag_adaptive","valuation4_dag_peeled"):
                if not 0<=dr["retained_payload"]<=dr["peak_retained_payload"]<=dr["payload_budget"] or dr["evicted_entries"]<0:
                    raise ValueError("retained payload budget")
            if int(counter["attempts"])==1 and (dr["hits"] or dr["reused_merges"] or dr["reopened_bytes"]):
                raise ValueError("unexpected first-attempt reuse")
            if case=="series" and m in ("valuation4_dag","valuation4_dag_adaptive","valuation4_dag_peeled") and not (dr["hits"] and dr["reused_merges"] and dr["reopened_bytes"]):
                raise ValueError("series retry did not reopen a valuation subtree")
        if verify(a.bundles/r["bundle"],replay=False)!=manifest: raise ValueError("persisted bundle mismatch")
    # Matched schedules must have literal identical source factors,
    # not just the same certified decimal output. Adaptive schedules
    # are allowed different cutoff/bit coordinates.
    def matched(j,r):
        case,d,i,m=j
        paired=("valuation4_dag_adaptive","valuation4_dag_peeled","uncached_forest_peeled","stable_forest_peeled")
        if m in paired:
            for other in paired:
                prior=state["jobs"].get(key((case,d,i,other)))
                if prior and prior["status"]=="pass" and prior["row"]["manifest"]["files"]!=r["manifest"]["files"]:
                    raise ValueError("matched forest/peeled/adaptive source coordinates")
        if case!="normal" or m in ("adaptive","valuation4_adaptive","valuation4_dag_adaptive","valuation4_dag_peeled","uncached_forest_peeled","stable_forest_peeled"): return
        for other in names:
            if other in ("adaptive","valuation4_adaptive","valuation4_dag_adaptive","valuation4_dag_peeled","uncached_forest_peeled","stable_forest_peeled"): continue
            prior=state["jobs"].get(key((case,d,i,other)))
            if prior and prior["status"]=="pass" and prior["row"]["manifest"]["files"]!=r["manifest"]["files"]:
                raise ValueError("matched source trace mismatch "+other)
    for j in jobs:
        row=state["jobs"].get(key(j))
        if row and row["status"]=="pass":
            validate(j,row["row"]);matched(j,row["row"])
    done=0
    with tempfile.TemporaryDirectory(prefix="paper9-proof-campaign-") as td:
        binaries={}; verifier=Path(td)/"replay"
        for j in jobs:
            k=key(j); case,d,i,m=j;old=state["jobs"].get(k)
            if old and (old["status"]=="pass" or not a.retry_failed): continue
            try:
                if case not in binaries:
                    exe=Path(td)/case
                    extra={"normal":[],"guard":["-DPAPER9_TEST_GUARD_BITS=-32"],"series":["-DPAPER9_TEST_SERIES_SHORT=64"]}[case]
                    run(["g++",*flags,*extra,str(scripts/deps[0]),*LINK,"-o",str(exe)])
                    binaries[case]=exe
                if a.replay_engine=="native" and not verifier.exists():
                    run(["g++","-O3","-std=c++17","-Wall","-Wextra","-Werror",str(scripts/"paper9_native_replay.cpp"),"-lgmpxx","-lgmp","-lcrypto","-o",str(verifier)])
                replay_args=["--native-replay",str(verifier)] if a.replay_engine=="native" else []
                remaining=a.budget-(monotonic()-start)
                result=run(["python3",str(scripts/"paper9_gmp_proof_bundle.py"),"--binary",str(binaries[case]),"--root",str(a.bundles.resolve()),
                            "--depths","0","16",str(d),"--mode",m,"--timeout",str(max(0.01,remaining)),*replay_args])
                row=json.loads(result.stdout);validate(j,row);matched(j,row)
                state["jobs"][k]=dict(status="pass",row=row)
            except subprocess.TimeoutExpired:
                print("TIMEOUT",k,"earlier receipts preserved",flush=True);break
            except (subprocess.CalledProcessError,ValueError,KeyError,OSError) as e:
                state["jobs"][k]=dict(status="fail",error=str(e),stderr=getattr(e,"stderr",None))
            save(a.checkpoint,state);done+=1
            left=len(jobs)-len(state["jobs"]);rate=done/max(monotonic()-start,1e-9)
            print(state["jobs"][k]["status"].upper(),k,f"done={len(state['jobs'])}/{len(jobs)} rate={rate:.3f} jobs/s eta={left/rate:.1f}s",flush=True)
    metrics=("produce_seconds","replay_seconds","publication_seconds","total_seconds","producer_peak_rss_kib","trace_bytes","receipt_bytes")
    state["medians"]={}
    for d in a.digits:
        vals={}
        for m in names:
            rows=[state["jobs"].get(key(("normal",d,i,m))) for i in range(a.reps)]
            if all(r and r["status"]=="pass" for r in rows):
                vals[m]={f:statistics.median(r["row"][f] for r in rows) for f in metrics}
        state["medians"][str(d)]=vals
    save(a.checkpoint,state)
    passed=sum(r["status"]=="pass" for r in state["jobs"].values())
    print("COMPLETE" if passed==len(jobs) else "CHECKPOINT",f"pass={passed}/{len(jobs)}",flush=True)
if __name__=="__main__":main()
