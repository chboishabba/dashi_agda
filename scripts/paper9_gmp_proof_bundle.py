#!/usr/bin/env python3
"""Immutable, independently replayed proof bundles for the original GMP adapter.
Local filesystem transaction: publish a complete directory, never two separate
receipt/trace renames. No kernel acceptance or external fastest claim.
"""
import argparse
import ctypes
import errno
import re
import signal
import stat
import hashlib
import math
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
from time import monotonic
import paper9_native_receipt_to_agda as bridge

MODES = {"post_admission":"--compact-trace", "fused":"--compact-trace-fused",
         "reduced":"--compact-trace-fused-reduced", "dag":"--compact-trace-fused-dag",
         "adaptive":"--compact-trace-fused-adaptive",
         "valuation1":"--compact-trace-valuation1","valuation4":"--compact-trace-valuation4",
         "valuation4_adaptive":"--compact-trace-valuation4-adaptive","gcd4":"--compact-trace-gcd4",
         "valuation4_dag":"--compact-trace-valuation4-dag",
         "valuation4_dag_adaptive":"--compact-trace-valuation4-dag-adaptive",
         "valuation4_dag_peeled":"--compact-trace-valuation4-dag-peeled",
         "uncached_forest_peeled":"--compact-trace-uncached-forest-peeled",
         "stable_forest_peeled":"--compact-trace-stable-forest-peeled"}

GPU_FOREST_REPLAY_MODES = {m:"--compact-trace-"+m.replace("_","-") for m in ("gpu_ntt_device_forest_replay","gpu_ntt_forest_replay","gpu_schoolbook_forest_replay")}
GPU_FOREST_MODES = {**GPU_FOREST_REPLAY_MODES,"gpu_ntt_forest":"--compact-trace-gpu-ntt-forest","gpu_schoolbook_forest":"--compact-trace-gpu-schoolbook-forest"}
GPU_MODES = {"gpu_ntt_device":"--compact-trace-gpu-ntt-device","gpu_ntt":"--compact-trace-gpu-ntt","gpu_schoolbook":"--compact-trace-gpu-schoolbook",**GPU_FOREST_MODES}
GPU_REPLAY_MODES = {**GPU_FOREST_REPLAY_MODES,"gpu_ntt_device_replay":"--compact-trace-gpu-ntt-device-replay","gpu_ntt_replay":"--compact-trace-gpu-ntt-replay", "gpu_schoolbook_replay":"--compact-trace-gpu-schoolbook-replay"}
ALL_MODES = {**MODES, **GPU_MODES, **GPU_REPLAY_MODES}

def digest(path):
    h=hashlib.sha256()
    with path.open("rb") as f:
        for block in iter(lambda:f.read(1<<20),b""):
            h.update(block)
    return h.hexdigest()

def sync_dir(path):
    fd=os.open(path,os.O_RDONLY|os.O_DIRECTORY)
    try: os.fsync(fd)
    finally: os.close(fd)

def fsync_file(path):
    with path.open("rb") as f: os.fsync(f.fileno())

def canonical(data):
    return (json.dumps(data,sort_keys=True,separators=(",",":"))+"\n").encode()

def regular(path):
    if not stat.S_ISREG(path.lstat().st_mode):
        raise ValueError("nonregular bundle member")

def require_candidate_format(path):
    """Reject accidental format fallback, without restricting historical verification."""
    mode=os.environ.get("PAPER9_RECEIPT_FORMAT","expanded")
    schemas={"expanded":"paper9-gmp-native-coordinate-v1","factorized":"paper9-gmp-factorized-coordinate-v1"}
    if mode not in schemas: raise ValueError("unknown producer receipt format")
    regular(path)
    with path.open("rb") as f: line=f.readline(128)
    if line!=("schema "+schemas[mode]+"\n").encode():
        raise ValueError("producer receipt format mismatch")

def replay_members(folder,depths,native_replay=None):
    """Same literal proof boundary, explicitly selected independent engine."""
    for name in ("receipt","trace"):
        regular(folder/name)
    if native_replay is None:
        doc=bridge.parse_native((folder/"receipt").read_text(),folder/"trace")
        return doc,bridge.prefixes(doc,depths)
    # Native executable is a trusted local verifier, NOT the producer.
    # Nonzero status, unsupported format or timeout is a hard refusal.
    proc=run_producer([str(Path(native_replay).resolve()),str(folder/"receipt"),
                       str(folder/"trace"),*map(str,depths)],80)
    return validate_native_result(json.loads(proc.stdout),depths)

def validate_native_result(doc,depths):
    if not isinstance(doc,dict) or set(doc)!={"digits","n","bits","sha256","prefixes"} or any(type(doc[k]) is not int for k in ("digits","n","bits")):
        raise ValueError("native replay schema")
    if doc["digits"]!=max(depths) or doc["n"]<=0 or doc["bits"]<=0 or not isinstance(doc["sha256"],str) or re.fullmatch(r"[0-9a-f]{64}",doc["sha256"]) is None:
        raise ValueError("native replay identity")
    rows=doc["prefixes"]
    if not isinstance(rows,list) or len(rows)!=len(depths):
        raise ValueError("native replay depths")
    for j,row in zip(depths,rows):
        if set(row)!={"depth","floor","sha256"} or row["depth"]!=j or type(row["depth"]) is not int:
            raise ValueError("native prefix identity")
        v=row["floor"]
        if not isinstance(v,str) or len(v)!=j+1 or re.fullmatch(r"3[0-9]*",v) is None or hashlib.sha256(v.encode()).hexdigest()!=row["sha256"]:
            raise ValueError("native prefix shape/digest")
    if rows[-1]["sha256"]!=doc["sha256"] or any(not rows[-1]["floor"].startswith(x["floor"]) for x in rows):
        raise ValueError("native prefix coarsening")
    return doc,rows

def verify(folder, replay=True, native_replay=None):
    if not stat.S_ISDIR(folder.lstat().st_mode):
        raise ValueError("non-directory bundle")
    regular(folder/"manifest.json")
    raw=(folder/"manifest.json").read_bytes()
    manifest=json.loads(raw)
    if set(manifest)!={"schema","mode","depths","output_sha","kernel_checked","files"}:
        raise ValueError("manifest fields")
    if canonical(manifest)!=raw or folder.name!=hashlib.sha256(raw).hexdigest():
        raise ValueError("bundle content address")
    ds=manifest["depths"]
    if not isinstance(ds,list) or not ds or any(type(d) is not int or d<0 for d in ds) or ds!=sorted(set(ds)):
        raise ValueError("manifest depths")
    if manifest["mode"] not in ALL_MODES or not isinstance(manifest["output_sha"],str) or re.fullmatch(r"[0-9a-f]{64}",manifest["output_sha"]) is None:
        raise ValueError("manifest mode/hash")
    if manifest["schema"]!="paper9-proof-bundle-v1" or manifest["kernel_checked"] is not False:
        raise ValueError("bundle schema/status")
    if set(manifest["files"])!={"receipt","trace","prefixes.json"}:
        raise ValueError("bundle member set")
    if set(p.name for p in folder.iterdir())!=set(manifest["files"])|{"manifest.json"}:
        raise ValueError("unexpected bundle member")
    for name,sha in manifest["files"].items():
        regular(folder/name)
        if digest(folder/name)!=sha: raise ValueError("bundle member digest")
    if replay:
        doc,rows=replay_members(folder,manifest["depths"],native_replay)
        if doc["sha256"]!=manifest["output_sha"] or doc["digits"]!=max(manifest["depths"]):
            raise ValueError("source identity")
        if canonical(rows)!=(folder/"prefixes.json").read_bytes():
            raise ValueError("batch prefix readback")
    return manifest

def publish_noreplace(stage, final):
    # Linux local-filesystem contract. Do not silently fall back to a
    # rename that can replace a preexisting EMPTY destination directory.
    libc=ctypes.CDLL(None,use_errno=True)
    rename=getattr(libc,"renameat2",None)
    if rename is None: raise OSError(errno.ENOSYS,"renameat2 unavailable")
    rename.argtypes=[ctypes.c_int,ctypes.c_char_p,ctypes.c_int,ctypes.c_char_p,ctypes.c_uint]
    rename.restype=ctypes.c_int
    if rename(-100,os.fsencode(stage),-100,os.fsencode(final),1)!=0:
        e=ctypes.get_errno()
        raise OSError(e,os.strerror(e),str(final))

def run_producer(args, timeout):
    inherited=os.environ.get("PAPER9_CAMPAIGN_GROUP")=="1"
    p=subprocess.Popen(args,stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True,
                       start_new_session=not inherited)
    try:
        out,err=p.communicate(timeout=timeout)
    except subprocess.TimeoutExpired:
        if inherited:
            p.kill()  # outer supervisor kills the entire worker group
        else:
            try: os.killpg(p.pid,signal.SIGKILL)
            except ProcessLookupError: pass
        p.communicate()
        raise
    if p.returncode: raise subprocess.CalledProcessError(p.returncode,args,out,err)
    return subprocess.CompletedProcess(args,p.returncode,out,err)

def parse_records(stdout,tag):
    return [dict(x.split("=",1) for x in l.split()[1:]) for l in stdout.splitlines() if l.startswith(tag+" ")]

def prepare(stage,depths,mode,cert,native_replay=None,prechecked=None):
    """Replay exactly once, and bind private candidate bytes before publication."""
    t=monotonic()
    if prechecked is None:
        doc,rows=replay_members(stage,depths,native_replay)
        prior_seconds=0.0; cache=None; bound=None
    else:
        doc,rows,prior_seconds,cache,bound=prechecked
    if doc["digits"]!=max(depths) or cert.get("sha")!=doc["sha256"] or int(cert["digits"])!=doc["digits"] or int(cert["cutoff"])!=doc["n"] or int(cert["bits"])!=doc["bits"]:
        raise ValueError("producer certificate identity")
    (stage/"prefixes.json").write_bytes(canonical(rows))
    replay_seconds=prior_seconds+monotonic()-t
    manifest=dict(schema="paper9-proof-bundle-v1",mode=mode,depths=depths,
        output_sha=doc["sha256"],kernel_checked=False,
        files={n:digest(stage/n) for n in ("receipt","trace","prefixes.json")})
    if bound is not None and any(manifest["files"][k]!=v for k,v in bound.items()):
        raise ValueError("session source bytes changed after replay")
    raw=canonical(manifest)
    (stage/"manifest.json").write_bytes(raw)
    key=hashlib.sha256(raw).hexdigest()
    result=dict(bundle=key,manifest=manifest,replay_seconds=replay_seconds,replay_engine="native" if native_replay is not None else "python")
    if cache is not None: result["replay_cache"]=cache
    return result

def prepare_many(items,native_replay=None,cache_bytes=None):
    """Authenticate all staged occurrences before publication. The cache is
    independent process-local replay state, never a producer checkpoint."""
    if cache_bytes is None:
        return [prepare(*item,native_replay) for item in items],None
    if native_replay is None or type(cache_bytes) is not int or not 0<=cache_bytes<=1<<30 or not items:
        raise ValueError("native replay session configuration")
    argv=[str(Path(native_replay).resolve()),"--session",str(cache_bytes)]
    bounds=[]
    for stage,depths,mode,cert in items:
        for k in ("receipt","trace"): regular(stage/k)
        bounds.append({k:digest(stage/k) for k in ("receipt","trace")})
        argv.extend([str(stage/"receipt"),str(stage/"trace"),str(len(depths)),*map(str,depths)])
    start=monotonic()
    proc=run_producer(argv,80)
    session_seconds=monotonic()-start
    records=[json.loads(line) for line in proc.stdout.splitlines()]
    if len(records)!=len(items): raise ValueError("native replay session occurrence count")
    prepared=[];previous_peak=0
    for i,(record,item,bound) in enumerate(zip(records,items,bounds)):
        if not isinstance(record,dict) or set(record)!={"index","result","computed","reused","hits","mismatches","retained","peak","seconds"} or type(record["index"]) is not int or record["index"]!=i:
            raise ValueError("native replay session schema")
        stage,depths,mode,cert=item
        doc,rows=validate_native_result(record["result"],depths)
        cache={k:record[k] for k in ("computed","reused","hits","mismatches","retained","peak")}
        if any(type(v) is not int or v<0 for v in cache.values()) or cache["computed"]+cache["reused"]!=doc["n"]-1 or cache["hits"]>cache["reused"] or not 0<=cache["retained"]<=cache["peak"]<=cache_bytes or cache["peak"]<previous_peak:
            raise ValueError("native replay session accounting")
        if cache_bytes==0 and any(cache[k] for k in ("reused","hits","mismatches","retained","peak")):
            raise ValueError("zero-retention replay reused state")
        previous_peak=cache["peak"]
        seconds=record["seconds"]
        if type(seconds) not in (int,float) or not math.isfinite(seconds) or seconds<0:
            raise ValueError("native replay session timing")
        prepared.append(prepare(*item,native_replay,prechecked=(doc,rows,seconds,cache,bound)))
    return prepared,dict(cache_bytes=cache_bytes,process_seconds=session_seconds,peak_payload=previous_peak)


def publish_prepared(stage,root,prepared):
    key=prepared["bundle"]
    manifest=prepared["manifest"]
    final=root/key
    t=monotonic()
    # Private candidate already replayed. Recheck byte identity, not the
    # expensive source arithmetic, before committing it to durable storage.
    if (stage/"manifest.json").read_bytes()!=canonical(manifest):
        raise ValueError("prepared manifest changed")
    for name,sha in manifest["files"].items():
        regular(stage/name)
        if digest(stage/name)!=sha: raise ValueError("prepared candidate changed")
    for p in stage.iterdir(): fsync_file(p)
    sync_dir(stage)
    try: publish_noreplace(stage,final)
    except OSError as exc:
        if exc.errno!=errno.EEXIST: raise
        if verify(final,replay=False)!=manifest: raise ValueError("publication collision")
        shutil.rmtree(stage)
    sync_dir(root)
    return dict(**prepared,publication_seconds=monotonic()-t,trace_bytes=(final/"trace").stat().st_size,
        receipt_bytes=(final/"receipt").stat().st_size)

def seal(stage,root,depths,mode,cert,native_replay=None):
    return publish_prepared(stage,root,prepare(stage,depths,mode,cert,native_replay))

def produce_gpu_forest_session(binary,root,depths,mode,budget,timeout,native_replay=None,checkpoint_in=None,checkpoint_out=None,replay_cache_bytes=None):
    """Reuse one device/forest process; original independent replay and sealing."""
    if mode not in GPU_FOREST_MODES or not depths or min(depths)<0 or not 0<=budget<=2**32-1:
        raise ValueError("GPU forest session configuration")
    resume=checkpoint_out is not None
    if checkpoint_in is not None:
        if not resume: raise ValueError("GPU restore requires new checkpoint directory")
        regular(checkpoint_in)
    if resume and checkpoint_out.exists(): raise ValueError("checkpoint directory already exists")
    root.mkdir(parents=True,exist_ok=True)
    start=monotonic()
    with tempfile.TemporaryDirectory(prefix=".gpu-forest-session-",dir=root) as tmp:
        work=Path(tmp); raw=work/"candidates"; rss=work/"rss"
        flag="--session-"+mode.replace("_","-")+("-resume" if resume else "")
        extra=[str(checkpoint_in.resolve()) if checkpoint_in is not None else "-"] if resume else []
        proc=run_producer(["/usr/bin/time","-f","%M","-o",str(rss),str(binary.resolve()),
            flag,str(raw),str(budget),*extra,*map(str,depths)],timeout)
        produce_seconds=monotonic()-start
        peak=int(rss.read_text())
        if peak<=0: raise ValueError("GPU forest RSS")
        certs=parse_records(proc.stdout,"CERT")
        if mode in GPU_FOREST_REPLAY_MODES and parse_records(proc.stdout,"GPU_ADMISSION")!=[{"policy":"independent_replay_pending"}]:
            raise ValueError("unadmitted forest policy mismatch")
        summaries=parse_records(proc.stdout,"GPU_FOREST_SUMMARY")
        expected={f"candidate-{i}.{ext}" for i in range(len(depths)) for ext in ("receipt","trace")}
        saves=parse_records(proc.stdout,"CHECKPOINT_SAVED")
        restores=parse_records(proc.stdout,"CHECKPOINT_RESTORE")
        if len(restores)!=(1 if checkpoint_in is not None else 0) or (saves and not resume):
            raise ValueError("GPU checkpoint mode/count")
        if restores and (restores[0]["authority"]!="exact_replay" or int(restores[0]["cutoff"])<=0):
            raise ValueError("GPU checkpoint restore authority")
        if len(certs)!=len(depths) or len(summaries)!=len(depths):
            raise ValueError("GPU forest occurrence count")
        checkpoint_members={}
        for row in saves:
            i=int(row["index"])
            if not 0<=i<len(depths) or i in checkpoint_members or row["independent_replay"]!="pending":
                raise ValueError("GPU checkpoint occurrence")
            path=raw/f"candidate-{i}.checkpoint";regular(path)
            if int(row["cutoff"])!=int(certs[i]["cutoff"]) or path.stat().st_size!=int(row["bytes"]):
                raise ValueError("GPU checkpoint coordinate")
            expected.add(path.name);checkpoint_members[i]=path
        if {p.name for p in raw.iterdir()}!=expected:
            raise ValueError("GPU forest candidate occurrence set")
        items=[]
        for i,(d,cert,row) in enumerate(zip(depths,certs,summaries)):
            n=int(cert["cutoff"])
            if int(row["index"])!=i or int(row["digits"])!=d or int(row["cutoff"])!=n or int(row["budget"])!=budget:
                raise ValueError("GPU forest occurrence identity")
            keys=("root_requests","upper_joins","reused_merges","valuation_submissions","final_computed",
                "final_reused","trace_computed","trace_reused","retained")
            counters={k:int(row[k]) for k in keys}
            if min(counters.values())<0 or n<=0 or counters["root_requests"]<=0 or counters["retained"]>budget:
                raise ValueError("GPU forest counters")
            if counters["final_computed"]+counters["final_reused"]!=n-1 or counters["trace_computed"]+counters["trace_reused"]!=n-1:
                raise ValueError("GPU forest occurrence accounting")
            stage=work/f"stage-{i}";stage.mkdir()
            for ext in ("receipt","trace"):
                source=raw/f"candidate-{i}.{ext}";regular(source);os.rename(source,stage/ext)
            require_candidate_format(stage/"receipt")
            items.append((stage,[d],mode,cert))
        prepared,replay_session=prepare_many(items,native_replay,replay_cache_bytes)
        # No publication before all candidate members independently replay.
        occurrences=[]
        for item,checked,row in zip(items,prepared,summaries):
            stage=item[0]
            occurrences.append(dict(**publish_prepared(stage,root,checked),cache=row))
        snapshots=[]
        if resume:
            checkpoint_out.mkdir(mode=0o700)
            for i,path in checkpoint_members.items():
                target=checkpoint_out/path.name;temp=checkpoint_out/(path.name+".tmp")
                shutil.copyfile(path,temp);fsync_file(temp);os.rename(temp,target);sync_dir(checkpoint_out)
                snapshots.append(dict(index=i,path=str(target.resolve()),sha256=digest(target),bytes=target.stat().st_size))
            sync_dir(checkpoint_out.parent)
        return dict(schema="paper9-gpu-forest-session-v1",mode=mode,depths=depths,budget=budget,
            occurrences=occurrences,checkpoints=snapshots,checkpoint_restore=restores,replay_session=replay_session,
            produce_seconds=produce_seconds,total_seconds=monotonic()-start,
            producer_peak_rss_kib=peak,stdout=proc.stdout,stderr=proc.stderr)

def produce_session(binary,root,depths,mode,budget,timeout=60,checkpoint_in=None,checkpoint_out=None,native_replay=None,replay_cache_bytes=None):
    """Run ordered separate requests, retaining native state only in process.
    Each candidate is independently reopened and published by seal().
    Repeated depths remain separate occurrences; no invented cache receipt.
    """
    if replay_cache_bytes is not None and (native_replay is None or type(replay_cache_bytes) is not int or not 0<=replay_cache_bytes<=1<<30):
        raise ValueError("native replay cache requires native verifier and bounded allowance")
    if mode in GPU_FOREST_MODES:
        return produce_gpu_forest_session(binary,root,depths,mode,budget,timeout,native_replay,checkpoint_in,checkpoint_out,replay_cache_bytes)
    if mode not in ("valuation4_dag_peeled","uncached_forest_peeled","stable_forest_peeled") or not depths or min(depths)<0 or budget<0:
        raise ValueError("session configuration")
    resume=checkpoint_out is not None
    if (resume and mode!="stable_forest_peeled") or (checkpoint_in is not None and not resume):
        raise ValueError("checkpoint session requires stable forest and new checkpoint directory")
    if checkpoint_in is not None: regular(checkpoint_in)
    if resume and checkpoint_out.exists(): raise ValueError("checkpoint directory already exists")
    root.mkdir(parents=True,exist_ok=True)
    start=monotonic()
    with tempfile.TemporaryDirectory(prefix=".session-",dir=root) as tmp:
        work=Path(tmp); raw=work/"candidates"; rss=work/"rss"
        forest=mode in ("uncached_forest_peeled","stable_forest_peeled")
        flag={"uncached_forest_peeled":"--session-uncached","stable_forest_peeled":"--session-forest"}.get(mode,"--session")
        extra=[]
        if resume:
            flag="--session-forest-resume"
            extra=[str(checkpoint_in.resolve()) if checkpoint_in is not None else "-"]
        proc=run_producer(["/usr/bin/time","-f","%M","-o",str(rss),str(binary.resolve()),
            flag,str(raw),str(budget),*extra,*map(str,depths)],timeout)
        produce_seconds=monotonic()-start
        peak=int(rss.read_text())
        if peak<=0: raise ValueError("RSS")
        certs=parse_records(proc.stdout,"CERT")
        candidates=parse_records(proc.stdout,"SESSION_CANDIDATE")
        traces=parse_records(proc.stdout,"TRACE_SUMMARY")
        repairs=parse_records(proc.stdout,"REPAIR_SUMMARY")
        caches=parse_records(proc.stdout,"FOREST_SUMMARY" if forest else "DAG_SUMMARY")
        canonical_caches=parse_records(proc.stdout,"CANONICAL_CACHE_SUMMARY")
        if len(canonical_caches)!=(len(depths) if mode=="stable_forest_peeled" else 0): raise ValueError("canonical cache occurrence count")
        peeled=parse_records(proc.stdout,"PEELED_SUMMARY")
        if any(len(x)!=len(depths) for x in (certs,candidates,traces,repairs,caches,peeled)):
            raise ValueError("session occurrence count")
        expected={f"candidate-{i}.{ext}" for i in range(len(depths)) for ext in ("receipt","trace")}
        saves=parse_records(proc.stdout,"CHECKPOINT_SAVED")
        restores=parse_records(proc.stdout,"CHECKPOINT_RESTORE")
        if len(restores)!=(1 if checkpoint_in is not None else 0) or (saves and not resume):
            raise ValueError("checkpoint mode/count")
        if restores and (restores[0]["authority"]!="exact_replay" or int(restores[0]["cutoff"])<=0):
            raise ValueError("checkpoint restore authority")
        checkpoint_members={}
        for row in saves:
            i=int(row["index"])
            if not 0<=i<len(depths) or i in checkpoint_members or row["independent_replay"]!="pending":
                raise ValueError("checkpoint occurrence")
            path=raw/f"candidate-{i}.checkpoint"
            regular(path)
            if int(row["cutoff"])!=int(certs[i]["cutoff"]) or path.stat().st_size!=int(row["bytes"]):
                raise ValueError("checkpoint coordinate")
            expected.add(path.name)
            checkpoint_members[i]=path
        if {p.name for p in raw.iterdir()}!=expected: raise ValueError("candidate member set")
        # Validate every occurrence before publishing any. A later fsync or
        # publication failure can leave earlier valid bundles, never a
        # completed session claim; rerun can reuse their content addresses.
        items=[]
        for i,d in enumerate(depths):
            c=candidates[i]; tr=traces[i]; rr=repairs[i]; ca=caches[i]; pp=peeled[i]
            if int(c["index"])!=i or int(c["digits"])!=d or int(certs[i]["digits"])!=d or c["independent_replay"]!="pending" or tr["mode"]!=mode:
                raise ValueError("session source coordinate")
            n=int(certs[i]["cutoff"]); sr=int(rr["series_repairs"]); r=int(rr["root_repairs"])
            if int(tr["attempts"])!=1+sr+r or int(tr["source_traversals"])!=1+sr or int(pp["builds"])!=1+sr or int(pp["reuses"])!=r:
                raise ValueError("session retry accounting")
            if not 0<=int(c["retained_payload"])<=budget or not 0<=int(ca["retained_payload"])<=int(ca["peak_retained_payload_upper"] if mode=="stable_forest_peeled" else ca["peak_retained_payload"])<=budget or int(ca["payload_budget"])!=budget:
                raise ValueError("session budget")
            if forest:
                if int(ca["requests"])!=1+sr or int(tr["trace_traversals"])!=1 or int(tr["discarded_traces"])!=0:
                    raise ValueError("forest deferred trace")
                if int(ca["trace_computed_merges"])+int(ca["trace_reused_merges"])!=n-1 or not 0<=int(ca["trace_retained_payload"])<=budget//4:
                    raise ValueError("forest canonical trace accounting")
                if sr==0 and int(ca["computed_merges"])+int(ca["reused_merges"])!=n-1:
                    raise ValueError("forest occurrence accounting")
            elif int(ca["computed_merges"])+int(ca["reused_merges"])!=int(ca["scheduled_merges"]):
                raise ValueError("DAG occurrence accounting")
            if mode=="stable_forest_peeled":
                cc={k:int(v) for k,v in canonical_caches[i].items()}
                if cc["computed_merges"]+cc["reused_merges"]!=n-1 or not 0<=cc["retained_payload"]<=cc["peak_retained_payload"]<=cc["payload_budget"] or cc["payload_budget"]!=budget//4:
                    raise ValueError("canonical cache accounting")
            receipt=raw/f"candidate-{i}.receipt"; trace=raw/f"candidate-{i}.trace"
            regular(receipt);regular(trace)
            stage=work/f"prepared-{i}";stage.mkdir()
            os.rename(receipt,stage/"receipt");os.rename(trace,stage/"trace")
            require_candidate_format(stage/"receipt")
            items.append((stage,sorted(set([0,min(16,d),d])),mode,certs[i]))
        prepared,replay_session=prepare_many(items,native_replay,replay_cache_bytes)
        validation_seconds=monotonic()-start-produce_seconds
        results=[]
        for i,d in enumerate(depths):
            result=publish_prepared(items[i][0],root,prepared[i])
            results.append(dict(index=i,digits=d,**result,cache=caches[i],repair=repairs[i],canonical_cache=canonical_caches[i] if canonical_caches else None))
        snapshots=[]
        if resume:
            # Separate untrusted arithmetic checkpoints, never members of
            # an independently replayed proof bundle. Revalidate on restore.
            checkpoint_out.mkdir(mode=0o700)
            for i,path in checkpoint_members.items():
                target=checkpoint_out/path.name; temp=checkpoint_out/(path.name+".tmp")
                shutil.copyfile(path,temp);fsync_file(temp)
                os.rename(temp,target);sync_dir(checkpoint_out)
                snapshots.append(dict(index=i,path=str(target.resolve()),sha256=digest(target),bytes=target.stat().st_size))
            sync_dir(checkpoint_out.parent)
        return dict(schema="paper9-session-bundles-v1",mode=mode,depths=depths,
            budget=budget,occurrences=results,checkpoints=snapshots,checkpoint_restore=restores,replay_session=replay_session,produce_seconds=produce_seconds,
            validation_seconds=validation_seconds,total_seconds=monotonic()-start,
            producer_peak_rss_kib=peak,stdout=proc.stdout,stderr=proc.stderr,kernel_checked=False)

def produce(binary,root,depths,mode,timeout=60,native_replay=None):
    depths=sorted(set(depths))
    if not depths or min(depths)<0: raise ValueError("depths")
    root.mkdir(parents=True,exist_ok=True)
    start=monotonic()
    stage=Path(tempfile.mkdtemp(prefix=".stage-",dir=root))
    try:
        rss=stage/"rss"
        t=monotonic()
        proc=run_producer(["/usr/bin/time","-f","%M","-o",str(rss),str(binary.resolve()),
          str(max(depths)),str(stage/"receipt"),str(stage/"trace"),ALL_MODES[mode]],timeout)
        produce_seconds=monotonic()-t
        peak=int(rss.read_text());rss.unlink()
        if peak<=0: raise ValueError("RSS")
        certs=parse_records(proc.stdout,"CERT")
        if len(certs)!=1: raise ValueError("producer certificate count")
        if mode in GPU_REPLAY_MODES:
            if parse_records(proc.stdout,"GPU_ADMISSION")!=[{"policy":"independent_replay_pending"}]: raise ValueError("unadmitted GPU policy mismatch")
        require_candidate_format(stage/"receipt")
        result=seal(stage,root,depths,mode,certs[0],native_replay)
        return dict(**result,produce_seconds=produce_seconds,total_seconds=monotonic()-start,
            producer_peak_rss_kib=peak,stdout=proc.stdout,stderr=proc.stderr)
    finally:
        if stage.exists(): shutil.rmtree(stage)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--verify",type=Path)
    p.add_argument("--native-replay",type=Path,help="explicit independently built compact-trace verifier; no fallback")
    p.add_argument("--native-replay-cache-bytes",type=int,help="explicit private verifier session allowance (0=cold); requires native verifier and session budget")
    p.add_argument("--binary",type=Path)
    p.add_argument("--root",type=Path)
    p.add_argument("--depths",type=int,nargs="+")
    p.add_argument("--mode",choices=ALL_MODES,default="adaptive")
    p.add_argument("--timeout",type=float,default=60)
    p.add_argument("--session-budget",type=int)
    p.add_argument("--resume-checkpoint",type=Path)
    p.add_argument("--checkpoint-out",type=Path)
    a=p.parse_args()
    if a.native_replay_cache_bytes is not None and (a.verify or a.native_replay is None or a.session_budget is None or not 0<=a.native_replay_cache_bytes<=1<<30): p.error("native replay cache requires native producer session")
    if a.verify:
        result=verify(a.verify,native_replay=a.native_replay)
    else:
        if a.binary is None or a.root is None or not a.depths: p.error("binary/root/depths required")
        if a.session_budget is None and (a.resume_checkpoint is not None or a.checkpoint_out is not None): p.error("checkpoint requires --session-budget")
        result=(produce(a.binary,a.root,a.depths,a.mode,a.timeout,a.native_replay) if a.session_budget is None else
                produce_session(a.binary,a.root,a.depths,a.mode,a.session_budget,a.timeout,a.resume_checkpoint,a.checkpoint_out,a.native_replay,a.native_replay_cache_bytes))
    print(json.dumps(result),flush=True)
if __name__=="__main__": main()
