#!/usr/bin/env python3
"""Immutable, independently replayed proof bundles for the original GMP adapter.
Local filesystem transaction: publish a complete directory, never two separate
receipt/trace renames. No kernel acceptance or external fastest claim.
"""
import argparse
import hashlib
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
         "adaptive":"--compact-trace-fused-adaptive"}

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

def verify(folder, replay=True):
    manifest=json.loads((folder/"manifest.json").read_text())
    if manifest["schema"]!="paper9-proof-bundle-v1" or manifest["kernel_checked"] is not False:
        raise ValueError("bundle schema/status")
    if set(manifest["files"])!={"receipt","trace","prefixes.json"}:
        raise ValueError("bundle member set")
    if set(p.name for p in folder.iterdir())!=set(manifest["files"])|{"manifest.json"}:
        raise ValueError("unexpected bundle member")
    for name,sha in manifest["files"].items():
        if digest(folder/name)!=sha: raise ValueError("bundle member digest")
    if replay:
        doc=bridge.parse_native((folder/"receipt").read_text(),folder/"trace")
        rows=bridge.prefixes(doc,manifest["depths"])
        if doc["sha256"]!=manifest["output_sha"] or doc["digits"]!=max(manifest["depths"]):
            raise ValueError("source identity")
        if canonical(rows)!=(folder/"prefixes.json").read_bytes():
            raise ValueError("batch prefix readback")
    return manifest

def produce(binary,root,depths,mode,timeout=60):
    depths=sorted(set(depths))
    if not depths or min(depths)<0: raise ValueError("depths")
    root.mkdir(parents=True,exist_ok=True)
    start=monotonic()
    stage=Path(tempfile.mkdtemp(prefix=".stage-",dir=root))
    try:
        rss=stage/"rss"
        t=monotonic()
        proc=subprocess.run(["/usr/bin/time","-f","%M","-o",str(rss),str(binary.resolve()),
          str(max(depths)),str(stage/"receipt"),str(stage/"trace"),MODES[mode]],
          check=True,capture_output=True,text=True,timeout=timeout)
        produce_seconds=monotonic()-t
        peak=int(rss.read_text());rss.unlink()
        if peak<=0: raise ValueError("RSS")
        t=monotonic()
        doc=bridge.parse_native((stage/"receipt").read_text(),stage/"trace")
        rows=bridge.prefixes(doc,depths)
        if doc["digits"]!=max(depths): raise ValueError("wrong deepest precision")
        if not any(line.startswith("CERT ") and "sha="+doc["sha256"] in line for line in proc.stdout.splitlines()):
            raise ValueError("producer digest mismatch")
        (stage/"prefixes.json").write_bytes(canonical(rows))
        replay_seconds=monotonic()-t
        manifest=dict(schema="paper9-proof-bundle-v1",mode=mode,depths=depths,
            output_sha=doc["sha256"],kernel_checked=False,
            files={n:digest(stage/n) for n in ("receipt","trace","prefixes.json")})
        raw=canonical(manifest)
        (stage/"manifest.json").write_bytes(raw)
        key=hashlib.sha256(raw).hexdigest()
        final=root/key
        t=monotonic()
        for p in stage.iterdir(): fsync_file(p)
        sync_dir(stage)
        # A valid already-published directory is nonempty. POSIX rename
        # cannot replace it. Concurrent identical publishers converge.
        try: os.rename(stage,final)
        except OSError:
            if not final.is_dir() or verify(final,replay=False)!=manifest: raise
            shutil.rmtree(stage)
        sync_dir(root)
        publication_seconds=monotonic()-t
        return dict(bundle=key,manifest=manifest,produce_seconds=produce_seconds,
            replay_seconds=replay_seconds,publication_seconds=publication_seconds,
            total_seconds=monotonic()-start,producer_peak_rss_kib=peak,
            trace_bytes=(final/"trace").stat().st_size,receipt_bytes=(final/"receipt").stat().st_size,
            stdout=proc.stdout,stderr=proc.stderr)
    finally:
        if stage.exists(): shutil.rmtree(stage)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--verify",type=Path)
    p.add_argument("--binary",type=Path)
    p.add_argument("--root",type=Path)
    p.add_argument("--depths",type=int,nargs="+")
    p.add_argument("--mode",choices=MODES,default="adaptive")
    p.add_argument("--timeout",type=float,default=60)
    a=p.parse_args()
    if a.verify:
        result=verify(a.verify)
    else:
        if a.binary is None or a.root is None or not a.depths: p.error("binary/root/depths required")
        result=produce(a.binary,a.root,a.depths,a.mode,a.timeout)
    print(json.dumps(result),flush=True)
if __name__=="__main__": main()
