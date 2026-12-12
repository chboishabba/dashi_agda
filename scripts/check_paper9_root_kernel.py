#!/usr/bin/env python3
"""Bounded local Agda acceptance of the original Paper 9 root certificates.

The generator is not trusted by this gate. Each emitted proof is checked by
Agda together with its existing imports. No CI, no proof fallback.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
from paper9_root_certificate import catalog, render, MODULE

def sha(data):
    return hashlib.sha256(data).hexdigest()

def source_for(c,name):
    p,n,iv=c["field"],c["order"],c["inverse"]
    source=render(p,n,iv,module=name)
    inverse=pow(c["root"],-1,p);norm=pow(n,-1,p)
    # The actual arbitrary-period convolution consumer receives the
    # certified proper-divisor exclusion, not a substitute Boolean.
    source+=f"""
proper : C.P.ProperDivisorWords {n} root
proper = C.properWords factorList root excluded

inverseRoot normalizer : F.Residue
inverseRoot = F.decode {inverse}
normalizer = F.decode {norm}

inverseCorrect : F.mulR root inverseRoot ≡ F.oneR
inverseCorrect = F.ext refl

normalized : F.mulR normalizer (N.sum {n} (λ _ → F.oneR)) ≡ F.oneR
normalized = trans (cong (F.mulR normalizer) (F.ones {n})) (F.ext refl)

kernel : ∀ norm v t i j →
  F.mulR root v ≡ F.oneR →
  F.mulR norm (N.sum {n} (λ _ → F.oneR)) ≡ F.oneR →
  t < {n} → i + j < {n} →
  N.kernel {n} norm root v t i j ≡ N.indicator (i + j) t
kernel norm v t i j inv normal tb sb =
  C.P.kernel {n-1} norm root v t i j full proper inv normal tb sb

convolution : ∀ m l norm v f g t →
  F.mulR root v ≡ F.oneR →
  F.mulR norm (N.sum {n} (λ _ → F.oneR)) ≡ F.oneR →
  t < {n} → m + l ≤ suc {n} →
  N.inverseProduct {n} m l norm root v f g t ≡
  N.sum m (λ i → N.sum l (λ j → F.mulR (N.indicator (i + j) t) (F.mulR (f i) (g j))))
convolution m l norm v f g t inv normal tb shape =
  C.P.convolution {n-1} m l norm root v f g t full proper inv normal tb shape

nativeKernel : ∀ t i j →
  t < {n} → i + j < {n} →
  N.kernel {n} normalizer root inverseRoot t i j ≡ N.indicator (i + j) t
nativeKernel t i j = kernel normalizer inverseRoot t i j inverseCorrect normalized

nativeConvolution : ∀ m l f g t →
  t < {n} → m + l ≤ suc {n} →
  N.inverseProduct {n} m l normalizer root inverseRoot f g t ≡
  N.sum m (λ i → N.sum l (λ j → F.mulR (N.indicator (i + j) t) (F.mulR (f i) (g j))))
nativeConvolution m l f g t =
  convolution m l normalizer inverseRoot f g t inverseCorrect normalized
"""
    return source

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--agda",default="agda")
    ap.add_argument("--root",type=Path,default=Path(__file__).resolve().parents[1])
    ap.add_argument("--include",action="append",default=[],type=Path)
    ap.add_argument("--field",type=int)
    ap.add_argument("--order",type=int)
    ap.add_argument("--direction",choices=("forward","inverse","both"),default="both")
    ap.add_argument("--timeout",type=int,default=90)
    ap.add_argument("--emit-only",action="store_true")
    ap.add_argument("--output",type=Path,help="retain generated modules and incremental kernel receipts")
    args=ap.parse_args()
    if not 1<=args.timeout<=90:ap.error("timeout must be in 1..90 seconds")
    root=args.root.resolve()
    if not (root/"DASHI/Core/Prelude.agda").is_file():ap.error("invalid Paper 9 checkout")
    entries=[c for c in catalog() if (args.field is None or c["field"]==args.field)
             and (args.order is None or c["order"]==args.order)
             and (args.direction=="both" or c["inverse"]==(args.direction=="inverse"))]
    if not entries:ap.error("empty certificate selection")
    compiler=shutil.which(args.agda)
    if not args.emit_only and compiler is None:raise SystemExit("BLOCKED missing Agda")
    version=None if args.emit_only else subprocess.check_output([compiler,"--version"],text=True,timeout=90).strip()
    print(json.dumps(dict(status="BEGIN",selected=len(entries),compiler=version,
                          emit_only=args.emit_only)),flush=True)
    from contextlib import nullcontext
    if args.output:
        args.output=args.output.resolve();args.output.mkdir(parents=True,exist_ok=False)
    with (nullcontext(str(args.output)) if args.output else tempfile.TemporaryDirectory(prefix="paper9-root-kernel-")) as tmp:
        base=Path(tmp)
        ledger={"selected":len(entries),"compiler":version,"emit_only":args.emit_only,"entries":[],"status":"INCOMPLETE"}
        def checkpoint():
            t=base/"receipt.tmp";t.write_text(json.dumps(ledger,indent=2)+"\n");os.replace(t,base/"receipt.json")
        def record(row):
            ledger["entries"].append(row);checkpoint();print(json.dumps(row),flush=True)
        checkpoint()
        checked=0
        for c in entries:
            name=MODULE+f".P{c['field']}N{c['order']}"+("Inverse" if c["inverse"] else "Forward")
            source=source_for(c,name).encode("utf-8")
            path=base.joinpath(*name.split(".")).with_suffix(".agda")
            path.parent.mkdir(parents=True,exist_ok=True)
            path.write_bytes(source)
            rec=dict(field=c["field"],order=c["order"],inverse=c["inverse"],source_sha256=sha(source))
            if not args.emit_only:
                cmd=[compiler,"-i",str(root),"-i",str(base)]
                for inc in args.include:cmd.extend(("-i",str(inc.resolve())))
                try:
                    run=subprocess.run(cmd+[str(path)],cwd=root,timeout=args.timeout,
                        stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
                except subprocess.TimeoutExpired:
                    record(dict(rec,status="TIMEOUT"))
                    raise SystemExit(1)
                if run.returncode:
                    path.with_suffix(".log").write_text(run.stdout)
                    record(dict(rec,status="REFUSED",log=str(path.with_suffix(".log").relative_to(base))))
                    raise SystemExit(run.returncode)
                path.with_suffix(".log").write_text(run.stdout)
                checked+=1
            record(dict(rec,status="EMITTED" if args.emit_only else "KERNEL_CHECKED"))
        ledger.update(status="EMIT_ONLY" if args.emit_only else "PASS_KERNEL_SELECTED",
                      kernel_checked=checked,full_catalog=checked==974)
        checkpoint()
        print(json.dumps({k:v for k,v in ledger.items() if k!="entries"}),flush=True)

if __name__=="__main__":main()
